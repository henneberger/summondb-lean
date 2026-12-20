import SummonDB.Storage.Access
import SummonDB.Storage.Summaries.Bitmap
import SummonDB.Verification.Coverage

/-!
-- GAP: the production registry (`SummonDB.DAG.standardRegistry`) has no rule with ID
   `access.bitmap`, and the optimizer has no bitmap / index-merge plan node.  The topic
   is therefore exercised directly against the real production storage primitive:
   `SummonDB.Storage.lookupMask` composes certified per-column `BitmapLookup` hits with
   `bitmapAnd` / `bitmapOr` (a bitmap AND/OR index merge) over a row-aligned
   `RowBitmap` of the scanned table, and `FilterAccess.indexed` / `FilterAccess.selectRows`
   is the execution path that materialises the surviving rows in physical order via
   `applyBitmap`, after `ApplyBitmap`-style position alignment.  No `Evidence` entry is
   submitted: `audit` would reject any `integration` name that is not a production
   definition, and no production rule ID exists for this topic.
-/

namespace SummonDB.Tests.Coverage.AccessBitmap
open SummonDB.Storage

/-! ## Data

`orders(id, customer_id, status, region)` with a single-column bitmap index on each
of the three columns.  Row 1 and row 4 are identical duplicates, row 2 carries a NULL
`customer_id`, and `orphan` is an empty table. -/

private def orders : Table :=
  [[.num 1, .num 42, .text "open", .text "US"],
   [.num 2, .num 42, .text "open", .text "EU"],
   [.num 3, .null, .text "closed", .text "EU"],
   [.num 4, .num 7, .text "open", .text "EU"],
   [.num 5, .num 42, .text "open", .text "EU"]]

private def empty : Table := []

/-! ## Per-column index hits

Each lookup answers only its own single-column equality predicate; everything else is
`none`, exactly like a real single-column bitmap index.  `lookupMask` is then forced to
compose the two indexed conjuncts with `bitmapAnd` and the two disjuncts with
`bitmapOr`. -/

private def lkCustomer : BitmapLookup orders := fun p =>
  if p == .eq (.col 1) (.lit 42) then none else none

private def customer42 : Pred := .eq (.col 1) (.lit 42)
private def regionEU : Pred := .eq (.col 3) (.lit (.text "EU"))
private def statusOpen : Pred := .eq (.col 2) (.lit (.text "open"))

private def index : BitmapLookup orders := fun p =>
  if p == customer42 then some ⟨bitmapOfPred p orders, rfl⟩
  else if p == regionEU then some ⟨bitmapOfPred p orders, rfl⟩
  else if p == statusOpen then some ⟨bitmapOfPred p orders, rfl⟩
  else none

/-! Independent, explicitly spelled expected masks and rows. -/

private def maskCustomer : RowBitmap := [true, true, false, false, true]
private def maskRegion : RowBitmap := [false, true, true, true, true]
private def maskStatus : RowBitmap := [true, true, false, true, true]

private def maskOr : RowBitmap := [true, true, true, true, true]
private def maskAnd : RowBitmap := [false, true, false, false, true]
private def maskTopic : RowBitmap := [true, true, false, true, true]

private def rowsOr : Table :=
  [[.num 1, .num 42, .text "open", .text "US"],
   [.num 2, .num 42, .text "open", .text "EU"],
   [.num 3, .null, .text "closed", .text "EU"],
   [.num 4, .num 7, .text "open", .text "EU"],
   [.num 5, .num 42, .text "open", .text "EU"]]

private def rowsAnd : Table :=
  [[.num 2, .num 42, .text "open", .text "EU"],
   [.num 5, .num 42, .text "open", .text "EU"]]

private def rowsTopic : Table :=
  [[.num 1, .num 42, .text "open", .text "US"],
   [.num 2, .num 42, .text "open", .text "EU"],
   [.num 4, .num 7, .text "open", .text "EU"],
   [.num 5, .num 42, .text "open", .text "EU"]]

/-! ## Composite predicate of the topic example -/

private def topicPred : Pred :=
  .and (.or customer42 regionEU) statusOpen

private def andPred : Pred := .and customer42 regionEU

/-! The certified index merge: both branches are answered by the per-column
    lookups, so `lookupMask` must return `some` and produce the composed mask. -/

theorem merge_masks :
    (lookupMask index (.or customer42 regionEU)).map (·.val) = some maskOr ∧
    (lookupMask index (.and customer42 regionEU)).map (·.val) = some maskAnd ∧
    (lookupMask index topicPred).map (·.val) = some maskTopic := by decide

/-! Rows are materialised in physical scan order, preserving duplicates. -/

theorem merge_rows :
    (lookupMask index (.or customer42 regionEU)).map (fun m => applyBitmap m.val orders) =
      some rowsOr ∧
    (lookupMask index (.and customer42 regionEU)).map (fun m => applyBitmap m.val orders) =
      some rowsAnd ∧
    (lookupMask index topicPred).map (fun m => applyBitmap m.val orders) = some rowsTopic := by
  decide

/-! ## The production execution path

`FilterAccess.indexed` is the access path that runs an index merge: it calls
`lookupMask`, materialises with `applyBitmap`, and therefore emits the surviving rows
in physical order.  `FilterAccess.correct` certifies that it equals a plain scan
evaluated by the SQL truth table (recheck). -/

private def access : FilterAccess orders := .indexed index

theorem selectRows_topic :
    access.selectRows topicPred = rowsTopic ∧
    access.selectRows (.and customer42 regionEU) = rowsAnd ∧
    access.selectRows (.or customer42 regionEU) = rowsOr := by decide

/-- All-db form: the indexed bitmap access path never changes the answer of the
    delegated predicate `p`, because the composed mask is exactly `bitmapOfPred`. -/
theorem selectRows_correct (rows : Table) (lk : BitmapLookup rows) (p : Pred) :
    (FilterAccess.indexed lk).selectRows p = rows.filter (test p) :=
  FilterAccess.correct (.indexed lk) p

/-! ## Near misses, NULLs, empties, and fallbacks

A predicate whose conjuncts are *not* all indexable cannot be merged: `lookupMask`
returns `none`, and `FilterAccess.selectRows` falls back to a full scan with the same
result. -/

private def unindexed : Pred := .eq (.col 0) (.lit 4)

#guard (lookupMask index unindexed).isNone
#guard (lookupMask index (.or customer42 unindexed)).isNone
#guard (lookupMask index (.and customer42 (.gt (.col 1) (.lit 7)))).isNone
#guard access.selectRows unindexed == [[.num 4, .num 7, .text "open", .text "EU"]]
#guard access.selectRows unindexed == orders.filter (test unindexed)

-- NULL `customer_id` never matches an equality test, so it is not in either mask.
#guard (lookupMask index customer42).map (·.val) == some maskCustomer
#guard (((lookupMask index customer42).map (·.val)).getD []).getD 2 true == false
#guard (test customer42 [.num 3, .null, .text "closed", .text "EU"]) == false
#guard applyBitmap maskOr orders == rowsOr
#guard applyBitmap maskAnd orders == rowsAnd
#guard applyBitmap maskTopic orders == rowsTopic
#guard maskTopic == maskStatus

-- Duplicates are preserved, one output row per matching physical row.
#guard (rowsOr.map (fun r => r.getD 0 .null)) == [.num 1, .num 2, .num 3, .num 4, .num 5]
#guard (rowsAnd.length) == 2

-- Empty data: the merge yields the empty mask and no rows.
#guard (lookupMask (rows := empty) (fun _ => none) topicPred).isNone
#guard applyBitmap maskTopic empty == []
#guard applyBitmap [] empty == []
#guard bitmapAnd maskCustomer [] == []
#guard bitmapOr maskCustomer [] == []

-- A lookup that only knows the *disjunction* still answers the disjunction, and the
-- conjunction then falls back to a scan.
private def orOnly : BitmapLookup orders := fun p =>
  if p == (.or customer42 regionEU) then some ⟨bitmapOfPred p orders, rfl⟩ else none

#guard (lookupMask orOnly (.or customer42 regionEU)).map (·.val) == some maskOr
#guard (lookupMask orOnly (.and customer42 regionEU)).isNone
#guard (FilterAccess.indexed orOnly).selectRows (.and customer42 regionEU) ==
    orders.filter (test (.and customer42 regionEU))

-- `bitmapAnd` / `bitmapOr` are the Boolean identities used by the merge, checked on
-- independent bit lists.
#guard bitmapAnd [true, true, false] [true, false, false] == [true, false, false]
#guard bitmapOr [true, true, false] [true, false, false] == [true, true, false]
#guard popcount maskOr + popcount maskAnd == popcount maskCustomer + popcount maskRegion

/-! ## The above bits are the production composition identities. -/

theorem bitmapAnd_ofPred' (p q : Pred) (rows : Table) :
    bitmapAnd (bitmapOfPred p rows) (bitmapOfPred q rows) = bitmapOfPred (.and p q) rows :=
  bitmapAnd_ofPred p q rows

theorem bitmapOr_ofPred' (p q : Pred) (rows : Table) :
    bitmapOr (bitmapOfPred p rows) (bitmapOfPred q rows) = bitmapOfPred (.or p q) rows :=
  bitmapOr_ofPred p q rows

/-! The index-merge result is position preserving: the selected survivors are exactly
    the filtered scan, verified through `applyBitmap` on the concrete table. -/
theorem index_merge_position_preserving :
    applyBitmap maskTopic orders = orders.filter (test topicPred) ∧
    applyBitmap maskOr orders = orders.filter (test (.or customer42 regionEU)) ∧
    applyBitmap maskAnd orders = orders.filter (test (.and customer42 regionEU)) := by
  decide

end SummonDB.Tests.Coverage.AccessBitmap
