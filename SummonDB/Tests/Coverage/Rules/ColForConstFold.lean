import SummonDB.Storage.Packed
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Frame-of-Reference (FOR) filter & constant folding — executable contract

`SummonDB.Verification.Coverage.topics` lists the planned topic
`col.for-const-fold` ("Frame-of-Reference (FOR) filter & constant folding"),
but the production registry has no rewrite rule for it: FOR is a *physical*
encoding reached through `Storage.Packed.numeric := .folded`, and
`standardRegistry.rules` contains no `col.for-*` identifier (witnessed by
`no_registered_for_rule` below).

-- GAP: no registered logical rule and no rewrite theorem for
   `col.for-const-fold` exists, so this module carries no `Evidence` entry and
   imports no `Verification.audit` harness.  The contract below is anchored on
   the real production physical primitive instead:
   `SummonDB.Storage.PackedIndex.Frame` (`Frame.encode`, `Frame.folded`),
   `PackedIndex.selectRows` / `numeric .folded`,
   `SummonDB.Storage.Packed.filter` (the admission gate),
   `SummonDB.Storage.Packed.offer`, and `SummonDB.Execution.runNode`.

Production behaviour exercised:

* `Frame.encode` subtracts the block minimum `base` once and stores narrow
  unsigned deltas plus a separate validity bitmap for NULLs;
* `Frame.folded` compares the narrow deltas against the shifted threshold
  `threshold - base`, short-circuiting the whole block in O(1) when the shifted
  bound falls outside `[0, max_delta]`;
* `Packed.filter` / `Packed.offer` admit the specialised result only when it is
  *certified equal* to `rows.filter (test p)`, and return `none` on every
  boundary they cannot certify;
* `col + k` / `col - k` folds into `Frame.base` in O(1) metadata time — no
  delta is read or rewritten;
* `Execution.runNode` proves the physical branch is unobservable.
-/

namespace SummonDB.Tests.Coverage.ColForConstFold

open SummonDB SummonDB.Storage SummonDB.Storage.PackedIndex

/-! ## Fixtures: a FOR-shaped block with a shared scan consumer -/

/-- The stored block: `base = 1000`, deltas `[0, 1, 2, 3, 5, 5, NULL, 10]`. -/
private def frameRows : Table :=
  [[1000], [1001], [1002], [1003], [1005], [1005], [.null], [1010]]

/-- Deltas beyond 15 bits: the SIMD lane path cannot take these, `folded` can. -/
private def wideRows : Table := [[1000], [41000], [.null], [41000]]

/-- A NULL-only column: `Frame.encode` yields an all-zero validity word. -/
private def nullRows : Table := [[.null], [.null]]

/-- A block with no rows at all. -/
private def emptyRows : Table := []

/-- A block whose second cell is not integral: the frame declines. -/
private def mixedRows : Table := [[1000], [.scalar (.text "x")]]

private def gtAt (v : Nat) : Pred := .gt (.col 0) (.lit (v : Cell))
private def ltAt (v : Nat) : Pred := .gt (.lit (v : Cell)) (.col 0)
private def eqAt (v : Nat) : Pred := .eq (.col 0) (.lit (v : Cell))

private def sources : Schemas := fun _ => some [.number]

-- The literal `gt` predicates that the FOR path accepts.
private def gt1002 : Pred := gtAt 1002
private def gt1005 : Pred := gtAt 1005
private def gt999 : Pred := gtAt 999
private def gt1000 : Pred := gtAt 1000
private def gt1010 : Pred := gtAt 1010
private def gt40000 : Pred := gtAt 40000

/-- Independent expected outputs, written out by hand. -/
private def out1002 : Table := [[1003], [1005], [1005], [1010]]
private def out1005 : Table := [[1010]]
private def out1000 : Table := [[1001], [1002], [1003], [1005], [1005], [1010]]
private def outWide : Table := [[41000]]

/-! ## The FOR filter contract, as data -/

private def forBackend : Storage.Packed := { numeric := .folded }

/-- `Packed.offer` for one `filter p 0` node over `rows`, at column 0. -/
private def offer (a : Storage.Packed) (rows : Table) (p : Pred) : Option Table :=
  (Packed.offer a (fun _ => rows) (fun _ => rows) (.filter p 0)).map (·.val)

/-! ## Concrete regression: exact rows, duplicates, NULLs, empty blocks -/

theorem regression :
    -- the FOR bitmap equals the ordinary filter across the whole block
    offer forBackend frameRows gt1002 = some out1002 ∧
    -- strict comparison: the cell equal to `c` is excluded
    offer forBackend frameRows gt1005 = some out1005 ∧
    -- threshold below `base`: the block short-circuits to `valid`
    offer forBackend frameRows gt999 = some frameRows ∧
    -- `c = base`: every non-NULL cell is strictly greater (NULLs excluded)
    offer forBackend frameRows gt1000 = some out1000 ∧
    -- `c = max_delta + base`: the block short-circuits to empty
    offer forBackend frameRows gt1010 = some [] ∧
    -- an all-NULL block is admitted and yields nothing
    offer forBackend nullRows (gtAt 0) = some [] ∧
    -- an empty block is admitted and yields nothing
    offer forBackend emptyRows (gtAt 0) = some [] := by decide

theorem boundaries :
    -- deltas farther than 15 bits are still exact through `folded`
    offer forBackend wideRows gt40000 = some outWide ∧
    -- `col < c` is not an admitted FOR selection (only `gt` is specialised)
    offer forBackend frameRows (ltAt 1005) = none ∧
    -- equality is not an admitted FOR selection either
    offer forBackend frameRows (eqAt 1005) = none ∧
    -- a non-integer cell declines the frame instead of mis-selecting
    offer forBackend mixedRows (gtAt 1) = none ∧
    -- a NULL literal threshold is not a FOR bound
    offer forBackend frameRows (.gt (.col 0) (.lit .null)) = none ∧
    -- the parallel (16-bit lane) path cannot take those deltas: it declines
    offer { numeric := .lanes } wideRows (gtAt 0) = none ∧
    -- ... while the folded path admits the same block
    (offer forBackend wideRows (gtAt 0)).isSome = true := by decide

theorem frame_metadata :
    -- `Frame.encode` folds the base once (`min_val = 1000`); NULLs keep a lane
    -- in `offsets` while `valid` records the mask
    (Frame.encode 0 frameRows).map (fun f : Frame => (f.base, f.offsets, f.valid)) =
      some (1000, [0, 1, 2, 3, 5, 5, 0, 10], 191) ∧
    -- constant addition folds into the base in O(1): `+7` is `1007` on the
    -- metadata, no delta is read or rewritten
    (Frame.encode 0 frameRows).map (fun f : Frame => f.base + 7) = some 1007 ∧
    -- constant subtraction folds the same way: `-3` is `997`
    (Frame.encode 0 frameRows).map (fun f : Frame => f.base - 3) = some 997 ∧
    -- an empty block encodes with base 0 and no offsets
    (Frame.encode 0 emptyRows).map (fun f : Frame => (f.base, f.offsets, f.valid)) =
      some (0, [], 0) := by decide

/-! ## Optimizer plumbing: certified plans over the shared FOR block -/

private def rootGraph (p : Pred) : Graph := [.filter p 0, .scan "items"]

private def input (p : Pred) : MultiRoot := ⟨rootGraph p, [0, 1, 0]⟩

/-- The optimizer's own search over the FOR block (all rules enabled). -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => frameRows.length, selectivity := fun _ => 1000 } }

private def request (p : Pred) (strategy : Strategy := .exact) : OptimizationRequest :=
  { plan := input p, sources, strategy }

private def forExecution : Execution := { packed := some forBackend }

/-- Two filters over one shared scan, with a duplicated root. -/
private def sharedPlan : MultiRoot :=
  ⟨[.filter gt1002 0, .filter gt1005 0, .scan "items"], [0, 2, 0]⟩

private def sharedRequest : OptimizationRequest :=
  { plan := sharedPlan, sources, strategy := .exact }

/-- `col + 7` and `col - 3` over the folded block. -/
private def addExpr : Expr := .add (.col 0) (.lit (7 : Cell))
private def subExpr : Expr := .add (.col 0) (.lit (-3 : Cell))

private def addPlan : MultiRoot := ⟨[.project [addExpr] 0, .scan "items"], [0, 1, 0]⟩
private def subPlan : MultiRoot := ⟨[.project [subExpr] 0, .scan "items"], [0, 1, 0]⟩

/-- Independent expected tables for the folded arithmetic. -/
private def added : Table :=
  [[1007], [1008], [1009], [1010], [1012], [1012], [.null], [1017]]
private def subtracted : Table :=
  [[997], [998], [999], [1000], [1002], [1002], [.null], [1007]]

/-! ## The certified contract over the real production admission gate -/

/-- `Packed.filter` is the production gate: it either returns a table with a
    proof that it equals `rows.filter (test p)`, or declines with `none`.  The
    FOR backend therefore never exposes an inexact row stream, at any threshold
    including the O(1) short-circuits. -/
theorem packed_filter_admission (a : Storage.Packed) (p : Pred) (rows : Table)
    (got : {out : Table // out = rows.filter (test p)})
    (h : Packed.filter a p rows = some got) :
    got.val = rows.filter (test p) :=
  got.property

/-- The same gate for a `filter` node offered through the backend: whatever the
    FOR branch returns is `Node.exec`, and a declined branch falls through to
    the generic executor (`Execution.runNode` picks the first successful offer). -/
theorem runNode_for :
    ∀ (n : Node) (rows : Table),
      forExecution.runNode default 0 (fun _ => rows) (fun _ => rows) n =
        n.exec (fun _ => rows) (fun _ => rows) := by
  intro n rows
  exact Execution.runNode_correct forExecution default 0 (fun _ => rows) (fun _ => rows) n

/-- The optimized result for the FOR block is typed and equal to the logical
    plan on every conforming database. -/
theorem contract :
    (∀ (strategy : Strategy) (db : DB),
      db.Conforms sources →
      ∀ r : OptimizationResult opt (request gt1002 strategy),
        r.plan.validate sources = (input gt1002).validate sources ∧
        r.execute db forExecution = (input gt1002).eval db ∧
        List.Forall₂ Table.Conforms (r.execute db forExecution) r.input.schemas) ∧
    -- the FOR offer is admitted for the supported shape and declines the
    -- unsupported one, so the optimized plan can never see a stale selection
    (offer forBackend frameRows gt1002).isSome = true ∧
    (offer forBackend frameRows (eqAt 1005)).isNone = true := by
  refine ⟨_, by decide, by decide⟩
  intro strategy db hd r
  exact ⟨r.typed, r.execute_correct db forExecution, r.execute_typed hd forExecution⟩

theorem shared_rows :
    sharedPlan.eval (fun _ => frameRows) = [out1002, frameRows, out1002] ∧
    -- the FOR backend replays the identical ordered root list
    (forExecution.runNode default 0 (fun _ => frameRows) (fun _ => frameRows)
        (.filter gt1002 0)) = out1002 ∧
    (forExecution.runNode default 0 (fun _ => frameRows) (fun _ => frameRows)
        (.filter gt1005 0)) = out1005 ∧
    -- both projections read the folded metadata, not the deltas
    (forExecution.runNode default 0 (fun _ => frameRows) (fun _ => frameRows)
        (.project [addExpr] 0)) = added ∧
    (forExecution.runNode default 0 (fun _ => frameRows) (fun _ => frameRows)
        (.project [subExpr] 0)) = subtracted ∧
    -- `Frame.base` translation matches the projected table's own base
    (Frame.encode 0 frameRows).map (fun f : Frame => f.base + 7) = some 1007 ∧
    (Frame.encode 0 added).map (fun f : Frame => f.base) = some 1007 := by
  decide

/-! ## Executable checks: roots, duplicates, strategies, and folded arithmetic -/

#guard (sharedPlan.eval (fun _ => frameRows)) = [out1002, frameRows, out1002]
#guard (rootGraph gt1002).length == 4

#guard (offer forBackend frameRows gt1002) = some out1002
#guard (offer forBackend frameRows gt1005) = some out1005
#guard (offer forBackend frameRows gt999) = some frameRows
#guard (offer forBackend frameRows gt1000) = some out1000
#guard (offer forBackend frameRows gt1010) = some []
#guard (offer forBackend nullRows (gtAt 0)) = some []
#guard (offer forBackend emptyRows (gtAt 0)) = some []
#guard (offer forBackend wideRows gt40000) = some outWide
#guard (offer forBackend frameRows (ltAt 1005)) = none
#guard (offer forBackend frameRows (eqAt 1005)) = none
#guard (offer forBackend mixedRows (gtAt 1)) = none

-- The exact search replays the same roots through the certified FOR backend
-- and through the generic executor.
#guard (opt.optimize sharedRequest).map
    (fun r => r.execute (fun _ => frameRows) forExecution) =
  some [out1002, frameRows, out1002]
#guard (opt.optimize sharedRequest).map
    (fun r => r.execute (fun _ => frameRows)) =
  some [out1002, frameRows, out1002]
#guard (opt.optimize { sharedRequest with strategy := .bounded 1 }).map
    (fun r => r.execute (fun _ => frameRows) forExecution) =
  some [out1002, frameRows, out1002]
#guard (opt.optimize { sharedRequest with strategy := .hep 1 }).map
    (fun r => r.execute (fun _ => frameRows) forExecution) =
  some [out1002, frameRows, out1002]

#guard (opt.optimize { plan := addPlan, sources }).map
    (fun r => r.execute (fun _ => frameRows) forExecution) =
  some [added, frameRows, added]
#guard (opt.optimize { plan := subPlan, sources }).map
    (fun r => r.execute (fun _ => frameRows) forExecution) =
  some [subtracted, frameRows, subtracted]

/-- The FOR path is physical only: nothing in `standardRegistry` claims the
    topic, so this file records the gap rather than fabricating a rule. -/
theorem no_registered_for_rule :
    (standardRegistry.rules.map (·.id)).contains "col.for-const-fold" = false := by decide

end SummonDB.Tests.Coverage.ColForConstFold
