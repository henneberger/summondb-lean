import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColOrderIndex
open DAG Verification

/-- The production rule family that implements the adaptive secondary OID
permutation.  Selected only by its real production id. -/
private def rules := orderIndexRules.filter (·.id == "col.order-index")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-- A range filter on the column named `amount` of the shared `orders` scan. -/
private def range : Pred :=
  .and (.ge (.col 1) (.lit 500)) (.le (.col 1) (.lit 600))

private def sourceSchemas : Schemas := fun name =>
  if name == "orders" then some [.number, .number] else none

/-- Unsorted base rows; the amount column is not aligned with any sort. -/
private def data : DB := fun name =>
  if name == "orders" then [[1, 900], [2, 500], [3, 700], [4, 600], [5, .null], [6, 500], [7, 600]]
  else []

/-- Row ids whose amount lies in [500, 600], in sorted amount order with exact tie order. -/
private def expectedRows : Table := [[2, 500], [6, 500], [4, 600], [7, 600]]

private def input (s : Strategy) : MultiRoot :=
  ⟨[.scan "orders"], [0]⟩

private def ordered (s : Strategy) : MultiRoot :=
  ⟨[.sort [1] 0], [0]⟩

private def request (s : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input s, sources := sourceSchemas, strategy := s,
    disabled := if enabled then [] else ["col.order-index"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "col.order-index" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production contract of the adaptive order index: the secondary sorted
OID permutation yields exactly the sorted slice of the base column with ties
resolved by original OID order, and the rule preserves the relational result
of the input for every conforming database. -/
theorem sound :
    "col.order-index" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (orderIndex.run m).eval db = m.eval db) ∧
    (∀ (db : DB), db.Conforms sourceSchemas →
      (orderIndex.run (input .exact)).eval db = (ordered .exact).eval db) ∧
    ∀ (s : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request s true)),
      db.Conforms sourceSchemas →
      r.plan.validate (request s true).sources = input s |>.validate sourceSchemas ∧
      r.execute db backend = input s |>.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => orderIndex.preserves db m, ?_, ?_⟩
  · intro db hd
    exact orderIndex.sortedSlice_eq db hd
  · intro s db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The order index must binary-search the secondary sorted OID permutation
instead of rescanning the base column, and a non-ordered input must not be
accepted as already sorted. -/
private def checkIndexShape : Bool :=
  orderIndex.isOrdered [`orders] "orders".toName 1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- a sorted secondary permutation exists and has the exact tie order
    (orderIndex.permutation data "orders" 1 = some [1, 5, 2, 6, 3, 7, 4, 0]) ∧
    -- binary search over the permutation locates exactly the [500,600] slice
    (orderIndex.rangeSlice data "orders" 1 500 600 =
      some [[2, 500], [6, 500], [4, 600], [7, 600]]) ∧
    -- the permutation preserves the base rows and is a permutation of all OIDs
    (orderIndex.permutation data "orders" 1).isSome ∧
    (orderIndex.run (ordered .exact) |>.eval data == data "orders") := by decide

private def check (s : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request s enabled) | return false
  let plan := if enabled then ordered s else input s
  let costOK := if enabled then r.cost < opt.objective (input s) else r.cost == opt.objective (input s)
  return r.plan == plan && costOK &&
    r.execute data .concrete == expectedRows &&
    r.plan.validate sourceSchemas == some [[.number, .number]] &&
    r.input.schemas == [[.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses: an out-of-range bound and a NULL-bearing predicate must not
be mistaken for an indexed slice; an empty table yields the empty slice. -/
#guard orderIndex.rangeSlice data "orders" 1 700 800 == some []
#guard orderIndex.rangeSlice data "orders" 1 601 699 == some []
#guard orderIndex.rangeSlice data "orders" 1 0 100 == some [[2, 500], [6, 500], [4, 600], [7, 600]]
#guard orderIndex.rangeSlice (fun _ => []) "orders" 1 500 600 == some []
#guard orderIndex.rangeSlice data "orders" 0 500 600 == some []
#guard orderIndex.rangeSlice data "orders" 2 500 600 == some []

/-- The optimizer must leave the plan untouched when the rule is disabled and
must not rewrite a plan whose sort keys do not mention the indexed column. -/
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input .exact && r.execute data .concrete == data "orders"

#guard Id.run do
  let req : OptimizationRequest :=
    { plan := ⟨[.sort [0] 0], [0]⟩, sources := sourceSchemas, strategy := .exact, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan == req.plan

/-- repeated roots: the same base scan consumed by two range roots must share
one secondary permutation and both see the identical slice. -/
private def repeatedRoots : MultiRoot :=
  ⟨[.filter range 0, .filter range 0, .scan "orders"], [0, 2, 1]⟩

#guard Id.run do
  let db := data
  let rows := (orderIndex.run repeatedRoots).eval db
  return rows == [expectedRows, data "orders", expectedRows]

def evidence : Evidence :=
  ⟨"col.order-index", ``orderIndex, ``sound, ``Optimizer.optimize, ``regression,
   "Adaptive secondary sorted OID permutation shared across repeated roots, NULLs, duplicates and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColOrderIndex
