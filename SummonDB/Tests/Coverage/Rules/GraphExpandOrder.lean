import SummonDB.Optimizer
import SummonDB.Rules.Graph.Patterns
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphExpandOrder
open SummonDB DAG Verification
open SummonDB.Rules.Graph

/-- Only the production rule under test; every other exploration rule is disabled at the
optimizer level, so no substitute registry entry is introduced. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create (graphRules.filter (·.id == "graph.expand-order"))).get (by decide) }

private def eqPred : Pred := .eq (.col 0) (.col 1)

/-- `a` is a small relation known with a finite bound; `b` has no finite bound, and `c`
is the tiny last relation.  With `swap = false` the produced order is `a,b,c`; with
`swap = true` it is `a,c,b`. -/
private def order (swap : Bool) : MultiRoot :=
  ⟨[.join .semi eqPred 0 (if swap then 3 else 2),
    .join .semi eqPred 0 (if swap then 3 else 1),
    .scan "b", .scan "c"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  match name with
  | "a" => [[1], [2], [.null]]
  | "b" => [[1], [2], [2], [.null], [3]]
  | "c" => [[1], [1], [3], [.null], [3]]
  | _ => []

/-- The scheduler must actually produce the reordered plan; the exact expected DAG is the
first semi join over the two original semi joins, with the second acting on `0`. -/
private def expected (swap : Bool) : MultiRoot :=
  ⟨[.join .semi eqPred 0 (if swap then 3 else 1),
    .join .semi eqPred 0 1,
    .scan "b", .scan "c"], [0, 1, 0]⟩

private def request (evidence : Bool) (strategy : Strategy) (swap : Bool) (enabled : Bool) :
    OptimizationRequest :=
  { plan := order swap, sources,
    strategy,
    disabled := if enabled then [] else ["graph.expand-order"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "graph.expand-order" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem semantic :
    "graph.expand-order" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB) ,
      (Rules.Graph.Patterns.expandOrder.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request true strategy true)),
      db.Conforms (request true strategy true).sources →
      r.plan.validate (request true strategy true).sources =
        (request true strategy true).plan.validate (request true strategy true).sources ∧
      r.execute db backend = (request true strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Rules.Graph.Patterns.expandOrder.sound db m, ?_⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The concrete dispatch shape and schema for the swap case. -/
theorem regression :
    MultiRoot.step Rules.Graph.Patterns.expandOrder (order true) = expected true ∧
    (MultiRoot.step Rules.Graph.Patterns.expandOrder (expected true)).validate sources =
      some [[.number], [.number], [.number], [.number]] := by decide

-- The direction choice is governed by finite upper bounds: whenever the newly exposed
-- relation has a strictly smaller finite bound than the current second operand, the two
-- semi joins are swapped, and otherwise they are retained.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem directionChoice :
    prefer (DAG.init [.join .semi eqPred 0 2, .join .semi eqPred 0 1,
      .scan "a", .scan "b", .scan "c"].dag) 2 3 = true ∧
    prefer (DAG.init [.join .semi eqPred 0 2, .join .semi eqPred 0 1,
      .scan "a", .scan "b", .scan "c"].dag) 2 1 = false := by decide

private def check (swap : Bool) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let req := request true strategy swap enabled
  let some r := opt.optimize req | return false
  let plan := if enabled then expected swap else order swap
  let planOK := r.plan == plan
  let costOK := if enabled then r.cost < opt.objective (order swap)
                 else r.cost == opt.objective (order swap)
  let execOK := r.execute data == (if enabled then expected swap else order swap).eval data
  let schemaOK := r.plan.validate sources ==
    (if enabled then expected swap else order swap).validate sources
  return planOK && costOK && execOK && schemaOK

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem concreteRows :
    (expected true).eval data == [[1], [2], [.null]] &&
    (order true).eval data == [[1], [2], [.null]] ∧
    (expected false).eval data == [[1], [2], [1], [1], [.null]] &&
    (order false).eval data == [[1], [2], [1], [1], [.null]] := by decide

#guard check true .exact true
#guard check true (.bounded 1) true
#guard check true (.hep 1) true
#guard check true .exact false
#guard check false .exact true
#guard check false (.bounded 1) true
#guard check false (.hep 1) true
#guard check false .exact false

def evidence : Evidence :=
  ⟨"graph.expand-order", ``Rules.Graph.Patterns.expandOrder, ``semantic,
   ``Optimizer.optimize, ``regression,
   "Semi-join reordering by finite relation card bounds over shared scans, repeated roots, NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphExpandOrder
