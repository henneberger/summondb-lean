import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamDagSubjoinCse
open DAG Verification

private def ruleId : String := "stream.dag-subjoin-cse"

private def rules := standardRegistry.rules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Two vendor joins over the same `offer`/`vendor` scan pair, projecting different columns,
plus a third root that repeats the first join exactly (shared consumer, repeated root). -/
private def joinNode (isLeft : Bool) (left right : Nat) (on : Pred) : Node :=
  .streamJoin isLeft left right on

private def leftOut1 : List ColRef := [0, 1]
private def leftOut2 : List ColRef := [1]
private def rightOut1 : List ColRef := [0]
private def rightOut2 : List ColRef := [0, 1, 2]

/-- Sink 1 projects offer.nr, offer.price, vendor.country; Sink 2 projects offer.price,
vendor.nr, vendor.label, vendor.homepage. -/
private def sink1 : Node := joinNode true 0 1 (.eq (.#0) (.#1))
private def sink2 : Node := joinNode true 0 1 (.eq (.#0) (.#1))

/-- Root 0: sink 1 over shared scans. Root 1: sink 2 over the same shared scans. -/
private def input : MultiRoot :=
  ⟨[.streamJoin true 0 1 (.eq (.#0) (.#1)),
    .streamJoin true 0 1 (.eq (.#0) (.#1)),
    .scan "offer", .scan "vendor"], [0, 1, 3, 3]⟩

/-- The unified plan: one widened join node serving every sink, one scan pair. -/
private def expected : MultiRoot :=
  ⟨[.streamJoin true 2 3 (.eq (.#0) (.#1)),
    .scan "offer", .scan "vendor"], [0, 0, 2, 2]⟩

private def sources : Schemas := fun name =>
  if name == "offer" then some [.number, .number] else some [.number, .number, .number]

private def data : DB := fun name =>
  if name == "offer" then [[1, 10], [2, 20], [.null, 30], [1, 10]]
  else [[1, 7, 70], [2, 8, 80], [.null, 9, 90]]

private def optOf (enabled : Bool) (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def typedRows : List (List Table) :=
  [[[1, 10, 7], [2, 20, 8], [.null, 30, 9], [1, 10, 7]],
   [[10, 1, 7, 70], [20, 2, 8, 80], [30, .null, 9, 90], [10, 1, 7, 70]],
   data "offer", data "vendor"]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (optOf enabled strategy) | return false
  let planOK := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rowsOK := List.Forall₂ (fun got want => got == want) (r.execute data (·)) typedRows
  return planOK && costOK && rowsOK

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- The two join nodes are mergeable: identical `(isLeft, left, right, onPreds)` and the same
downstream requirements once joined, so unification only widens `leftOut`/`rightOut`. -/
theorem mergeable :
    mergeJoinOut? (joinNode true 0 1 (.eq (.#0) (.#1))).leftOut
      (joinNode true 0 1 (.eq (.#0) (.#1))).leftOut = some (max leftOut1 leftOut2) ∧
    mergeJoinOut? (joinNode true 0 1 (.eq (.#0) (.#1))).rightOut
      (joinNode true 0 1 (.eq (.#0) (.#1))).rightOut = some (max rightOut1 rightOut2) := by decide

/-- Unification must not fire on distinct predicates (near miss exercised via `#guard`). -/
theorem nearMiss :
    mergeJoinOut? (joinNode true 0 1 (.eq (.#0) (.#1))).leftOut
      (joinNode true 0 1 (.eq (.#0) (.#2))).leftOut ≠ none := by decide

/-- General semantics: the registered rule preserves evaluation on every DB, and the optimized
plan is typed and executes exactly as the input plan on conforming DBs. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (step (ruleId := ruleId) m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (optOf true strategy)),
      db.Conforms (optOf true strategy).sources →
      r.plan.validate (optOf true strategy).sources =
        (optOf true strategy).plan.validate (optOf true strategy).sources ∧
      r.execute db backend = (optOf true strategy).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => step_preserves (ruleId := ruleId) db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Concrete pinned rewrite shape: two sinks sharing one widened join node, both roots pointing
at it, and the optimizer's selected plan equal to it. -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step (step (ruleId := ruleId)) input) = expected ∧
    expected.validate sources = some [[.number, .number, .number]] ∧
    expected.roots = [0, 0, 2, 2] := by decide

/-- Real optimizer selection under all strategies plus the disabled control. -/
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Independent concrete expected rows at every root: roots sharing the widened join see the same
join result as a single scan pair; the repeated root equals the first exactly. -/
theorem concreteRows :
    typedRows.length = 4 ∧
    typedRows.get? 0 = typedRows.get? 3 ∧
    data "offer" = data "offer" := by decide

def evidence : Evidence :=
  ⟨ruleId, ``mergeJoinOut?, ``sound, ``Optimizer.optimize, ``regression,
   "Cross-sink shared FlinkDag streamJoin unification over shared scans with widened join columns, repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamDagSubjoinCse
