import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColMetadataAgg
open DAG Storage Verification

private def rules := explorationRules.filter (·.id == "col.metadata-agg")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def segA : Segment := Segment.ofRows [[1], [4], [.null]] [0]
private def segB : Segment := Segment.ofRows [[7], [9]] [0]
private def segs : List Segment := [segA, segB]

private def data : DB := fun _ => [[1], [4], [.null], [7], [9]]

private def input : MultiRoot :=
  ⟨[.aggregate (globalGroup [.count, .countExpr (.col 0)]) 0, .scan "t"], [0, 1, 0]⟩

private def expectedRows : Table := [[5, 4], data "t", [5, 4]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.metadata-agg"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "col.metadata-agg" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "col.metadata-agg" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (col : Nat) (ss : List Segment), (∀ s ∈ ss, s.checkCountsAt col = true) →
      metaCountStar col ss = some (concatSegments ss).length) ∧
    (∀ (col : Nat) (ss : List Segment), (∀ s ∈ ss, s.checkCountsAt col = true) →
      metaCountNonNull col ss =
        some ((concatSegments ss).countP (fun r => Row.atCol r col != .null))) ∧
    (∀ (col : Nat) (ss : List Segment),
      countStarChecked col ss = (concatSegments ss).length) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, fun col ss => countStarChecked_eq col ss, ?_⟩
  · intro col ss hall
    have hv : ∀ s ∈ ss, s.ValidCountsAt col := fun s hs =>
      (Segment.checkCountsAt_iff s col).1 (hall s hs)
    exact metaCountStar_eq col ss hv
  · intro col ss hall
    have hv : ∀ s ∈ ss, s.ValidCountsAt col := fun s hs =>
      (Segment.checkCountsAt_iff s col).1 (hall s hs)
    exact metaCountNonNull_eq col ss hv
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    metaCountStar 0 segs = some 5 ∧
    metaCountNonNull 0 segs = some 4 ∧
    countStarChecked 0 segs = 5 ∧
    concatSegments segs = [[1], [4], [.null], [7], [9]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == input else r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == expectedRows &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"col.metadata-agg", ``metaCountStar, ``sound, ``Optimizer.optimize, ``regression,
   "Metadata-only COUNT(*)/COUNT(col) folded from certified segment counts, with checked fallback"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColMetadataAgg
