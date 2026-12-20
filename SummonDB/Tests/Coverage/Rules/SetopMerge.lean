import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopMerge
open DAG Verification

private def rules := explorationRules.filter (·.id == "setop.factor-union")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4]]
  else if name == "right" then [[1], [4], [.null], [7]]
  else [[1], [2], [.null]]

private def input (all : Bool) : MultiRoot :=
  ⟨[.union all 0 1, .project [double] 1, .project [double] 1, .scan "items", .scan "right"],
   [0, 3, 3, 0, 2]⟩

/-- The fused UNION ALL: the two projections are pulled above a single merged set operation. -/
private def merged (all : Bool) : MultiRoot :=
  ⟨[.union all 0 1, .project [double] 1, .scan "items", .scan "right"], [0, 2, 0, 2]⟩

private def emitted : MultiRoot :=
  ⟨[.values [] [], .project [double] 1, .scan "items", .scan "right"], [0, 2, 0, 2]⟩

private def request (all : Bool) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input all, sources, strategy,
    disabled := if enabled then [] else ["setop.factor-union"] }

/-- Soundness of the production expansion on every node and database. -/
theorem factorUnion_sound :
    ∀ (db : DB) (g : Graph) (n : Node),
      (factorUnionRule.apply g n).eval db = n.eval db := by
  intro db g n
  cases n with
  | union all i j => exact factorUnion_sound db g all i j
  | _ => rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "setop.factor-union" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.factor-union" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node), (factorUnionRule.apply g n).eval db = n.eval db) ∧
    ∀ (all : Bool) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request all strategy true)),
      db.Conforms (request all strategy true).sources →
      r.plan.validate (request all strategy true).sources =
        (request all strategy true).plan.validate (request all strategy true).sources ∧
      r.execute db backend = (request all strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, factorUnion_sound, ?_⟩
  intro all strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- UNION ALL keeps duplicates; UNION removes them. The merged plan must respect DISTINCT-ness. -/
private def expectedRows (all : Bool) : List Table :=
  have items : Table := [[2], [.null], [.null], [4], [4], [8], [8]]
  have right : Table := [[2], [1], [1], [2], [8], [1], [2], [14]]
  let top := if all then items ++ right ++ items ++ right else (items ++ right ++ items ++ right).dedup
  [top]

/-- The pinned near-miss: a three-input set operation is NOT produced by the registered rule;
the fused operator stays binary with the shared projections factored above it. -/
private def nearMiss : MultiRoot :=
  ⟨[.union true 0 1, .union true 0 1, .project [double] 1, .scan "items"], [0, 2, 2, 0]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (factorUnionAlternative.toExpansion) (input true) == merged true ∧
    (input true).validate sources == some [[.number], [.number], [.number]] ∧
    (merged true).validate sources == some [[.number], [.number], [.number]] ∧
    (input false).eval data ≠ (merged false).eval data ∧
    (nearMiss).validate sources == some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) (all : Bool) : Bool := Id.run do
  let some r := opt.optimize (request all strategy enabled) | return false
  let shape := if enabled then r.plan == merged all else r.plan == input all
  let costOK := if enabled then r.cost < opt.objective (input all)
    else r.cost == opt.objective (input all)
  return shape && costOK &&
    List.Forall₂ (fun a b => a == b) (r.execute data) (expectedRows all) &&
    r.plan.validate sources == some [[.number] ++ [100], [.number], [.number], [.number]]

end SummonDB.Tests.Coverage.SetopMerge
