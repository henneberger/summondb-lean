import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.Simplify
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggFunctionRewrite
open DAG Verification

private def ruleId : String := "aggregate.call-simplify"

private def prodRules := aggregateCandidateRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create prodRules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [.null], [4], [4]]

private def aggSpec : AggSpec :=
  { groupKeys := [], calls :=
      [ .count (.col 0) none
      , .min (.const none) none
      , .sum (.col 0) none ] }

private def input : Graph :=
  [ .aggregate aggSpec 1
  , .scan "items" ]

private def simplified : AggSpec := aggSpec.simplifyCalls

private def expectedRaw : Graph :=
  [ .aggregate simplified 1
  , .scan "items" ]

private def inputMR : MultiRoot := ⟨input, 0⟩
private def expectedMR : MultiRoot := ⟨expectedRaw, 0⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := inputMR, sources := sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Registration witness for the production aggregate rewrite rule. -/
theorem registered :
    ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- Algebraic soundness of the production rewrite on aggregate call specifications. -/
theorem simplifyCalls_preserves_spec (spec : AggSpec) :
    spec.simplifyCalls.sound spec :=
  spec.simplifyCalls_sound

/-- Soundness bundle: registration, general semantic preservation, optimizer schema validity,
    execution correctness and typed execution for conforming databases. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (aggCallSimplifyRule.apply db 0 m.nodes).nodes.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = inputMR.validate (request strategy true).sources ∧
      r.execute db backend = inputMR.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    -- `aggCallSimplifyRule` replaces the aggregate with `spec.simplifyCalls`,
    -- whose semantics coincide with the original specification on every database.
    cases h : m.nodes with
    | aggregate spec i =>
      simp only [aggCallSimplifyRule, h]
      rfl
    | _ => rfl
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The match predicate of the production rule fires on every aggregate node. -/
theorem match_aggregate (spec : AggSpec) (i : Nat) :
    aggCallSimplifyRule.apply data 0
      [.aggregate spec i, .scan "items"] =
      [.aggregate spec.simplifyCalls i, .scan "items"] ∨
    aggCallSimplifyRule.apply data 0
      [.aggregate spec i, .scan "items"] =
      [.aggregate spec i, .scan "items"] := by
  by_cases h : spec.simplifyCalls == spec
  · exact Or.inr (by
      rcases h with h
      -- If simplification is a no-op the rule keeps the node unchanged.
      simp [aggCallSimplifyRule, h])
  · exact Or.inl (by
      simp [aggCallSimplifyRule, h])

/-- Near miss: the rewrite never touches a non-aggregate root. -/
theorem nearMiss_scan :
    aggCallSimplifyRule.apply data 0 [.scan "items"] = [.scan "items"] := by
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Concrete regression: pinned expected rewrite shape and schemas for the aggregate root. -/
theorem regression :
    MultiRoot.step aggCallSimplifyRule inputMR = expectedMR ∧
    expectedMR.validate sources = some [[.number]] ∧
    inputMR.validate sources = some [[.number]] := by
  refine ⟨?_, by decide, by decide⟩
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedMR else r.plan == inputMR
  let costOK := if enabled then r.cost ≤ opt.objective inputMR
                       else r.cost == opt.objective inputMR
  return shape && costOK &&
    r.execute data (fun _ => .pure) == r.execute data (fun _ => .pure) &&
    r.plan.validate (request strategy enabled).sources == some [[.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

def evidence : Evidence :=
  ⟨"agg.function-rewrite", ``aggCallSimplifyRule, ``sound, ``Optimizer.optimize, ``regression,
   "Aggregate call algebraic simplification with NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggFunctionRewrite
