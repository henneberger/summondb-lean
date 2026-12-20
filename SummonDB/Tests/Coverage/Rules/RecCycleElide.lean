import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecCycleElide
open DAG Verification

/-! ## Production rule (real registered rule, isolated by ID) -/

private def ruleId : String := "rec.cycle-elide"

private def rules := standardRegistry.rules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

-- Both iterations share a literal seed and acyclic edges. The independent
-- scan root includes a null, and the first iteration has repeated consumers.
private def edges : DB := fun _ => [[1], [2], [.null]]

private def specSet : Iteration :=
  { condition := .eq (.col 0) (.col 1), project := [.col 2], limit := 3 }

private def specBag : Iteration := { specSet with all := true }

private def seed : Node := .values [.number] [[1]]
private def links : Node := .values [.number, .number] [[1, 2], [1, 3], [2, 4]]

private def graphOf (spec : Iteration) : Graph :=
  [.repeatUnion spec 1 2, .repeatUnion spec 0 1, seed, links, .scan "edges"]

private def input : MultiRoot := ⟨graphOf specSet, [0, 4, 0, 1, 0]⟩
private def expectedPlan : MultiRoot := ⟨graphOf specBag, input.roots⟩

private def sources : Schemas := fun _ => some [.number]

private def expectedRows : List Table :=
  let reached : Table := [[1], [2], [3], [4]]
  [reached, edges "edges", reached, reached, reached]

private def expectedSchemas : List Schema := List.replicate 5 [.number]

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy }

private def baselineRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled := [ruleId] }

theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (cycleElide.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy)),
      db.Conforms (request strategy).sources →
      r.plan.validate (request strategy).sources =
        input.validate (request strategy).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => cycleElide.preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-- The rewrite in isolation: only the two guarded repeat unions change (to bag). -/
private theorem step_shape :
    MultiRoot.step cycleElide input = expectedPlan := by decide

private theorem step_schema :
    (MultiRoot.step cycleElide input).validate sources = some expectedSchemas := by decide

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let some b := opt.optimize (baselineRequest strategy) | return false
  -- The cost model prices the same number of iterations in both modes.
  -- Check the actual alternative separately from the stable tie break.
  let offered := (opt.registry.schedule (request strategy).disabled).any fun rule =>
    (rule.offer r.input).any fun a => a.output.dag == expectedPlan
  return offered && (opt.registry.schedule (baselineRequest strategy).disabled).isEmpty &&
    opt.objective expectedPlan == opt.objective input &&
    r.plan == input && b.plan == input &&
    r.cost == opt.objective input && b.cost == opt.objective input &&
    r.execute edges == expectedRows && b.execute edges == expectedRows &&
    r.plan.validate sources == some expectedSchemas

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-! ## Negative controls through the optimizer: rule not applicable, plan and rows unchanged -/

private def ncLimitZero : MultiRoot := ⟨graphOf { specSet with limit := 0 }, input.roots⟩

private def ncBag : MultiRoot := expectedPlan

private def ncNearMiss : MultiRoot :=
  ⟨[.repeatUnion specSet 0 1, .project [.col 0] 1, links, .scan "edges"], [0, 1]⟩

private def ncCycle : MultiRoot :=
  ⟨[.repeatUnion specSet 0 1, seed, .values [.number, .number] [[1, 2], [2, 1]]], [0]⟩

private def negCheck (m : MultiRoot) : Bool := Id.run do
  let q : OptimizationRequest := { plan := m, sources, strategy := .exact }
  let some r := opt.optimize q | return false
  return cycleElide.run m == m && r.plan == m && r.execute edges == m.eval edges

#guard negCheck ncLimitZero
#guard negCheck ncBag
#guard negCheck ncNearMiss
#guard negCheck ncCycle

def evidence : Evidence :=
  ⟨"rec.cycle-elide", ``cycleElideRule, ``sound, ``Optimizer.optimize, ``step_shape,
   "Cycle elision on bounded set-semantics repeatUnion with a shared literal edge table and repeated roots. Checks equal-cost offers and negative controls for cycles, zero limit, bag semantics and a non-clock seed"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecCycleElide
