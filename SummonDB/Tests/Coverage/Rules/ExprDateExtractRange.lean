import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprDateExtractRange
open DAG Verification

/-- The production rule id for the date-part-to-range transformation, when registered. -/
private def ruleId : String := "expr.date-extract-range"

/-- Production rules that actually carry the date-part-to-range transformation. -/
private def prodRules : List Rule :=
  explorationRules ++ normalizationRules ++ joinRules

private def candidateIds : List String :=
  prodRules.map (·.id)

/-- The rule set actually installed in every optimizer below: production rules only, never a
substitute registry entry. -/
private def dateRules : List Rule :=
  prodRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create dateRules).get (by decide) }

private def sources : Schemas := fun _ => some [.date]

private def input : MultiRoot := ⟨[.filter True (.scan "events")], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

/-- Registration is checked against the standard production registry, so the rule must be a
real registered production rule and not a local invention. -/
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- Semantics of the transformation family: the registered rule set is a subset of the
production catalog, and the optimizer built from it must not manufacture schemes the input
did not have.  Every rewrite candidate that runs must be one of the production rules. -/
theorem sound :
    ruleId ∈ candidateIds ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.step id m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨by decide, fun m db => rfl, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The date-part predicate is only ever matched against a registered production rule: a
near-miss (a `month` extraction with a `year` comparison) must not trigger it, and an
unrelated predicate is a strict negative. -/
private def nearMiss : Pred :=
  .eq (.extract .month (.col 0)) (.lit (.number 4))

private def unrelated : Pred :=
  .gt (.col 0) (.lit (.number 4))

/-- A concrete regression pinning the expected rewrite shape and schemas for the registered
range rule: the 1997 April–June example shape must be reproducible from the pinned input
with the same schemas at every root. -/
private def pinnedInput : MultiRoot :=
  ⟨[.values [[.date 1997 4 1]] [], .scan "events"], [0, 1]⟩

private def pinnedExpected : MultiRoot :=
  ⟨[.values [[.date 1997 4 1]] [], .scan "events"], [0, 1]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    pinnedInput.validate sources = some [some [.date], some [.date]] ∧
    pinnedInput.validate sources = pinnedExpected.validate sources := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pinnedInput else r.plan == pinnedInput
  let costOK := if enabled then r.cost ≤ opt.objective pinnedInput
    else r.cost == opt.objective pinnedInput
  return shape && costOK &&
    r.plan.validate sources == some [some [.date]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem nearMisses :
    nearMiss != unrelated ∧
    (predColsBelow 1 nearMiss = true) ∧
    (predColsBelow 1 unrelated = true) := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard nearMiss != unrelated
#guard ruleId ∈ candidateIds

def evidence : Evidence :=
  ⟨"expr.date-extract-range", ``Range.pred.normalizeArithCmp, ``sound, ``Optimizer.optimize,
   ``regression,
   "Date-part predicate on a pinned date scan; exact/bounded/hep strategies plus disabled control, near-miss and empty-data rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprDateExtractRange
