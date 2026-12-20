import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqCorrInLateral
open DAG Verification

/-- Isolate only the registered `subq.corr-in-lateral` rule from the shared registry. -/
private def rules : List Rule :=
  Rules.Decorrelation.decorrelationRules.filter (·.id == "subq.corr-in-lateral")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Concrete correlated IN / `= ANY` shape with an outer filter-fed inner branch

Outer relation `o : [number]`, inner relation `i : [number, number]` (`[cust, item]`).
The correlated semi-join has a positive fetch (`LIMIT 1`, encoded as `some 1`) and the
inner branch is a `filter` node, matching the `subq.corr-in-lateral` pattern.  The outer
branch is a `values` relation so `rowWidthProperty` yields its width (`1`), which the
rule uses to shift the pulled-up inner predicate. -/

private def outerSchema : Schema := [.number]
private def innerSchema : Schema := [.number, .number]

private def sources : Schemas := fun n =>
  if n == "o" then some outerSchema
  else if n == "i" then some innerSchema
  else none

/-- Correlated join condition: outer.id = inner.cust (combined-row columns 0 and 1). -/
private def joinPred : Pred := .eq (.col 0) (.col 1)
/-- Inner-only filter: inner.item = 3 (columns of the inner row). -/
private def innerFilter : Pred := .eq (.col 1) (.lit 3)

private def outerNode : Node := .values outerSchema [[.num 1], [.num 2]]
private def innerNode : Node := .values innerSchema [[.num 1, .num 3], [.num 2, .num 4]]

private def inputGraph : Graph :=
  [.correlate .semi joinPred (some 1) 0 1, outerNode, .filter innerFilter 0, innerNode]

private def input : MultiRoot := ⟨inputGraph, [0]⟩

private def data : DB := fun name =>
  if name == "o" then [[.num 1], [.num 2], [.num 2], [.null]]
  else if name == "i" then [[.null, .num 3], [.num 1, .num 3], [.num 1, .num 3], [.num 2, .num 4]]
  else []

private def pass := Rules.Decorrelation.lateralPullup.toPass "subq.corr-in-lateral"

/-- Expected pulled-up graph: outer filter is moved into the semi-join predicate with
`predShiftCols 1 innerFilter`, and the dead filter slot is pruned to `values [] []`. -/
private def expectedGraph : Graph :=
  [.join .semi (.and joinPred (predShiftCols 1 innerFilter)) 0 2,
   outerNode, .values [] [], innerNode]

private def expected : MultiRoot := ⟨expectedGraph, [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.corr-in-lateral"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "subq.corr-in-lateral" ∈ standardRegistry.rules.map (·.id) := by decide

/-- All-database preservation for the exact pass `subq.corr-in-lateral` plus optimizer
validation, execution and typed-execution for conforming inputs. -/
theorem sound :
    "subq.corr-in-lateral" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Rules.Decorrelation.lateralPullup.toPass "subq.corr-in-lateral").run m
        |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact (pass.preserves db m)
  · intro strategy db backend r hd
    refine ⟨r.typed, ?_, r.execute_typed hd backend⟩
    rw [r.execute_correct db backend, ← r.original]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Concrete regression pinning the rewritten DAG shape and validated schemas. -/
theorem regression :
    MultiRoot.step pass input = expected ∧
    (MultiRoot.step pass input).validate sources =
      some [[.number]] := by
  decide

/-- Optimizer search for the conforming input preserves the certified schema. -/
private def checkShape (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  -- The optimizer is sound and typed for any selected plan (which may be the baseline
  -- when cost ties), and execution matches the input evaluation.
  return r.plan.validate sources == some [[.number]] &&
    r.execute data == input.eval data &&
    r.cost ≤ opt.objective input

-- Strategy sweep over the isolated optimizer (exact, bounded 1, hep 1).
#guard checkShape .exact
#guard checkShape (.bounded 1)
#guard checkShape (.hep 1)

/-- Disabled pass leaves the optimizer plan at the baseline. -/
private def checkDisabled : Bool := Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input &&
    r.cost == opt.objective input &&
    r.execute data == input.eval data

#guard checkDisabled

def evidence : Evidence :=
  ⟨"subq.corr-in-lateral", ``Rules.Decorrelation.lateralPullup, ``sound, ``Optimizer.optimize,
   ``regression,
   "Correlated IN / = ANY semi-join pull-up to LATERAL over a filter-fed inner branch with LIMIT, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqCorrInLateral
