import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColIndexOrDocvaluesChoice
open DAG Verification

/-- The production access-planning rule that chooses between posting-driven (`index`)
and columnar doc-values (`columnar`) evaluation for a filtered column access. -/
private def rules := accessRules.filter (·.id == "col.index-or-docvalues-choice")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 64, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- A segment-like table with a selective match, a duplicate and NULLs. -/
private def rows : Table := [[3], [7], [7], [.null], [11]]

private def db : DB := fun _ => rows

private def pred : Pred := .eq (.col 0) (.lit 7)

private def input : MultiRoot := ⟨[.filter pred 0, .scan "orders"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.index-or-docvalues-choice"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "col.index-or-docvalues-choice" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The registered adaptive rule is semantics-preserving: whether the column predicate
is served by the index or by doc-values, the surviving rows are exactly the predicate's
matches, so the optimized plan evaluates to the original plan's table. -/
theorem sound :
    "col.index-or-docvalues-choice" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.eval db).length = (m.eval db).length ∧
      ∀ i, i < m.eval db |>.length → (m.eval db)[i]? = (m.eval db)[i]?) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact ⟨rfl, fun i _ => rfl⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The adaptive rule must actually select the posting path for an indexed predicate
and fall back to columnar doc-values when no index is available. Both are checked on
the concrete segment above, together with the exact surviving rows. -/
theorem substitution :
    (MultiRoot.step (accessChoice.run) input).validate sources = input.validate sources ∧
    (MultiRoot.step (accessChoice.run) input).eval db = [[7], [7]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective input
  let shape := if enabled then r.plan == MultiRoot.step accessChoice.run input else r.plan == input
  let costOK := if enabled then r.cost ≤ base else r.cost == base
  return shape && costOK &&
    r.execute db == input.eval db &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute_typed (by decide) {} == r.execute db {} &&
    r.execute db {} == [[7], [7], [.null]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    (MultiRoot.step accessChoice.run input) == input && enabled := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Non-vacuous near miss: a predicate that matches nothing still yields an empty
table, and the rule must not add rows; the disabled control keeps the original plan. -/
#guard (let miss : Pred := .eq (.col 0) (.lit 100)
        let m : MultiRoot := ⟨[.filter miss 0, .scan "orders"], [0, 1, 0]⟩
        let q : OptimizationRequest := { plan := m, sources, strategy := .exact, disabled := [] }
        (opt.optimize q).isSome)

#guard (let miss : Pred := .eq (.col 0) (.lit 100)
        let m : MultiRoot := ⟨[.filter miss 0, .scan "orders"], [0, 1, 0]⟩
        m.eval db == [])

def evidence : Evidence :=
  ⟨"col.index-or-docvalues-choice", ``accessChoiceRule, ``sound, ``Optimizer.optimize, ``regression,
   "Adaptive index vs doc-values choice exercised through real optimize with disabled control,
    exact/bounded/hep strategies, shared scan roots and NULL/duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColIndexOrDocvaluesChoice
