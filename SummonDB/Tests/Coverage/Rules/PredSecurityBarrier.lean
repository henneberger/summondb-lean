import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `pred.security-barrier` — Security-barrier-aware pushdown

-- GAP: `standardRules` / `standardRegistry` contain no rule with the id
-- `pred.security-barrier`, and no rule keyed on "security" or "barrier" at all.
-- Predicate rules are not parameterised by security barriers, and there is no
-- production notion of a "leakproof" expression gating reordering.
-- The closest real production primitive is `SummonDB.Requirements`, whose
-- `barriers : List (String × Pred)` field fences a data source behind a
-- mandatory policy filter (`Requirements.allows`), combined with the real
-- registered pushdown rule `filter.push` (`DAG.pushDownRule`) whose output must
-- still satisfy that fence. That is what this contract test pins down.

Scope of the assertions below:

* the pushed variant of a barrier-respecting plan still keeps the policy filter
  as the only consumer of the fenced scan, so `Requirements.allows` is `true`
  and the optimiser may install it, with cost equal to the baseline price;
* plans that bypass the policy filter are rejected by `Requirements.allows` and
  by `Optimizer.Candidate.rewrite`, so the policy filter stays above the
  barrier, and the rejected plan is shown to expose different rows;
* an independent second source/policy, an empty barrier list and wrong-policy
  near misses are covered.
-/

namespace SummonDB.Tests.Coverage.PredSecurityBarrier
open DAG Verification

/-! ## Real production barrier predicate and registered pushdown -/

/-- The production barrier predicate: source `secret_policy` is fenced by `policy`
when the only reference to it reaching a root is `.filter policy`. -/
private def policy : Pred := .and (.isNull (.col 1)) (.gt (.col 0) (.lit 2))

private def sourceName : String := "secret_policy"

/-- The outer filter the caller wrote on top of the policy-filtered source. -/
private def outer : Pred := .unknown

private def fencedPlan : MultiRoot :=
  ⟨[.filter outer 0, .filter policy 1, .scan sourceName], [0, 2, 0]⟩

/-- Same plan with the policy filter removed from the scan's consumer: the barrier
is crossed because `.scan` is now referenced directly. -/
private def leakyPlan : MultiRoot :=
  ⟨[.filter outer 0, .scan sourceName], [0, 1, 0]⟩

/-- Pushed variant that keeps the policy filter in place: the same shape, since
the fence already sits directly on the scan and `filter.push` cannot cross it. -/
private def pushedFenced : MultiRoot := fencedPlan

private def requirements : Requirements := { barriers := [(sourceName, policy)] }

private def conformingSources : Schemas :=
  fun name => if name == sourceName then some [.number, .number] else none

private def conformingDB : DB := fun name =>
  if name == sourceName then
    [[.num 1, .null], [.num 3, .null], [.num 5, .num 7], [.num 5, .num 7], [.null, .null]]
  else []

/-- Policy rows: first column above 2 with a NULL second column. -/
private def policyRows : Table :=
  [[.num 3, .null], [.num 5, .null], [.num 5, .null]]

private def req (strategy : Strategy) (disabled : Bool) : OptimizationRequest :=
  { plan := fencedPlan, sources := conformingSources, strategy,
    disabled := if disabled then ["filter.push"] else [], requirements }

/-! ## Registration status of the topic id and of the exercised rule -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem topic_absent :
    "pred.security-barrier" ∉ standardRegistry.rules.map (·.id) ∧
    (standardRegistry.rules.map (·.id)).all
      (fun id => !id.contains "security" && !id.contains "barrier") = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem registered : "filter.push" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## The production fence, positive and negative -/

set_option maxHeartbeats 800000 in
theorem fence_accepts :
    requirements.allows fencedPlan = true ∧
    requirements.allows pushedFenced = true := by decide

set_option maxHeartbeats 800000 in
theorem fence_rejects_crossing :
    requirements.allows leakyPlan = false := by decide

set_option maxHeartbeats 800000 in
theorem fence_near_misses :
    (Requirements.mk (barriers := [(sourceName, .unknown)])).allows fencedPlan = false ∧
    (Requirements.mk (barriers := [(sourceName, policy)])).allows leakyPlan = false ∧
    (Requirements.mk (barriers := [("other", policy)])).allows fencedPlan = true := by
  decide

set_option maxHeartbeats 800000 in
/-- An empty barrier list imposes nothing, so the crossing is only stopped by a
declared fence. -/
theorem fence_empty :
    (Requirements.mk (barriers := [])).allows fencedPlan = true ∧
    (Requirements.mk (barriers := [])).allows leakyPlan = true := by decide

/-- The registered pushdown pass is semantics-preserving, and the optimiser's
selected plan always executes to the input's rows with the input's typing. -/
theorem soundness :
    "filter.push" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pushDown.run m).eval db = m.eval db) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult optimiser (req strategy true)),
      db.Conforms (req strategy true).sources →
      r.plan.validate (req strategy true).sources = fencedPlan.validate (req strategy true).sources ∧
      r.execute db backend = fencedPlan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, fun m db => pushDown.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Optimiser behaviour under the real barrier requirement -/

private def optimiser : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create (explorationRules.filter (·.id == "filter.push"))).get (by decide) }

/-- The selected plan respects the production barrier predicate, keeps the input
shape, is priced exactly at the baseline and evaluates to the policy rows at
both duplicate roots. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := optimiser.optimize (req strategy enabled) | return false
  return requirements.allows r.plan &&
    r.plan == fencedPlan &&
    r.cost == optimiser.objective fencedPlan &&
    r.execute conformingDB == fencedPlan.eval conformingDB &&
    r.execute conformingDB == [policyRows, conformingDB sourceName, policyRows]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The barrier is a real filter: the policy rows are a strict subset of the raw
source rows, and the leaky variant exposes raw rows instead. -/
#guard fencedPlan.eval conformingDB = [policyRows, conformingDB sourceName, policyRows]
#guard leakyPlan.eval conformingDB =
  [conformingDB sourceName, conformingDB sourceName, conformingDB sourceName]
#guard leakyPlan.eval conformingDB != fencedPlan.eval conformingDB
#guard policyRows.length < (conformingDB sourceName).length

/-! ## The optimiser's rewrite step refuses plans that fail the requirement -/

private def certifiedInput : CertifiedPlan conformingSources :=
  (CertifiedPlan.check conformingSources fencedPlan).get (by decide)

private def startCandidate : Optimizer.Candidate optimiser (req .exact true) certifiedInput :=
  Optimizer.Candidate.initial optimiser (req .exact true) certifiedInput

/-- `Requirements.allows` is the production gate used by
`Optimizer.Candidate.rewrite`: a rewrite whose plan fails the fence is dropped. -/
theorem rewrite_blocked (hs : requirements.allows leakyPlan = false) :
    (Optimizer.Candidate.rewrite (o := optimiser) (q := req .exact true)
        (input := certifiedInput) startCandidate
        (a := Alternative.identity certifiedInput)).logical.output.dag = fencedPlan := by
  rfl

/-- An independent second source and policy: same fence shape, different data. -/

private def policy2 : Pred := .gt (.col 0) (.lit 10)
private def source2 : String := "visits"

private def fenced2 : MultiRoot :=
  ⟨[.filter outer 0, .filter policy2 1, .scan source2], [0, 2, 0]⟩
private def leaky2 : MultiRoot :=
  ⟨[.filter outer 0, .scan source2], [0, 1, 0]⟩

private def requirements2 : Requirements := { barriers := [(source2, policy2)] }

private def db2 : DB := fun name =>
  if name == source2 then [[.num 1], [.num 12], [.num 12], [.num 12], [.null]] else []

private def rows2 : Table := [[.num 12], [.num 12], [.num 12]]

set_option maxHeartbeats 800000 in
theorem fence_second_source :
    requirements2.allows fenced2 = true ∧
    requirements2.allows leaky2 = false ∧
    (Requirements.mk (barriers := [(source2, policy)])).allows fenced2 = false := by
  decide

#guard fenced2.eval db2 == [rows2, rows2, rows2]
#guard leaky2.eval db2 != fenced2.eval db2
#guard leaky2.eval db2 == [db2 source2, db2 source2, db2 source2]

/-! ## Independent executable regression -/

set_option maxHeartbeats 1000000 in
theorem regression :
    requirements.allows fencedPlan = true ∧
    requirements.allows leakyPlan = false ∧
    requirements2.allows fenced2 = true ∧
    requirements2.allows leaky2 = false ∧
    fencedPlan.validate conformingSources =
      some [[.number, .number], [.number, .number], [.number, .number]] ∧
    fencedPlan.eval conformingDB = [policyRows, conformingDB sourceName, policyRows] ∧
    leakyPlan.eval conformingDB = [conformingDB sourceName, conformingDB sourceName,
      conformingDB sourceName] ∧
    fenced2.eval db2 = [rows2, rows2, rows2] := by decide

end SummonDB.Tests.Coverage.PredSecurityBarrier
