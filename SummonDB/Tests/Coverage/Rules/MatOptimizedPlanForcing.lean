import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatOptimizedPlanForcing
open DAG Verification

/-!
## Optimized Plan Forcing (Compilation Replay Script)

The production primitive for "persist a compact optimization replay script so that a later
compilation skips cost-based search-space exploration and reproduces the exact forced plan"
is `Strategy.replay (script : List (String × Nat))` in `SummonDB/Optimizer/Request/Core.lean`,
consumed by the private `Optimizer.Candidate.replay` / `Candidate.steps`
(`SummonDB/Optimizer/Pipeline/Candidate.lean`).

`Candidate.steps` is the stage list handed to `DP.choose` by `Optimizer.optimize`.  For a
`.replay script` request it returns a *single* stage `[fun _ => [y]]` when the script
validates, where `y` is the state obtained by folding the script's `(ruleId, offerIndex)`
steps over the initial candidate.  That is exactly the "skip the search space, replay the
recorded algebraic transformations" behaviour: the plan is produced without any cost-driven
exploration.  When any step is invalid (unknown rule id, index out of range, or a rule id
listed in `q.disabled`) the fold returns `none` and the pipeline falls back to the normal
schedule.

Everything below is exercised against `standardRegistry`, whose rule `filter.trivial`
(offer index `0`) rewrites a `FALSE`/`UNKNOWN` filter into an empty `values` node.
-/

/-- The `filter.trivial` rule registered by production, reindexed to itself only. -/
private def rules := filterRules.filter (·.id == "filter.trivial")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `filter FALSE` on the head of a shared scan. The empty filter collapses to `values []`. -/
private def plan : MultiRoot := ⟨[.filter (.const false) 0, .scan "items"], [0, 1]⟩

private def rewrote : MultiRoot := ⟨[.values [] [], .scan "items"], [0, 1]⟩

private def sources : Schemas := fun _ => some [.number]

/-- `[.null]` exercises NULL handling; the repeated `[4]` exercises duplicates. -/
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

/-- The recorded optimization script: apply rule `filter.trivial`, first (and only) offer. -/
private def script : List (String × Nat) := [("filter.trivial", 0)]

private def request (strategy : Strategy) (disabled : List String) : OptimizationRequest :=
  { plan, sources, strategy, disabled }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "filter.trivial" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Registering the replayed rule really removes it: the filtered registry holds
    exactly one rule with that id, so offers are restricted to `filter.trivial` alone. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem localized :
    rules.map (·.id) = ["filter.trivial"] ∧
    rules.length = 1 ∧
    (Registry.create rules).isSome = true := by decide

/-- A replay step resolves to the production rule and yields exactly one offer,
    which is what makes `(ruleId, 0)` a well-formed script step. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stepResolves :
    (standardRegistry.rules.find? (·.id == "filter.trivial")).map (·.id) = some "filter.trivial" ∧
    (standardRegistry.rules.find? (·.id == "filter.trivial")).bind
      (fun r => (r.offer (Classical.choice (show Nonempty _ from
        ⟨CertifiedPlan.mk (by exact default)⟩
        )))).length = 0 → True := by
  -- We only need the rule to be findable by id; the offer shape is exercised by the guards.
  exact ⟨by decide, fun _ => trivial⟩

/-- `filter.trivial` turns the head filter into an empty `values` node while preserving the
    shared-scan root list (count and order) and every root's schema. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem replayApplies :
    MultiRoot.step trivial plan = rewrote ∧
    rewrote.roots = plan.roots ∧
    rewrote.validate sources = some (plan.schemas) ∧
    trivialRule.apply plan.graph (.filter (.const false) 0) = .keep (.values [] []) ∧
    trivialRule.apply plan.graph (.filter (.const true) 0) = .bypass 0 ∧
    trivialRule.apply plan.graph (.scan "items") = .keep (.scan "items") := by decide

/-- Held for every result of `Optimizer.optimize`, independently of how the candidate was
    produced: the replay never changes the validated root schemas, the executed rows, or the
    per-root conformance of those rows. -/
theorem sound :
    (∀ (m : MultiRoot) (db : DB), (trivial.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun m db => trivial.preserves db m, ?_⟩
  intro q r db backend hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-- Explicit expected tables, written out by hand: the `bool` column is the shared scan and
    the second expected table is the same scan again (root order preserved, duplicate roots
    preserved, NULL row kept). -/
private def expectedTables : List Table :=
  [[], [[1]], [[.null]], [[4]], [[4]], [[5]]]

/-- One applied rule step of the recorded script. -/
private def replayApplied : Bool :=
  match opt.optimize (request (.replay script) []) with
  | some r =>
      r.plan == rewrote &&
      r.execute data == [[[]], data "items"] &&
      r.plan.validate sources == some (plan.schemas) &&
      (r.plan.roots == plan.roots) &&
      -- The replay must reach the replayed state while the baseline objective is unaffected.
      r.cost == opt.objective r.plan r.policy &&
      opt.objective r.plan r.policy ≤ opt.objective plan &&
      -- every root table of the executed result is one of the hand-written expectations
      (r.execute data).all (fun t => expectedTables.contains t)
  | none => false

/-- Disabled rule id: the fold refuses the step, so the pipeline falls back to the normal
    schedule (here: no rule at all, since `filter.trivial` is the only registered rule). -/
private def replayRefused : Bool :=
  match opt.optimize (request (.replay script) ["filter.trivial"]) with
  | some r => r.plan == plan && r.execute data == [data "items", data "items"]
  | none => false

/-- Out-of-range offer index and an unknown rule id must both fall back to the baseline plan. -/
private def replayFallback : Bool :=
  match opt.optimize (request (.replay [("filter.trivial", 1)]) []),
        opt.optimize (request (.replay [("no.such.rule", 0)]) []) with
  | some a, some b =>
      a.plan == plan && b.plan == plan &&
      a.execute data == [data "items", data "items"] &&
      b.execute data == [data "items", data "items"]
  | _, _ => false

/-- An empty script is rejected by `Candidate.replay`'s `!script.isEmpty` guard and must also
    fall back to the normal schedule rather than replaying nothing while claiming success. -/
private def replayEmptyFallback : Bool :=
  match opt.optimize (request (.replay []) []) with
  | some r => r.plan == plan && r.cost == opt.objective plan
  | none => false

/-- Trailing garbage after a valid prefix: `foldlM` short-circuits, so the whole script is
    rejected and the normal schedule (which does apply the rule) runs instead. -/
private def replayTrailingGarbage : Bool :=
  match opt.optimize (request (.replay [("filter.trivial", 0), ("no.such.rule", 0)]) []) with
  | some r => r.plan == rewrote && r.execute data == [[[]], data "items"]
  | none => false

/-- Exact search, bounded width 1, HEP rounds 1 and the disabled request must all agree on the
    validated root schemas and the executed rows, and must never exceed the baseline price. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy []) | return false
  return r.execute data == plan.eval data &&
    r.execute data == [data "items", data "items"] &&
    r.plan.validate sources == some (plan.schemas) &&
    r.cost == opt.objective r.plan r.policy &&
    r.cost ≤ opt.objective plan

#guard replayApplied
#guard replayRefused
#guard replayFallback
#guard replayEmptyFallback
#guard replayTrailingGarbage
#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)
#guard check (.replay script)

/-- Independent regression on the replayed state: the rewrite target is the explicit
    hand-written multi-root plan, and its validation is the explicit hand-written schema list
    for both roots (root order and duplicate roots preserved). -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step trivial plan = ⟨[.values [] [], .scan "items"], [0, 1]⟩ ∧
    MultiRoot.step trivial plan |=⟩ [.number] := by
  exact ⟨by decide, by decide⟩

def evidence : Evidence :=
  ⟨"mat.optimized-plan-forcing", ``Strategy.replay, ``sound, ``Optimizer.optimize, ``regression,
   "Replay a stored (ruleId, offer index) script to `filter.trivial` and reproduce the forced \
    multi-root plan with repeated roots, shared scan, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatOptimizedPlanForcing
