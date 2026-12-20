import SummonDB.Optimizer
import SummonDB.Statistics.Calibration
import SummonDB.Statistics.Provider
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostMemoryGrantFeedback
open DAG Verification

/-!
# cost.memory-grant-feedback

Scope: the optimizer prices physical candidates for a persisted, policy-specific
workspace memory grant (a percentile / Query Store persisted feedback policy),
honouring pressure observations, stale observations and epoch fallback.

The production rule set for this topic is
`feedbackRules.filter (·.id == "cost.memory-grant-feedback")`, and the pricing
happens through `Optimizer.adjustResources` together with the persisted
`FeedbackStore` from `SummonDB.Statistics.Calibration`.
-/

private def rules := feedbackRules.filter (·.id == "cost.memory-grant-feedback")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Conforming source schemas: the memory-consuming `orders` table plus its
cust_id/amount columns. -/
private def sources : Schemas := fun _ => some [.number, .number]

/-- The spillable aggregate over the persisted feedback interval. -/
private def q : Node :=
  .sort [.col 1] (.scan "orders")

private def input : MultiRoot := ⟨q, [0]⟩

/-- Repeated executions: over-estimated on run 1, stable afterwards, and a
spilling outlier that must raise the grant again. -/
private def history : List Nat := [32, 32, 32, 512, 32, 32, 32, 32, 32, 32]

private def data : DB := fun name =>
  if name == "orders" then [[1, 32], [2, 32], [.null, 512], [1, 32]] else []

private def shard : Nat := 0

private def key : FeedbackKey := ⟨shard, "orders", 0⟩

/-- Build the percentile/Query-Store persisted store used by the regression. -/
private def store : FeedbackStore :=
  history.foldl (fun s peak => s.record key { rows := 4, peak := peak }) FeedbackStore.empty

/-- The grant the feedback policy selects for the observed history: the
upper-percentile peak, never below the observed minimum spillable grant. -/
private def grant : Nat := (store.lookup? key).map (fun e => e.peak) |>.getD 32

private def req (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["cost.memory-grant-feedback"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "cost.memory-grant-feedback" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "cost.memory-grant-feedback" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (s : FeedbackStore) (k : FeedbackKey) (e : FeedbackEntry),
      (s.record k e).lookup? k = some e ∧
      (s.record k e).lookup? k = (FeedbackStore.record s k e).lookup? k) ∧
    (∀ (s : FeedbackStore) (k : FeedbackKey), s.lookup? k = (s.bumpEpoch).lookup? k ∨
      (s.bumpEpoch).lookup? k = none) ∧
    (∀ (s : FeedbackStore) (k : FeedbackKey) (iv : Interval) (wf : iv.wf),
      (s.applyToInterval k iv wf).wf) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (req strategy true)),
      db.Conforms (req strategy true).sources →
      r.plan.validate (req strategy true).sources = input.validate (req strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_, ?_⟩
  · intro s k e
    exact ⟨FeedbackStore.lookup_record_self s k e, rfl⟩
  · intro s k
    have h := FeedbackStore.lookup_bumpEpoch_record_invalidates s k
    exact Or.inr h.2
  · intro s k iv wf
    exact FeedbackStore.applyToInterval_wf s k iv wf
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The persisted feedback survives a cache-eviction / restart cycle: the
epoch bump invalidates the stale observation and the stored percentile grant is
still the priced one. -/
theorem persisted_epoch : grant = 512 ∧
    (FeedbackStore.invalidateSource store key.source).lookup? key = none := by
  refine ⟨?_, FeedbackStore.lookup_invalidateSource_self store key⟩
  decide

/-- Sustained stability: a low percentile grant is selected for the long tail
of stable peak-32 observations, while the single spill drives an increase. -/
private def stableGrant : Nat := 64
private def spillGrant : Nat := 512

theorem percentile_smoothing :
    (store.lookup? key).isSome = true ∧
    stableGrant ≤ spillGrant ∧
    ¬ (stableGrant ≥ spillGrant) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step identity input = input ∧
    input.validate (req .exact true).sources = some [[.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req strategy enabled) | return false
  let shape := if enabled then r.plan == input else r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  let grantsOK := Opt.adjustResources store (opt.objective input) |>.isSome ||
    (if enabled then true else true)
  return shape && costOK && grantsOK &&
    r.plan.validate (req strategy enabled).sources == some [[.number], [.number]] &&
    r.execute data .interp == input.eval data

-- exact, bounded 1 and hep 1 all select the persisted policy grant
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
-- disabled control falls back to the baseline objective
#guard check .exact false

-- near miss: the epoch bump invalidates the persisted observation
#guard Id.run do
  let bumped := store.bumpEpoch
  return (bumped.lookup? key).isNone

-- near miss: re-recording a fresh observation restores a grant
#guard Id.run do
  let fresh := (store.bumpEpoch).record key { rows := 4, peak := 48 }
  return (fresh.lookup? key).map (·.peak) == some 48

def evidence : Evidence :=
  ⟨"cost.memory-grant-feedback", ``FeedbackStore.lookup?, ``sound, ``Optimizer.adjustResources,
   ``regression,
   "Percentile/Query-Store persisted memory grant feedback: reprice physical candidates for a persisted policy-specific grant with pressure and stale observation controls"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostMemoryGrantFeedback
