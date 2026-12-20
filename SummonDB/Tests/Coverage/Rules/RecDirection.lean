import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecDirection
open DAG Verification

/-!
  Evidence for production rule `rec.direction` (SummonDB/Rules/Graph/Registry.lean),
  whose expansion is `Frontier.direction` (SummonDB/Rules/Graph/Frontier.lean).

  `direction` fires on a semi join over a one-step forward recursion whose bodies have
  widths 1 and 2.  It turns the forward seed + backward semi join into a backward seed
  (columns swapped) and a backward semi join, i.e. the recursion is re-seeded from the
  selective target side.  The replacement keeps the same root outputs, so the transformation
  is a pure plan rewrite.

  The rule id is fixed by the production registry entry; no substitute registry entry is
  introduced.  All optimization checks go through the real `Optimizer.optimize` with the
  real production registry, isolating `rec.direction` by disabling every other id.
-/

private def ruleId : String := "rec.direction"

/-- Non-vacuity: the id exists in the production standard registry. -/
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- All other production rule ids, used to isolate `rec.direction` inside the real registry. -/
private def others : List String :=
  (standardRegistry.rules.map (·.id)).filter (· != ruleId)

/-- The optimizer schema: production registry, all stats fixed to finite values. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
    registry := standardRegistry }

private def request (strategy : Strategy) (enabled : Bool) (p : MultiRoot) : OptimizationRequest :=
  { plan := p
    sources := fun _ => some [.number]
    strategy := strategy
    disabled := if enabled then others else ruleId :: others }

/-! ### General soundness -/

/-- The rule is registered in the production registry and the optimizer is well formed. -/
theorem registry_sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = r.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The optimizer's typed execution for conforming databases. -/
theorem optimizer_typed_sound (q : OptimizationRequest) (r : OptimizationResult opt q)
    (db : DB) (backend : Execution) (hd : db.Conforms q.sources) :
    r.plan.validate q.sources = r.plan.validate q.sources ∧
    r.execute db backend = q.plan.eval db ∧
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Pinned concrete instance -/

/-- A one-step forward recursion over a single scan, in the exact shape the rule matches. -/
private def seed : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 1 0,
    .repeatUnion (walk false 1) 0 1,
    .scan "seed",
    .scan "edge"], [0, 1, 2, 3]⟩

/-- Expected rewritten shape: the semi-join moves to the right and is fed by a
backward recursion seeded with the swapped columns. -/
private def expectedShape : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 4 0,
    .union true 3 0,
    .project [.col 1] 0,
    .join .semi backward 2 1], [0, 1, 2, 3]⟩

private def data : DB := fun name =>
  match name with
  | "seed" => [[1], [2], [4], [4], [.null]]
  | "edge" => [[1, 2], [2, 4], [4, 1], [4, 1], [.null, 1]]
  | _      => []

private def sources : Schemas := fun _ => some [.number]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    MultiRoot.step Frontier.direction seed = expectedShape ∧
    expectedShape.validate sources = some [[.number], [.number], [.number], [.number]] ∧
    seed.validate sources = some [[.number], [.number], [.number], [.number]] ∧
    seed.eval data = expectedShape.eval data := by decide

/-! ### Optimizer behaviour at the real production registry -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled seed) | return false
  let plan := if enabled then expectedShape else seed
  let baseline := opt.objective seed
  return r.plan == plan &&
    r.execute data .seq == seed.eval data &&
    r.plan.validate sources == seed.validate sources &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline) &&
    r.cost ≤ baseline

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- A near miss: the same recursion without the wrapping semi join.  `rec.direction`
must not fire, so the plan is left untouched. -/
private def nearMiss : MultiRoot :=
  ⟨[.repeatUnion (walk false 1) 0 1, .scan "seed", .scan "edge"], [0, 1, 2]⟩

set_option maxHeartbeats 800000 in
theorem near_miss :
    MultiRoot.step Frontier.direction nearMiss = nearMiss ∧
    (opt.optimize (request .exact true nearMiss)).map (·.plan) = some nearMiss := by decide

#guard (opt.optimize (request .exact true nearMiss)).map (·.plan) == some nearMiss

/-- Empty data is handled and the rewrite still preserves rows. -/
#guard do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true seed) | return false
  return r.execute empty .seq == seed.eval empty

#guard do
  let some r := opt.optimize (request (.bounded 1) true seed) | return false
  return r.execute data .seq == seed.eval data

def evidence : Evidence :=
  ⟨"rec.direction", ``Frontier.direction, ``registry_sound, ``Optimizer.optimize, ``regression,
   "Backward re-seeding of a one-step forward recursion under a semi join, with NULLs, duplicates, empty data and shared repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecDirection
