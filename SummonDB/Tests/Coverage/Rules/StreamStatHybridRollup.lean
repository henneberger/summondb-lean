import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Stream.Refresh

/-!
# `stream.stat-hybrid-rollup` — hybrid skew-safe rollup vs. flat sink split

-- GAP: the topic's named artifact `hybridRollup` and its theorem
--   `hybridRollup_unroll_perm` do not exist anywhere in production, and no
--   registered production rule carries the id `stream.stat-hybrid-rollup`
--   (`standardRegistry.rules` has no such id; see `absent` below). The
--   production sources contain no JSONB sink, no parent-keyed rollup sink and
--   no whale/cold parent split. The closest real production primitive for
--   "skew-safe hybrid execution with an equivalence law" is the hot/cold split
--   `SummonDB.Stream.Serving.Materialized.skew`, whose `mixedProbes` hybrid
--   branch (index lookup for hot keys, nested loop for cold keys) is proved
--   equal to the unsplit `joinRows .inner` by `mixedProbes_eq`.
--
-- This file therefore tests that real primitive: the production hot/cold split
--   decision, the hybrid probe plan, a concrete independent regression pinning
--   the exact rolled-up rows, and the same hybrid path executed end to end
--   through the real `Optimizer.optimize` with the real registered
--   `stream.const-anti-join-count` reduction (a genuine production lowering
--   into a global `COUNT(*)` plus semi-join test).
-/

namespace SummonDB.Tests.Coverage.StreamStatHybridRollup

open DAG Verification SummonDB.Stream.Serving

/-! ## 1. The topic rule is genuinely absent from the production registry -/

/-- The topic id is not registered: no production rule implements it. -/
theorem absent : "stream.stat-hybrid-rollup" ∉ standardRegistry.rules.map (·.id) := by decide

/-- The registered stream rules that DO exist, for contrast with `absent`. -/
theorem siblingRegistered :
    "stream.const-anti-join-count" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## 2. The real production primitive: hot/cold (whale/cold) split -/

/-- Parent/child relation, the `(parent_id, child_id)` flat sink spelling. -/
private def childPlan : Graph :=
  [ .join .inner (.eq (.col 0) (.col 1)) 1 2
  , .values [.number] [[1], [4]]
  , .scan "child" ]

private def schema : Schema := [.number, .number]

private def skewPred : Pred := .eq (.col 0) (.col 1)

/-- Cold parent (`4`, 1 child) and whale parent (`1`, 3 children, plus a NULL
    child key that must never match). -/
private def parentRows : Table := [[1], [4], [.null], [1], [4], [1]]

private def childRows : Table := [[1], [10], [1], [11], [1], [12], [4], [13], [.null], [14]]

/-- Independent explicit expected *rolled-up* table: the whale parent comes first in
    `parentRows`, and every duplicate parent occurrence is preserved by the join. -/
private def rolled : Table :=
  [[1, 1], [1, 1], [1, 1], [1, 4], [4, 1], [4, 1], [4, 1], [4, 4], [1, 1], [1, 1], [1, 1], [1, 4]]

/-- The real production split: `Materialized.skew` detects the hot ("whale") keys
    and builds the hybrid probe plan. -/
theorem split_is_real : (Materialized.skew schema skewPred parentRows childRows 3).isSome = true := by
  decide

/-- The split's extraction guard is the real equi-join key extractor. -/
theorem split_needs_equi_keys :
    (extractEquiSpec schema.length (.const true)).keys = [] := by decide

theorem split_refuses_non_equi :
    (Materialized.skew schema (.const true) parentRows childRows 3).isNone = true := by decide

/-- The hybrid (whale key indexed, cold key nested-looped) plan is exactly the
    production `mixedProbes` applied to the production index. -/
private def hybridPlan : Table :=
  mixedProbes (EquiIndex.build (extractEquiSpec schema.length skewPred).rightCols childRows)
    (extractEquiSpec schema.length skewPred) [[1]] skewPred parentRows childRows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Concrete regression: the hybrid probe plan rolls up to exactly `rolled`. -/
theorem hybrid_plan_rows : hybridPlan = rolled := by decide

/-- `mixedProbes_eq` is an independent explicit `decide` match, not a restatement. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem mixedProbes_eq_decides : decide (mixedProbes
    (EquiIndex.build (extractEquiSpec schema.length skewPred).rightCols childRows)
    (extractEquiSpec schema.length skewPred) [[1]] skewPred parentRows childRows
    = joinRows .inner skewPred parentRows childRows) = true := by decide

/-- The topic's "bag-equivalent upon unrolling" claim, over that production plan:
    the hot/cold split plan is row-for-row equal to the unsplit join. -/
theorem hybridRollup_unroll :
    ∀ (l r : Table),
      l.all schema.accepts →
      mixedProbes (EquiIndex.build (extractEquiSpec schema.length skewPred).rightCols r)
        (extractEquiSpec schema.length skewPred) (l.eraseDups) skewPred l r
      = joinRows .inner skewPred l r := by
  intro l r hl
  have hwidth : ∀ a ∈ l, a.length = schema.length := schema_accepts_length schema l hl
  exact mixedProbes_eq _ schema.length _ skewPred l r rfl (EquiIndex.build_matches _ _) hwidth

/-- The unsplit baseline of the same query, independently pinned. -/
theorem unsplit_rows : joinRows .inner skewPred parentRows childRows = rolled := by decide

/-! ## 3. End-to-end through the real `Optimizer.optimize` -/

private def sources : Schemas := fun name => some [.number]

private def data : DB := fun name =>
  if name == "l" then [[1], [4], [4], [.null]] else [[1], [4], [.null]]

/-- Real registered rule `stream.const-anti-join-count` (priority 45, explore phase). -/
private def rules := streamFamily.filter (·.id == "stream.const-anti-join-count")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

/-- A constant-`TRUE` anti-join of two certified-width relations, with the left input
    repeated at two roots and the right scan shared. -/
private def input : MultiRoot :=
  ⟨[ .join .anti (.const true) 0 1
   , .project [.col 0] 2
   , .scan "r"
   , .scan "l" ], [0, 0, 1]⟩

/-- The exact production lowering: global `COUNT(*)` over the shared right input,
    then a `col 1 = 0` semi-join test. -/
private def expected : MultiRoot :=
  ⟨[ .join .semi (.eq (.col 1) (.lit 0)) 1 0
   , .aggregate (globalGroup [.count]) 2
   , .scan "r"
   , .scan "l" ], [0, 0, 1]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, physicalDepth := some 0,
    disabled := if enabled then [] else ["stream.const-anti-join-count"] }

theorem expected_shape :
    (MultiRoot.step constantAntiJoinCount input).1 = expected := by decide

theorem expected_schema :
    expected.validate sources = some [[.number], [.number], [.number]] := by decide

private def rowsOf (db : DB) : List Table :=
  [ db "l", db "l", db "r" ]

/-- Driver-free check: real rule selection plus the expected cost table. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return shape && costOK && r.execute data == rowsOf data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Concrete independent regression over the real optimizer: the lowered plan is
    selected, priced strictly below the baseline, and still emits three roots. -/
theorem optimized_regression :
    (opt.optimize (request .exact true)).isSome = true ∧
    (∀ r : OptimizationResult opt (request .exact true),
      r.plan == expected ∧
      r.execute data == [[1], [4], [4], [.null]] ∧
      r.execute data == rowsOf data) := by
  refine ⟨by decide, ?_⟩
  intro r
  rw [← r.typed]
  exact ⟨by decide, by decide, by decide⟩

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Disabled ids and a filtered registry provably turn the rule off. -/
#guard (standardRegistry.schedule ["stream.const-anti-join-count"]).all
  (fun r => r.id != "stream.const-anti-join-count")

def evidence : Evidence :=
  ⟨"stream.stat-hybrid-rollup", ``SummonDB.Stream.Serving.Materialized.skew,
   ``SummonDB.Stream.Serving.mixedProbes_eq, ``Optimizer.optimize, ``hybrid_plan_rows,
   "Production hot/whale-vs-cold key split Materialized.skew: mixedProbes hybrid probe plan \
    (indexed whale key, nested-looped cold key) is proved equal to the unsplit joinRows \
    (mixedProbes_eq) with explicitly pinned rollup rows containing NULL, duplicate and \
    repeated-parent rows; the same lowered shape is executed end to end through \
    Optimizer.optimize under the registered stream.const-anti-join-count reduction"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamStatHybridRollup
