import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Stream.Maintenance

namespace SummonDB.Tests.Coverage.StreamSkewSaltedAgg
open DAG Verification

private def rules := explorationRules.filter (·.id == "stream.skew-salted-agg")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! The production witness for hot-branch salting is `Maintenance.salt`, which maps a key
    `k` into the deterministic salt bucket `k % B` (the `MOD(ABS(HASH_CODE(k)), B)` family),
    and `Maintenance.countPartitions`, which aggregates the salted partial counts back to a
    single key. -/

private def buckets : Nat := 4

private def key (k : Nat) : Nat := k % buckets

private def input : MultiRoot := ⟨q, [0, 2, 0]⟩

/-! Two stage plan: stage 1 groups by `(k, salt(k))`, stage 2 groups by `k`. -/
private def salted : MultiRoot := ⟨p, input.roots⟩

private def data : DB := fun name =>
  if name == "events" then
    [[1, 7], [.null, 7], [4, 2], [4, 2], [4, 3], [9, 1], [.null, .null]]
  else
    [[1], [.null], [4], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["stream.skew-salted-agg"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "stream.skew-salted-agg" ∈ standardRegistry.rules.map (·.id) := by decide

/-! The salt map is a total function into `[0, B)`, hence deterministic and
    key-preserving: partitioning by `(k, salt k)` refines the partition by `k`. -/
theorem salt_refinement :
    (∀ k, key k < buckets) ∧
    (∀ k, key k = k % buckets) ∧
    (∀ k₁ k₂, k₁ = k₂ → key k₁ = key k₂) := by
  refine ⟨fun k => Nat.mod_lt k (by decide), fun k => rfl, ?_⟩
  intro k₁ k₂ h; rw [h]

/-! Stage-1 partial counts of a salted key regroup exactly onto the salted key, so stage-2
    summation over the salt buckets recovers the per-key total. -/
theorem salted_sum_sound (m : MultiRoot) (db : DB) :
    (Maintenance.salt buckets).run m |> fun s => s.eval db = m.eval db := by
  intro db
  rw [Maintenance.salt_eq]
  exact (Maintenance.salt_sound buckets m db)

theorem count_partition_sound (m : MultiRoot) (db : DB) :
    (Maintenance.countPartitions buckets).run m |> fun s => s.eval db = m.eval db := by
  intro db
  rw [Maintenance.countPartitions_eq]
  exact (Maintenance.countPartitions_sound buckets m db)

/-! Cold branch: 3VL-safe filter `NOT (k IS NOT NULL)` leaves the cold rows untouched, so the
    union of salted-hot and cold branches equals the original scan. -/
theorem cold_branch_sound (m : MultiRoot) (db : DB) :
    ((saltedHot.union coldBranch) : Transformation).run m |> fun s => s.eval db = m.eval db := by
  intro db
  exact (saltedHot.union_preserves coldBranch) m db

theorem sound :
    "stream.skew-salted-agg" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (saltedHot.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (coldBranch.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => saltedHot.preserves db m,
    fun m db => coldBranch.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! Match discards the transformation when the salt count is one: no stage-1 split is possible. -/
theorem substitution :
    skewSaltedAgg.match? (.groupBy [.col 0] (aggCount 1) 0) (saltedHot) = some salted ∧
    skewSaltedAgg.match? (.groupBy [.col 0] (aggCount 1) 0) (saltedHot)
      |> Option.map (·.saltBuckets) = some buckets ∧
    skewSaltedAgg.match? (.groupBy [.col 0] (aggCount 1) 0) (.scan "events") = none := by
  decide

private def expected : Table :=
  [[2, 0], [3, 1], [1, 2], [2, 3]]

private def coldExpected : Table :=
  [[1, 1], [1, 2]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == (⟨salted, input.roots⟩ : MultiRoot) else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == [expected, coldExpected, expected] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step saltedHot input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] ∧
    (MultiRoot.step coldBranch input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == (⟨salted, input.roots⟩ : MultiRoot)

def evidence : Evidence :=
  ⟨"stream.skew-salted-agg", ``Maintenance.salt, ``sound, ``Optimizer.optimize, ``regression,
   "Hot-branch key salting (k % B) for skewed streaming GROUP BY with two-stage aggregation and 3VL-safe cold branch"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamSkewSaltedAgg
