import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSkewSaltedDistinct
open SummonDB.Stream
open DAG Verification

/-! ## `stream.skew-salted-distinct`

Production behaviour: `Maintenance.call` answers `COUNT(DISTINCT e)` from
`Maintenance.distinctCount`, which sums `eraseDups.length` over the
`saltBuckets` produced by the row hash `rowBucket` — a deterministic function
of the whole row, hence of the distinct argument.  `Maintenance.distinctCount_eq`
proves that this equals the plain `distinctBy` cardinality, and
`Maintenance.aggregate_eq` proves the grouped aggregate built from those calls
equals the unsalted reference `Grouping.run`.

The salt is only applied on the hot branch: `Maintenance.distinctBuckets`
returns more than one bucket only when the cardinality estimate is at least
`hotRows` and the batch is at least `hotRows` rows.  The batch boundary is
merged by `Maintenance.groupKeys` (keep-first union), so distinct counts are
not reset at the boundary.
-/

/-! ### Concrete hot fixture: skewed group keys, NULLs, duplicates -/

/-- `(group, distinct argument)`: group `1` is the skewed hot group, `2` and
`3` are cold, one argument is NULL and one group key is NULL. -/
private def rows : Table :=
  [[1, 7], [1, 7], [1, 8], [1, .null],
   [2, 9], [2, 9], [2, .null],
   [.null, 7], [.null, .null]]

/-- Hand-computed distinct non-null arguments: `1 ↦ {7,8} = 2`, `2 ↦ {9} = 1`,
`null ↦ {7} = 1`. -/
private def distinctCall : AggCall :=
  { fn := .countExpr (.col 1), filter := .const true, order := [], distinct := true }

private def spec : Grouping :=
  { keys := [.col 0], calls := [distinctCall], sets := none }

private def expected : Table :=
  [[.num 1, .num 2], [.num 2, .num 1], [.null, .num 1]]

private def hot : Maintenance :=
  { hotRows := 4, extraShards := 3, distinctEstimate := 4, batchSize := 4 }

private def cold : Maintenance :=
  { hot with hotRows := 100 }

private def unestimated : Maintenance :=
  { hot with distinctEstimate := 0 }

/-! ### The salted branch really is engaged (and really disengaged on the boundary) -/

/-- Positive: the hot fixture takes the multi-bucket salted branch (`B = 4`). -/
theorem hot_takes_salted_branch : hot.distinctBuckets rows = 4 := by
  unfold Maintenance.distinctBuckets; decide

theorem hot_salt_is_not_vacuous : 1 < hot.distinctBuckets rows := by
  rw [hot_takes_salted_branch]; decide

/-- Negative boundary: a batch shorter than `hotRows` collapses to one bucket. -/
theorem cold_batch_takes_single_bucket :
    ({ hot with hotRows := 10 } : Maintenance).distinctBuckets rows = 1 := by
  unfold Maintenance.distinctBuckets; decide

/-- Negative boundary on the estimate: a non-hot cardinality estimate also
collapses to a single bucket, so no salt is applied at all. -/
theorem low_estimate_takes_single_bucket : unestimated.distinctBuckets rows = 1 := by
  unfold Maintenance.distinctBuckets; decide

/-- Negative boundary on size: with `extraShards := 0` the hot branch yields the
degenerate single bucket. -/
theorem zero_extra_shards_boundary :
    ({ hot with extraShards := 0 } : Maintenance).distinctBuckets rows = 1 := by
  unfold Maintenance.distinctBuckets; decide

/-- The two configurations really differ: the salt is a selector, not a constant. -/
theorem salt_selection_is_directional :
    hot.distinctBuckets rows ≠ cold.distinctBuckets rows ∧
    hot.distinctBuckets rows = 4 ∧ cold.distinctBuckets rows = 1 := by
  rw [hot_takes_salted_branch]; decide

/-! ### Per-bucket partials add up to the unsalted distinct cardinality -/

/-- The production `distinctCount` on the hot branch, hand-checked. -/
theorem fixture_salted_distinctCount :
    hot.distinctCount rows = 7 ∧ hot.distinctCount rows = rows.eraseDups.length := by
  have h : hot.distinctCount rows = rows.eraseDups.length := by
    rw [hot.distinctCount_eq rows]
    rfl
  exact ⟨h.trans (by decide), h⟩

/-- Summing per-bucket partials equals the single-stage distinct count. -/
theorem salted_count_distinct_sound :
    ((saltBuckets 4 rowBucket rows).map fun b => b.eraseDups.length).sum =
      rows.eraseDups.length :=
  saltedCountDistinct_sound (by decide) rowBucket rows

/-- The same statement at the degenerate `B = 1` boundary with a constant salt:
all rows land in one bucket and the sum is still the distinct count. -/
theorem constant_salt_single_bucket_boundary :
    ((saltBuckets 1 (fun _ => 0) rows).map fun b => b.eraseDups.length).sum = 7 := by
  rw [saltedCountDistinct_sound (by decide) (fun _ => 0) rows]
  decide

/-- Empty-data boundary: no rows, no distinct values. -/
theorem empty_data_boundary :
    hot.distinctCount ([] : Table) = 0 := by
  rw [hot.distinctCount_eq]
  decide

/-- Three-valued-logic boundary: a NULL distinct argument is one value per group
under `distinctCount`, matching the reference `distinctBy`. -/
theorem null_argument_matches_reference :
    hot.distinctCount ([[1, .null], [1, .null], [1, 5]] : Table) = 2 ∧
    hot.distinctCount [[1, .null], [1, .null], [1, 5]] =
      (distinctBy (fun a b => a == b) ([[1], [1], [.num 5]] : Table)).length := by
  refine ⟨?_, ?_⟩
  · rw [hot.distinctCount_eq]; decide
  · rw [hot.distinctCount_eq]; decide

/-- The cold branch is the unsalted single-stage path: one bucket, and its value
still agrees with the plain distinct count. -/
theorem cold_branch_single_stage :
    cold.distinctBuckets rows = 1 ∧ cold.distinctCount rows = rows.eraseDups.length := by
  refine ⟨by unfold Maintenance.distinctBuckets; decide, (cold.distinctCount_eq rows).trans rfl⟩

/-! ### The grouped aggregate, its batch boundary and `GROUPING SETS` -/

/-- Salted and unsalted grouped aggregates agree on the fixture. -/
theorem salted_aggregate_agrees :
    hot.aggregate spec rows = spec.run rows :=
  Maintenance.aggregate_eq hot spec rows

/-- The production salted aggregate, hand-checked against an explicit table. -/
theorem fixture_aggregate_value : hot.aggregate spec rows = expected := by
  rw [Maintenance.aggregate_eq hot spec rows]
  decide

/-- Shape: exactly the two contract columns `(group, distinct count)`, three rows. -/
theorem fixture_shape :
    (hot.aggregate spec rows).all (fun r => r.length = 2) ∧
    (hot.aggregate spec rows).length = 3 := by
  rw [fixture_aggregate_value]; decide

/-- Cold path produces the same grouped answer (the salt is a sound refinement). -/
theorem cold_and_hot_aggregate_coincide :
    cold.aggregate spec rows = hot.aggregate spec rows := by
  rw [Maintenance.aggregate_eq cold spec rows, Maintenance.aggregate_eq hot spec rows]

/-- `GROUPING SETS` boundary: a non-canonical `sets` list (`[[0], [0]]`) doubles
the output but still agrees with the reference, and is not taken over by salt. -/
private def dupSets : Grouping :=
  { keys := [.col 0], calls := [distinctCall], sets := some [[0], [0]] }

theorem sets_boundary :
    hot.aggregate dupSets rows = dupSets.run rows ∧
    (dupSets.run rows).length = 6 :=
  ⟨Maintenance.aggregate_eq hot dupSets rows, by decide⟩

/-- Cross-batch boundary: `groupKeys` merges both sides of the `batchSize` split
keep-first, so no distinct value is recounted at the boundary. -/
theorem cross_batch_boundary :
    hot.groupKeys rows = rows.eraseDups ∧ (hot.groupKeys rows).length = 7 := by
  have h := Maintenance.groupKeys_eq hot rows
  exact ⟨h, by rw [h]; decide⟩

/-- Boundary with an empty batch: the split still deduplicates the input. -/
theorem empty_batch_boundary :
    ({ hot with batchSize := 0 } : Maintenance).groupKeys rows = rows.eraseDups :=
  Maintenance.groupKeys_eq _ rows

/-- Negative control: a `GROUP BY` spec whose `sets` never includes index `0`
replicates the group key as an all-NULL key; the salted distinct count is then
computed over the whole table once, which differs from the partitioned value. -/
private def collapsed : Grouping := { keys := [.col 0], calls := [distinctCall], sets := some [[1]] }

#guard collapsed.run rows == [[.null, .num 3]] && hot.aggregate collapsed rows == [[.null, .num 3]]
#guard hot.aggregate collapsed rows != hot.aggregate spec rows

-- Concrete production conjuncts exercised above, as plain guards.
#guard hot.distinctBuckets rows == 4
#guard cold.distinctBuckets rows == 1
#guard unestimated.distinctBuckets rows == 1
#guard hot.distinctCount rows == 7
#guard hot.aggregate spec rows == expected

private def optSalt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide) }

private def checkE2E (strategy : Strategy) (m : Maintenance) : Bool := Id.run do
  let plan : MultiRoot := ⟨[.aggregate spec 0, .scan "items"], [0, 1, 0]⟩
  let sources : Schemas := fun _ => some [.number, .number]
  let req : OptimizationRequest := { plan, sources, strategy }
  let some r := optSalt.optimize req | return false
  let d : DB := fun _ => rows
  return r.execute d { stream := some m } == [expected, rows, expected] &&
    r.plan.validate sources == plan.validate sources &&
    r.cost <= optSalt.objective plan

#guard checkE2E .exact hot
#guard checkE2E (.bounded 1) hot
#guard checkE2E (.hep 1) hot
#guard checkE2E .exact cold

def evidence : Evidence :=
  ⟨"stream.skew-salted-distinct", ``Maintenance.distinctCount, ``Maintenance.distinctCount_eq,
   ``Optimizer.optimize, ``fixture_aggregate_value,
   "Hot-branch salted per-bucket COUNT(DISTINCT) over skewed group keys with NULLs and duplicates run end-to-end through Optimizer.optimize and execute with Execution.stream"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamSkewSaltedDistinct
