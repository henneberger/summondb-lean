import SummonDB.DAG.Traversal.Indexed
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage
import SummonDB.Rules.Schedule

/-!
# `stream.skew-salted-minibatch` — salted partial counts across a mini-batch boundary

`stream.skew-salted-minibatch` is **not** a registered optimizer/rewrite rule id.
`standardRegistry.rules` contains no such rule and there is no `Rule` whose expansion
implements the salted-mini-batch co-optimization (the Flink properties
`table.exec.mini-batch.enabled` / `TWO_PHASE` / latency / size are runtime configuration,
not SummonDB IR). There is therefore nothing for `Optimizer.optimize` to select and no
`Evidence` is emitted for this topic.  Per the coverage policy the closest *real*
production primitives are exercised directly instead:

* `Stream.Maintenance.partialCount` — the executable salted, mini-batch-split partial
  count (`salt` buckets chosen from the hot-row threshold).
* `Stream.Maintenance.partialCount_eq` — the production theorem tying that salted
  mini-batch count back to the unsalted `SummonDB.count`.
* `Stream.saltedCountStar_sound` / `Stream.Maintenance.countPartitions_eq` — the salt
  cancellation law.

The mini-batch boundary is exactly the `take batchSize` / `drop batchSize` split: rows
before the boundary are salted and counted independently of the rows after it, and the
two partial results are added at the boundary.

-- GAP: no registered rule performs this co-optimization, so no `Optimizer.optimize`
-- selection, cost comparison or `Evidence` witness is asserted for the topic.
-/

namespace SummonDB.Tests.Coverage.StreamSkewSaltedMinibatch

open DAG SummonDB.Stream Verification SummonDB.Rules.Stream

private def ruleId : String := "stream.skew-salted-minibatch"

/-- No registered rule implements this topic: the id is absent from the production
    registry (checked against the real `standardRegistry`, not a locally built list). -/
theorem not_registered : ruleId ∉ standardRegistry.rules.map (·.id) := by native_decide

/-- The `streamFamily` of rules likewise carries no such id. -/
theorem not_in_stream_family : ruleId ∉ streamFamily.map (·.id) := by decide

/-! ## The production mini-batch / salt configuration -/

/-- `batchSize = 3` puts the boundary after three of the six input rows; `hotRows = 2`
makes the hot-row threshold fire so `salt` returns `extraShards + 1 = 5` buckets. -/
private def maint : Maintenance :=
  { batchSize := 3, hotRows := 2, extraShards := 4 }

/-- Four hot rows for key `1` plus two cold rows, written through the mini-batch boundary. -/
private def input : Table :=
  [[1, 10], [1, 20], [1, 30], [1, 10], [2, 40], [2, 50]]

#guard input.length == 6
#guard (maint.salt input) == 5
#guard (maint.salt (input.take 3)) == 5
#guard ((input.take maint.batchSize).length, (input.drop maint.batchSize).length) == (3, 3)

/-! ## The salted mini-batch partial count -/

/- Production `partialCount` on the full six-row batch: `3 + 3 = 6`. -/
#guard maint.partialCount input == 6

/- The same count is obtained by summing the two mini-batch partial counts. -/
#guard maint.partialCount input ==
  maint.partialCount (input.take maint.batchSize) + maint.partialCount (input.drop maint.batchSize)

/- Salted `COUNT(*)` over `B` buckets cancels exactly: the sum of the per-bucket counts
    equals the un-salted row count. -/
#guard ((saltBuckets 5 rowBucket input).map SummonDB.count).sum == SummonDB.count input
#guard (saltBuckets 5 rowBucket input).map SummonDB.count == [0, 4, 2, 0, 0]

/- Empty input and a single row are the two boundary shapes. -/
#guard maint.partialCount [] == 0
#guard maint.partialCount [[1, 1]] == 1
#guard ((saltBuckets 5 rowBucket []).map SummonDB.count).sum == 0

/-- NULL keys still count: `COUNT(*)` is not a nullable aggregate. -/
private def withNulls : Table := [[.null, 1], [.null, 2], [1, 3], [1, 4]]
#guard maint.partialCount withNulls == 4
#guard ((saltBuckets 5 rowBucket withNulls).map SummonDB.count).sum == 4

/-! ## The production soundness law -/

/-- Every mini-batch split of every table gives back exactly `SummonDB.count`. -/
theorem partialCount_boundary_eq (m : Maintenance) (rows : Table) :
    m.partialCount rows = SummonDB.count rows :=
  m.partialCount_eq rows

/-- Consequently the salted mini-batch partial count agrees with the unsalted count on
    the concrete input, independently of the `#guard`s above. -/
theorem partialCount_input : maint.partialCount input = 6 := by
  rw [Maintenance.partialCount_eq]
  rfl

/-- The salt partition cancels for any positive bucket count, in particular for the
    `extraShards + 1 = 5` buckets the hot threshold selects. -/
theorem salt_partition_cancels :
    ((saltBuckets (maint.salt input) rowBucket input).map SummonDB.count).sum =
      SummonDB.count input :=
  saltedCountStar_sound (by decide) rowBucket input

/-- Two-phase salt cancellation: summing bucket counts of both mini-batches equals the
    total row count. -/
theorem two_phase_cancels :
    (((saltBuckets 5 rowBucket (input.take 3)).map SummonDB.count).sum) +
    (((saltBuckets 5 rowBucket (input.drop 3)).map SummonDB.count).sum) = 6 := by
  rw [saltedCountStar_sound (by decide), saltedCountStar_sound (by decide)]
  rfl

/-- A single-bucket salt is degenerate and still exact. -/
theorem single_bucket_exact :
    ((saltBuckets 1 rowBucket input).map SummonDB.count).sum = 6 := by
  rw [saltedCountStar_sound (by decide)]
  rfl

/-! ## Negative controls -/

/-- A wrong bucket count is refuted: `0` buckets cannot cover the rows. -/
theorem zero_buckets_loses_rows :
    ((saltBuckets 0 rowBucket input).map SummonDB.count).sum ≠ SummonDB.count input := by
  decide

/-- The salted mini-batch count is not the count of a single bucket. -/
theorem partial_not_single_bucket :
    maint.partialCount input ≠ ((saltBuckets 5 rowBucket input).map SummonDB.count).headD 0 := by
  native_decide

/- A non-matching source name is unrelated to the salted partial count: the production
    primitive is keyed by the table, not by a relation name. -/
#guard (saltBuckets 5 rowBucket ((fun (_ : String) => ([] : Table)) "events")).length == 5

end SummonDB.Tests.Coverage.StreamSkewSaltedMinibatch
