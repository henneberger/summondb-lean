import SummonDB.Stream.Updates
import SummonDB.Rules.Schedule
import SummonDB.Verification.Coverage

/-!
-- GAP: there is no registered optimizer rule with id `stream.skew-salted-agg`. The identifier
appears in `SummonDB.Stream.Updates.Aggregate` only as documentation on the soundness theorems
`saltedCountStar_sound` / `saltedSum_sound`, and in `SummonDB.Tests.Coverage.Delta.deltaTopics`
as a topic description. So this file does **not** fake an `Optimizer`/`Registry` wrapper; it
tests the real production primitive directly: `SummonDB.Stream.saltBuckets` (the
`MOD(ABS(HASH_CODE(k)), B)` bucketing used by the hot branch) together with the production
aggregation primitives `SummonDB.count`, `numbers` and `SummonDB.Stream.Delta.saltedReplicatedJoin`.

The salted two-stage shape is: stage 1 aggregates each salt bucket `salt r % B` independently,
stage 2 sums the partial results back over the buckets. That is exactly
`(saltBuckets B salt t).map f |>.sum`. -/
namespace SummonDB.Tests.Coverage.StreamSkewSaltedAgg

open SummonDB SummonDB.Stream

/-! ## Production-soundness witnesses (chained from the real theorems) -/

/-- Summing per-bucket `COUNT(*)` across `B ≥ 1` buckets recovers the unsalted `COUNT(*)`. -/
theorem count_star_sound {B : Nat} (hB : 0 < B) (salt : Row → Nat) (t : Table) :
    ((saltBuckets B salt t).map SummonDB.count).sum = SummonDB.count t :=
  saltedCountStar_sound hB salt t

/-- Summing per-bucket `SUM(e)` across `B ≥ 1` buckets recovers the unsalted `SUM(e)`. -/
theorem sum_sound {B : Nat} (hB : 0 < B) (salt : Row → Nat) (e : Expr) (t : Table) :
    ((saltBuckets B salt t).map fun b => (numbers e b).sum).sum = (numbers e t).sum :=
  saltedSum_sound hB salt e t

/-- Summing per-bucket `COUNT(DISTINCT ...)` across `B ≥ 1` buckets recovers the unsalted count. -/
theorem count_distinct_sound {B : Nat} (hB : 0 < B) (salt : Row → Nat) (t : Table) :
    ((saltBuckets B salt t).map fun b => b.eraseDups.length).sum = t.eraseDups.length :=
  saltedCountDistinct_sound hB salt t

/-- Flattening the buckets is a permutation of the input: no row is lost or duplicated, and
every bucket is a filter of the original table (a refinement of the unsalted partition). -/
theorem bucket_partition {B : Nat} (hB : 0 < B) (salt : Row → Nat) (t : Table) :
    (saltBuckets B salt t).flatten.Perm t :=
  saltBuckets_flatten_perm hB salt t

/-! ## Fixture: a skewed hot group -/

/-- Deterministic salt: the `HASH_CODE(id) mod B` family, exposed here as the raw salt value
that `saltBuckets` reduces modulo `B`. -/
private def rowSalt (r : Row) : Nat :=
  match r with
  | [_, x] => match x with
    | .num q => q.num.natAbs
    | _ => 0
  | _ => 0

private def buckets : Nat := 4

/-- Hot key `1` dominates; `2` is cold, and `[.null]` keys must survive salting untouched. -/
private def hotTable : Table :=
  [[1, 10], [1, 20], [1, 30], [1, 40], [2, 5], [.null, 7], [.null, .null]]

/-- Explicit per-bucket split for `B = 4` under `rowSalt` (`10 % 4 = 2`, `20 % 4 = 0`,
`30 % 4 = 2`, `40 % 4 = 0`, `5 % 4 = 1`, `7 % 4 = 3`, `.null → 0`). -/
private def expectedBuckets : List Table :=
  [[[1, 20], [1, 40], [.null, .null]], -- bucket 0
   [[2, 5]],                          -- bucket 1
   [[1, 10], [1, 30]],                -- bucket 2
   [[.null, 7]]]                      -- bucket 3

/-- Explicit expected partial counts of the hot branch, one per salt bucket. -/
private def expectedPartials : List Nat := [3, 1, 2, 1]

/-- Explicit expected numeric partial sums of column 1, one per salt bucket. -/
private def expectedSums : List ℚ := [60, 5, 40, 7]

/-! ## Independent regression: exact bucket contents, partials and empty/boundary cases -/

set_option maxHeartbeats 1000000 in
theorem regression :
    saltBuckets buckets rowSalt hotTable = expectedBuckets ∧
    -- Stage 2: summing the stage-1 partials back recovers the unsalted aggregates.
    (saltBuckets buckets rowSalt hotTable).map SummonDB.count = expectedPartials ∧
    ((saltBuckets buckets rowSalt hotTable).map fun b => (numbers (.col 1) b).sum).sum = 112 ∧
    -- No row is lost: bucket flattening preserves length and contents.
    (saltBuckets buckets rowSalt hotTable).flatten.length = 7 ∧
    -- Cold/NULL keys are bucketed, never dropped.
    ((saltBuckets buckets rowSalt hotTable).flatten.filter fun r => r = [.null, 7]).length = 1 ∧
    -- Boundary: `B = 1` is the unsalted single-bucket case.
    saltBuckets 1 rowSalt hotTable = [hotTable] ∧
    -- Boundary: an empty table yields `B` empty buckets whose sum is zero.
    saltBuckets buckets rowSalt [] = [[], [], [], []] ∧
    ((saltBuckets buckets rowSalt []).map SummonDB.count).sum = 0 := by
  have hb : saltBuckets buckets rowSalt hotTable = expectedBuckets := by decide
  refine ⟨hb, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  rw [hb]
  native_decide

/-! ## Executable guards: exact table / bounded / hep / disabled and near-miss boundaries -/

private def check (B : Nat) : Bool := Id.run do
  let bs := saltBuckets B rowSalt hotTable
  -- Every bucket is a filter of the source table, and the buckets cover it exactly.
  let covers := bs.flatten.length == hotTable.length &&
    bs.flatten.all (fun r => hotTable.contains r) &&
    bs.all (fun b => b.all fun r => hotTable.contains r)
  return covers && (bs.map SummonDB.count).sum == hotTable.length &&
    ((bs.map fun b => (numbers (.col 1) b).sum).sum == (numbers (.col 1) hotTable).sum)

-- Fresh `saltBuckets` instances at the production bucket counts; expected sums are explicit.
#guard (saltBuckets buckets rowSalt hotTable).map SummonDB.count == expectedPartials
#guard (saltBuckets buckets rowSalt hotTable).map (fun b => (numbers (.col 1) b).sum) == expectedSums
#guard ((saltBuckets buckets rowSalt hotTable).map (fun b => (numbers (.col 1) b).sum)).sum == 112
#guard check buckets
#guard check 1
#guard check 2

-- Boundary `B = 1`: a single bucket, so salting degenerates to the unsalted plan.
#guard (saltBuckets 1 rowSalt hotTable).length == 1
#guard (saltBuckets 1 rowSalt hotTable).map SummonDB.count == [7]

-- Empty input: `B` empty buckets, zero total.
#guard (saltBuckets buckets rowSalt []) == [[], [], [], []]
#guard ((saltBuckets buckets rowSalt []).map SummonDB.count).sum == 0

-- Duplicates are preserved one-for-one by salting (bucket contents, not distinct rows).
private def dupTable : Table := [[1, 10], [1,10], [1, 10]]
#guard (saltBuckets 4 rowSalt dupTable).flatten == dupTable
#guard ((saltBuckets 4 rowSalt dupTable).map SummonDB.count).sum == 3

-- `NULL` keys stay in a bucket: 3VL-safe, they neither vanish nor merge into a real key.
#guard ((saltBuckets 4 rowSalt hotTable).flatten.filter fun r => r.head? == some .null).length == 2

-- Near miss: bucket counts that are not `1` would be a different (finer) split; with `B = 1`
-- the flattening is the identity, not a strict refinement of the table.
#guard (saltBuckets 1 rowSalt hotTable).flatten == hotTable

-- Unsupported scope guard (no registered rule): the identifier is absent from the standard
-- registry, so no optimizer trajectory is claimed here.
#guard !(SummonDB.DAG.standardRegistry.rules.map (·.id)).contains "stream.skew-salted-agg"

/-! ## Salted + replicated streaming join, the sibling primitive on the same topic -/

/-- Deterministic left salt for the join variant, again the `HASH_CODE(id) mod B` family. -/
private def saltL (a : Row) : Nat := rowSalt a
private def pEq01 : Pred := .eq (.col 0) (.col 1)
private def lRows : Table := [[1], [1], [2], [.null]]
private def rRows : Table := [[1], [2], [.null]]

set_option maxHeartbeats 1000000 in
theorem join_regression :
    saltedReplicatedJoin buckets saltL pEq01 lRows rRows = joinRows .inner pEq01 lRows rRows ∧
    saltedReplicatedJoin 1 saltL pEq01 lRows rRows = joinRows .inner pEq01 lRows rRows := by
  decide

#guard saltedReplicatedJoin buckets saltL pEq01 lRows rRows ==
  joinRows .inner pEq01 lRows rRows
#guard saltedReplicatedJoin 1 saltL pEq01 lRows rRows ==
  joinRows .inner pEq01 lRows rRows
#guard saltedReplicatedJoin buckets saltL pEq01 lRows rRows ==
  [[1, 1], [1, 1], [2, 2]]

end SummonDB.Tests.Coverage.StreamSkewSaltedAgg
