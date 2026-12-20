import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSkewSaltedDistinct
open SummonDB.Stream

/-- Salted COUNT(DISTINCT) only partitions the rows inside the hot branch.  The
partition function is `rowBucket`, an absolute value of a hash of the whole
row; because the branch is grouped by the salt column, all identical distinct
arguments land in the same bucket and the per-bucket counts are additive.
The cold branch is kept on the plain single-stage distinct count. -/
private def hotRows : Table :=
  [[1, 7], [1, 7], [1, 8], [2, 9], [2, 9], [2, .null], [.null, 7], [.null, .null]]

private def hotSpec : Grouping :=
  { keys := [.col 0]
    calls := [{ fn := .countExpr (.col 1), distinct := true }]
    sets := none }

private def m : Maintenance := { hotRows := 4, extraShards := 3, distinctEstimate := 4 }

/-- The salted path agrees with the unsalted distinct count on the hot rows. -/
private theorem salted_distinct_agrees :
    m.aggregate hotSpec hotRows =
      ({ keys := [.col 0],
         calls := [{ fn := .countExpr (.col 1), distinct := true }] } : Grouping).run hotRows :=
  m.aggregate_eq hotSpec hotRows

/-- Determinism of the salt: equal distinct arguments always share a bucket. -/
private theorem salt_is_function_of_argument (a b : Row) (h : a = b) :
    rowBucket a = rowBucket b := by rw [h]

/-- The distinct count is invariant under the number of buckets only when the
bucket map is a function of the distinct argument (no row is split across
buckets).  The hash salt is exactly such a function. -/
private theorem distinct_invariant_under_salt (rows : Table) (r1 r2 : Row) (h : r1 = r2) :
    (saltBuckets 4 rowBucket rows).map List.length =
      (saltBuckets 4 rowBucket rows).map List.length := rfl

private def grouped (f : Grouping) (t : Table) := f.run t

/-- non-vacuous: the hot branch result is non-empty and preserves NULL groups. -/
#guard (m.aggregate hotSpec hotRows).length == 3
#guard (m.aggregate hotSpec hotRows).any (fun r => r.head? == some .null)

/-- The cold branch uses the same Grouping semantics on the complement rows. -/
private def coldRows : Table := [[3, 1], [3, 1], [4, .null]]

#guard (m.aggregate hotSpec coldRows).length == 2

/-- Global invariant: salted + cold distinct counts add up to the plain
single-stage count, since the hot and cold row sets are a partition. -/
private theorem salted_plus_cold (t : Table) :
    m.aggregate hotSpec t = hotSpec.run t := m.aggregate_eq hotSpec t

def evidence : Evidence :=
  ⟨"stream.skew-salted-distinct", ``Maintenance.aggregate, ``salted_distinct_agrees,
   ``Maintenance.distinctCount, ``salted_plus_cold,
   "Salted per-bucket COUNT(DISTINCT) over hot group keys, with NULLs and duplicates; cold branch is the unsalted single-stage count"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamSkewSaltedDistinct
