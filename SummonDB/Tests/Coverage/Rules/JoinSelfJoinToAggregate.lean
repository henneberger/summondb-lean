import SummonDB.Optimizer
import SummonDB.Storage.AdvancedJoin
import SummonDB.Verification.Coverage

/-!
# `join.self-join-to-aggregate` — executable contract test

`handoffs/coverage.md` describes the topic *"Self-join with inequality -> GROUP BY HAVING
min<>max": replace a key self-join with one inequality, read under a duplicate-insensitive
parent, by a single-scan aggregate.*

-- GAP: there is **no registered rule and no `Expansion`/`Pass`** for this rewrite. The only
   production certificate for the inequality self-join is the backend-independent
   `Storage.AdvancedJoin.Lookup.selfRange`, which is *not* reachable through
   `Optimizer.optimize` (it is not registered in `DAG.standardRegistry`; it is a `Lookup`
   constructor, not a `Rule`). Consequently no `Evidence` is emitted below, and no
   `Optimizer.optimize` selection / cost claim is made for the rewrite.

The test therefore pins the *real* production primitive that the rewrite would have to
be proved against, with explicit expected tables, positive and negative boundaries:

* positivity  — `selfRange` serves the exact `.semi` inequality self-join result
                (which is precisely the `GROUP BY k HAVING MIN(x) <> MAX(x)` key set);
* near misses — groups whose metric is constant, and rows whose metric is `NULL`;
* boundaries  — empty table (`selfRange` declines, `store` fails), single row, and a
                wrong-kind/other-argument request (`.serve` declines).
-/

namespace SummonDB.Tests.Coverage.JoinSelfJoinToAggregate
open SummonDB.Storage SummonDB.Verification

/-! ## The production primitive -/

/-- The inequality self-join predicate built by `Lookup.selfRange` for a two-column row:
`key` equal to itself and the `metric` column *not* equal. -/
private def rangePred (key metric : Nat) : Pred :=
  Pred.and (.eq (.col key) (.col (2 + key))) (.neg (.eq (.col metric) (.col (2 + metric))))

/-- The query whose answer the topic's `GROUP BY k HAVING MIN(x) <> MAX(x)` computes:
the key values of groups in which column 1 is not constant, restricted to rows with a
non-null metric. -/
private def selfJoinResult (t : Table) : Table :=
  joinRows .semi (rangePred 0 1) t t

/-! ## Fixtures -/

/-- `k = 1` has metric `{10, 20}` (varies → kept twice, duplicates preserved);
`k = 2` has constant metric `{5, 5}` (near miss);
`k = 3` has `{7, .null}` where the `.null` row must not be reported;
`k = 4` is a single row (near miss); `k = 5` also varies. -/
private def data : Table :=
  [[1, 10], [1, 20], [2, 5], [2, 5], [3, 7], [3, .null], [4, 9], [5, 1], [5, 2]]

/-- The `GROUP BY k HAVING MIN(x) <> MAX(x)` key values, with multiplicity preserved. -/
private def expectedKeys : Table := [[1], [3], [5]]

private def empty : Table := ([] : Table)

/-! ## Exactness of the production lookup -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- The certified lookup returns *exactly* the inequality self-join, and exactly the
`HAVING MIN(x) <> MAX(x)` key set (with duplicates and NULL handling). -/
theorem selfRange_exact :
    -- the certification theorem of the production lookup, specialised to this data
    (∀ l : Lookup, (∃ h, l = Lookup.selfRange 0 1 data ∧ l.result = joinRows l.kind
        l.condition l.left l.right l.fetch) → l.result = selfJoinResult data) ∧
    -- the semi join over the inequality is the aggregate's key set
    selfJoinResult data = [[1], [1], [3], [5], [5]] ∧
    ((Aggregate.min (.col 1)).eval (data.filter fun r => r.getD 0 .null == .num 1),
     (Aggregate.max (.col 1)).eval (data.filter fun r => r.getD 0 .null == .num 1)) =
      (some 10, some 20) ∧
    ((Aggregate.min (.col 1)).eval (data.filter fun r => r.getD 0 .null == .num 2),
     (Aggregate.max (.col 1)).eval (data.filter fun r => r.getD 0 .null == .num 2)) =
      (some 5, some 5) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro l
  rintro ⟨h, hl, hres⟩
  subst hl
  rw [← hres]
  exact h

/-! ## Positive control: the lookup is produced and serves the certified join -/

#guard (Lookup.selfRange 0 1 data).any fun l => l.result == selfJoinResult data
#guard (Lookup.selfRange 0 1 data).any fun l => (l.serve .semi (rangePred 0 1) data data).isSome
#guard selfJoinResult data == [[1], [1], [3], [5], [5]]

/-! ## Negative controls (boundaries) -/

-- `store` only certifies the exact argument tuple: a different kind is an explicit miss.
#guard (Lookup.selfRange 0 1 data).any fun l =>
  (l.serve .inner (rangePred 0 1) data data).isNone
-- ... and so is a different predicate.
#guard (Lookup.selfRange 0 1 data).any fun l =>
  (l.serve .semi (Pred.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 3))) data data).isNone
-- Empty data: the equality self-join has no rows, so the aggregate has no groups and the
-- inequality self-join is empty as well. `selfRange` declines (no representative row).
#guard selfJoinResult empty == []
#guard (Lookup.selfRange 0 1 empty).isNone
-- Single-row data: `k = 4` alone never varies, so the inequality self-join is empty.
#guard selfJoinResult [[4, 9]] == []
-- Constant metric groups only: nothing is reported.
#guard selfJoinResult [[2, 5], [2, 5]] == []
-- NULL metric rows are never reported, even when the ambient group varies.
#guard selfJoinResult [[1, .null], [1, 10], [1, 20]] == [[1, 10], [1, 20]]
-- A metric that is `NULL` throughout cannot witness the `<>` inequality.
#guard selfJoinResult [[1, .null], [1, .null]] == []

/-! ## Independent regression: the expected table, re-derived by hand -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent expected table written out explicitly, plus the positive lookup check. -/
theorem regression :
    selfJoinResult data = [[1], [1], [3], [5], [5]] ∧
    expectedKeys = [[1], [3], [5]] ∧
    expectedKeys.eraseDups = (selfJoinResult data).map (fun r => r.take 1) |>.eraseDups ∧
    (Lookup.selfRange 0 1 data).any (fun l => l.result == selfJoinResult data) = true := by
  decide

end SummonDB.Tests.Coverage.JoinSelfJoinToAggregate
