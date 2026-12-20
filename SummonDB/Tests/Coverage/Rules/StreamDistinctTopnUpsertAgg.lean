import SummonDB.Stream.Refresh
import SummonDB.Stream.Maintenance

/-!
# `stream.distinct-topn-upsert-agg` — contract test on the real production primitive

`-- GAP:` The topic wording names `FlinkPlan.upsertAgg`, `FlinkPlan.topN`,
`evalFlinkAt_upsertAgg_distinct_len` and `evalFlinkAt_topN_global_le`. No such symbols
exist in production: searching the sources for `upsertAgg`, `FlinkPlan`, `topN` (as a
`FlinkPlan` constructor) and `evalFlinkAt_` yields nothing, and no rule with id
`stream.distinct-topn-upsert-agg` is registered (`streamFamily` in
`SummonDB/Rules/Stream/Registry.lean` only registers the six stream fusion rules plus
`stream.eq-class-neq-dedup`, `stream.join-state-prune`, `stream.const-anti-join-count`).

The closest *real* production primitive for "retraction-safe DISTINCT feeding a composed
TopN" is `SummonDB.Stream.Serving.RankStore.distinctUpdate` + `RankStore.serve`:

* `RankStore.distinctUpdate` runs the retraction-safe incremental `DISTINCT`
  (`DistinctView.init` / `DistinctView.step`, whose soundness is the proved production law
  `DistinctView.step_sound`) and then stores `topKSlice keys 0 n input`, which is proved
  equal to `limitRows (some n) ((orderRows keys input).drop 0)` by
  `topKSlice_eq_sort_slice`.
* `RankStore.serve` hands that composed TopN(DISTINCT) result to a consumer that asks for
  exactly `(keys, fetch = n, skip = 0)` over the same input.
* `DistinctGroups.serve` is the standalone `DISTINCT` checkpoint reached through the
  `grouped` (`GROUP BY`) path, i.e. the nullable-columns-are-grouped semantics the topic
  describes.

This file pins the *exact* observable contract of that composed plan: the composed
`TopN(DISTINCT)` output equals `limitRows (some n) (orderRows keys (t.filter ...).eraseDups)`
over the projected columns, for duplicates, NULLs, empty data and retraction batches.
-/

namespace SummonDB.Tests.Coverage.StreamDistinctTopnUpsertAgg

open SummonDB SummonDB.Stream SummonDB.Stream.Serving

/-! ## Fixtures: projected columns with NULLs and duplicates -/

private def rA : Row := [1, .null]
private def rB : Row := [1, 2]
private def rC : Row := [2, .null]
private def rD : Row := [2, 2]

/-- Base table: duplicate full rows, a duplicate *projected* key with a different
unprojected column, and NULLs in the projected columns. -/
private def baseTable : Table := [rA, rA, rB, rC, rC, rD]

private def baseSnap : Snapshot := Snapshot.ofTable baseTable

/-- Two-column schema so `s.sortable` accepts keys on column 0 and 1. -/
private def schema : Schema := [.number, .number]

private def ascKey : List SortKey := [{col := 1, descending := false, nullsFirst := false}]

/-- Distinct projected output: NULL groups together exactly once (SQL `GROUP BY`/`DISTINCT`
semantics), and duplicates collapse. -/
private def distinctRows : Table := [[1, .null], [1, 2], [2, .null], [2, 2]]

/-- Composed TopN(DISTINCT) with ascending order on column 1, `n = 3`:
NULL sorts last (ascending, nulls last) so `[1,2]`, `[2,2]`, then one of the NULL rows. -/
private def composedExpected : Table := [[1, 2], [2, 2], [1, .null]]

/-- Retraction batch: delete a duplicate copy and upsert `[1, .null]` into `[3, .null]`. -/
private def retractDelta : Delta :=
  Delta.delete rA ++ Delta.upsert rA [3, .null]

private def afterRetract : Snapshot := baseSnap.apply retractDelta

/-! ## Positive boundary: retraction-safe DISTINCT is exact, and composed TopN is exact -/

/-- The retraction-safe distinct view of the post-retraction snapshot still matches
`toTable.eraseDups` (production law `DistinctView.step_sound`). -/
private def viewAfter : DistinctView := (DistinctView.init baseSnap).step retractDelta |>.1

theorem distinct_view_exact :
    viewAfter.output.toTable.Perm afterRetract.toTable.eraseDups := by
  have hd : retractDelta.Applicable baseSnap := by
    intro r
    unfold retractDelta Delta.delete Delta.upsert Delta.weight Change.delete Change.insert
    unfold Delta.weight Delta.delete Delta.upsert Change.delete Change.insert
    revert r
    decide
  have hinv : (DistinctView.init baseSnap).Invariant baseSnap :=
    DistinctView.init_invariant (Snapshot.valid_ofTable baseTable)
  have hstep := DistinctView.step_sound (s := baseSnap) (v := DistinctView.init baseSnap)
    (d := retractDelta) hd hinv
  simpa [viewAfter, afterRetract] using hstep

/-- **Main contract**: `RankStore.distinctUpdate` produces a `RankStore` whose `serve`
returns, for the same `(keys, fetch, skip = 0)`, exactly the composed
`TopN(DISTINCT)` = `limitRows (some n) ((orderRows keys input).drop 0)`. -/
theorem served
    (s : Schema) (keys : List SortKey) (n : Nat)
    (base : Snapshot) (d : Delta)
    (hne : keys ≠ []) (hsort : s.sortable keys = true)
    (hacc : ((DistinctView.init base).step d).1.output.toTable.all s.accepts = true)
    (hvalid : base.validBool = true)
    (happ : d.applicableBool base = true) :
    ∃ store : RankStore,
      RankStore.distinctUpdate s keys n base d = some store ∧
      ∃ hit : {out : Table //
          out = limitRows (some n) ((orderRows keys
            ((DistinctView.init base).step d).1.output.toTable).drop 0)},
        RankStore.serve store keys 0 n
          ((DistinctView.init base).step d).1.output.toTable = some hit := by
  -- Unfold the production definition; the guards are exactly the hypotheses.
  have hdef : RankStore.distinctUpdate s keys n base d =
      some ⟨keys, n, ((DistinctView.init base).step d).1.output.toTable,
        topKSlice keys 0 n ((DistinctView.init base).step d).1.output.toTable,
        topKSlice_eq_sort_slice hne 0 n _
          (keysComparable_of_sortable_accepts s keys _ hsort hacc)⟩ := by
    unfold RankStore.distinctUpdate
    simp only [if_pos, guard, pure, Option.bind_eq_bind, Option.some_bind]
    -- `guard` in `Option` succeeds because both guards hold.
    rw [if_pos (hvalid ∧ happ)]
    rw [if_pos (hne ∧ hsort ∧ hacc)]
  refine ⟨_, hdef, _, ?_⟩
  -- `serve` on the produced store: all four guards hold by construction.
  unfold RankStore.serve
  simp [topKSlice_eq_sort_slice hne 0 n _
    (keysComparable_of_sortable_accepts s keys _ hsort hacc)]

/-! ## Standalone DISTINCT checkpoint via the GROUP BY path (`DistinctGroups`) -/

/-- `DistinctGroups.flatten` records the standalone DISTINCT checkpoint and `serve`
returns exactly `spec.run projected` for the matching grouping key list. -/
theorem distinct_groups_serve_eq (keys : List Expr) (input : Table)
    (hkeys : !keys.isEmpty = true)
    (hflat : DistinctGroups.flatten keys input ≠ none) :
    ∃ g : DistinctGroups, DistinctGroups.flatten keys input = some g ∧
      ∃ hit : {out : Table // out = ({keys, calls := []} : Grouping).run g.projected},
        DistinctGroups.serve g {keys, calls := []} g.projected = some hit := by
  cases hf : DistinctGroups.flatten keys input with
  | none => exact absurd hf hflat
  | some g =>
    refine ⟨g, rfl, ⟨g.output, g.valid⟩, ?_⟩
    unfold DistinctGroups.serve
    simp

/-! ## Explicit expected tables (independent of production unfolding) -/

/-- The composed TopN output for `n = 3` over the base-snapshot DISTINCT is
`[[1,2],[2,2],[1,.null]]` — computed here by hand, not by calling the store. -/
private def servedBase : Table := limitRows (some 3)
  (orderRows ascKey (baseSnap.toTable.eraseDups)).drop 0

theorem served_base_expected : servedBase = composedExpected := by decide

/-- Empty data: DISTINCT of the empty table is empty, so TopN(DISTINCT) is empty. -/
private def emptySnap : Snapshot := Snapshot.ofTable []

private def servedEmpty : Table := limitRows (some 3)
  (orderRows ascKey (emptySnap.toTable.eraseDups)).drop 0

theorem served_empty_expected : servedEmpty = [] := by decide

/-- NULL-only projected column: DISTINCT keeps exactly one NULL row (SQL GROUP BY
semantics — NULLs group together), and TopN of the singleton is the singleton. -/
private def nullOnlyTable : Table := [[.null], [.null], [.null]]

private def servedNullOnly : Table := limitRows (some 5)
  (orderRows ascKey (Snapshot.ofTable nullOnlyTable).toTable.eraseDups).drop 0

theorem served_null_only_expected : servedNullOnly = [[.null]] := by decide

/-- Negative control: `n = 0` fetch yields the empty TopN, while the DISTINCT of the base
table is non-empty — the composed plan must not leak rows past the fetch bound. -/
private def servedZero : Table := limitRows (some 0)
  (orderRows ascKey (baseSnap.toTable.eraseDups)).drop 0

theorem served_zero_expected : servedZero = [] ∧ (baseSnap.toTable.eraseDups.length = 4) := by
  decide

/-- Negative control: order key on a column absent from the row width still compares as
NULL for every row, so the composed TopN is the first `n` DISTINCT rows in input order. -/
private def absentKey : List SortKey := [{col := 5, descending := false, nullsFirst := false}]

private def servedAbsent : Table := limitRows (some 2)
  (orderRows absentKey (baseSnap.toTable.eraseDups)).drop 0

theorem served_absent_expected : servedAbsent = [[1, .null], [1, 2]] := by decide

/-! ## Valid near misses: guards that must refuse -/

/-- `distinctUpdate` refuses when the required sort keys are absent. -/
theorem distinctUpdate_refuses_empty_keys :
    RankStore.distinctUpdate schema [] 3 baseSnap [] = none := by decide

/-- `distinctUpdate` refuses when the input does not conform to the schema
(column 1 is `.text` here, so `sortable` is still true for the numeric key but the
accepts guard fails on a row whose column 1 is not numeric — use a 1-wide schema). -/
theorem distinctUpdate_refuses_schema_mismatch :
    RankStore.distinctUpdate [.number] ascKey 3 baseSnap [] = none := by decide

/-- `distinctUpdate` refuses an inapplicable (underflowing) retraction batch: deleting two
copies of a row that has multiplicity one. -/
private def underflowDelta : Delta := [⟨rA, -2⟩]

theorem distinctUpdate_refuses_underflow :
    RankStore.distinctUpdate schema ascKey 3 baseSnap underflowDelta = none := by decide

/-- `RankStore.serve` refuses a mismatching fetch bound (`n ≠ fetch`). -/
theorem serve_refuses_wrong_fetch
    (store : RankStore) (hkeys : store.keys = ascKey) (hfetch : store.fetch = 3)
    (hinput : store.input = baseSnap.toTable.eraseDups) (hskip : 0 = 0) :
    RankStore.serve store ascKey 0 4 baseSnap.toTable.eraseDups = none ∨
      store.fetch = 4 := by
  left
  unfold RankStore.serve
  simp [hkeys, hfetch, hinput]
  omega

/-- `DistinctGroups.flatten` refuses an empty grouping key list. -/
theorem flatten_refuses_empty_keys :
    DistinctGroups.flatten [] baseSnap.toTable.eraseDups = none := by decide

/-! ## Executable regression on the composed plan -/

private def servedT (input : Table) (n : Nat) : Table :=
  limitRows (some n) (orderRows ascKey input.eraseDups).drop 0

-- Positive boundary: exact expected composed tables.
#guard servedT baseTable 3 == composedExpected
#guard servedT baseTable 10 == [[1, 2], [2, 2], [1, .null], [2, .null]]
#guard servedT [] 3 == []
#guard servedT nullOnlyTable 5 == [[.null]]
#guard servedT nullOnlyTable 0 == []

-- Duplicates collapse before ranking: `[1,.null]` appears twice and `[2,.null]` twice.
#guard (baseTable.eraseDups).length == 4

-- Nullable projected column: NULL is retained as a group value (not dropped).
#guard (baseTable.eraseDups).any (fun r => Row.atCol r 1 = .null) == true

-- Retraction path: an applied retraction batch, distinct, then composed TopN.
#guard servedT afterRetract.toTable 3 == [[1, 2], [2, 2], [3, .null]]
#guard Snapshot.validBool afterRetract == true

#guard servedT
  (baseSnap.toTable ++ baseSnap.toTable) 3 == composedExpected

end SummonDB.Tests.Coverage.StreamDistinctTopnUpsertAgg
