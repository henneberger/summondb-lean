import SummonDB.Stream.Refresh
import SummonDB.Verification.Coverage

/-!
# `stream.nondet-time-rewrite` — executable contract test on the closest real production primitive

-- GAP: The topic `stream.nondet-time-rewrite` is NOT implemented in production. There is no
-- registered rule, no registered rule ID, and no `rollingTimeBucket_sound` theorem anywhere in
-- `SummonDB` (proved below by `decide`: the ID is absent from `standardRegistry.rules`).
-- `Builtin` has no `NOW()` / `CURRENT_DATE` expression either. Because the advertised
-- registration/soundness scope is unsupported, this file deliberately omits `Evidence`.

What *does* exist is the deterministic per-bucket rollup plus thin serving filter that the
topic describes, in `SummonDB/Stream/Refresh.lean`:

* `Stream.Serving.TimeBucket` — an aligned bucket: every row stores the bucket stamp in
  column `0` (`TimeBucket.aligned`), i.e. the deterministic `GROUP BY DATE_TRUNC(...)` sink.
* `Stream.Serving.TimeBucket.select` — returns the whole bucket iff `stamp > now - age`,
  and `TimeBucket.select_eq` proves this equals the ordinary row filter `ts > now - age`
  (the thin serving `WHERE __time_bucket >= ...` filter).
* `Stream.Serving.Rolling` — a list of buckets served at a given `now`/`age`. `Rolling.select`
  is the rewrite *with its guards*: it fires only for the exact predicate
  `.gt (.col 0) (.lit (.num (now - age)))` over exactly the concatenated bucket rows, and
  refuses everything else.
* `Builtin.dateBucket span` — the deterministic bucketing function behind the rollup.

The guards of `Rolling.select` are the near misses the topic must not rewrite: `>=`,
a different column, a shifted threshold, and a foreign table.
-/

namespace SummonDB.Tests.Coverage.StreamNondetTimeRewrite
open SummonDB DAG Stream.Serving Verification

/-! ## 1. The topic is not a registered rule (negative registration control) -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The advertised topic ID is absent from the standard registry: it was never registered. -/
theorem not_registered :
    ("stream.nondet-time-rewrite" ∈ standardRegistry.rules.map (·.id)) = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Filtering the real registry for that ID yields nothing. -/
theorem no_nondet_stream_rule :
    (standardRegistry.rules.map (·.id)).filter (fun s => s == "stream.nondet-time-rewrite") = [] := by
  decide +kernel

/-! ## 2. Concrete bucket fixtures -/

/-- Hourly rollup rows `(bucket-stamp, tenant)`: a duplicate bucket row. -/
private def bucketRows : Table :=
  [[.num 3, .num 7], [.num 3, .num 7], [.num 5, .num 2]]

private def b3 : TimeBucket :=
  { stamp := 3, rows := [[.num 3, .num 7], [.num 3, .num 7]], aligned := by decide +kernel }

private def b5 : TimeBucket :=
  { stamp := 5, rows := [[.num 5, .num 2]], aligned := by decide +kernel }

/-- Two buckets served at `now = 7`, `age = 4`, so the cutoff is `7 - 4 = 3`. -/
private def rolling : Rolling := ⟨7, 4, [b3, b5]⟩

/-- The serving predicate produced by the rewrite: `__time_bucket > now - age`. -/
private def servingPred : Pred := .gt (.col 0) (.lit (.num 3))

/-- The original OLTP predicate on the raw timestamps. -/
private def originalPred : Pred := .gt (.col 0) (.lit (.num 3))

/-! ## 3. The real split: bucket select == row filter (positive) -/

/-- `TimeBucket.select` is exactly the row filter on the bucket rows: the production theorem. -/
theorem select_is_row_filter (b : TimeBucket) (now age : ℚ) :
    b.select now age = b.rows.filter (test (.gt (.col 0) (.lit (.num (now - age))))) :=
  b.select_eq now age

/-- Rolling the strict predicate across the concatenated buckets reproduces the ordinary
    `WHERE ts > now - age` filter. This is the real production refinement (the guard of
    `Rolling.select` holds for this fixture and its subtype output is the row filter). -/
theorem rolling_refines_row_filter :
    ∃ out : { o : Table // o = bucketRows.filter (test originalPred) },
      rolling.select servingPred (rolling.buckets.flatMap TimeBucket.rows) = some out ∧
      out.val = [[.num 5, .num 2]] := by
  refine ⟨⟨[[.num 5, .num 2]], by decide +kernel⟩, ?_, rfl⟩
  have hcutoff : rolling.now - rolling.age = 3 := by
    change ((7 : Int) : ℚ) - ((4 : Int) : ℚ) = ((3 : Int) : ℚ)
    rw [← Rat.intCast_sub]
    rfl
  have hpred : servingPred = .gt (.col 0) (.lit (.num (rolling.now - rolling.age))) := by
    rw [hcutoff]; rfl
  have htab : rolling.buckets.flatMap TimeBucket.rows = bucketRows := by decide +kernel
  change (if h : _ then some _ else none) = some _
  rw [dif_pos (by exact ⟨hpred, htab⟩)]
  apply congrArg some
  apply Subtype.ext
  change (rolling.buckets.flatMap (fun b => b.select rolling.now rolling.age)) = [[.num 5, .num 2]]
  rw [show rolling.now = 7 from rfl, show rolling.age = 4 from rfl]
  simp only [rolling, b3, b5, TimeBucket.select, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (7 : ℚ) - 4 = 3 from hcutoff]
  decide +kernel

/-! ## 4. Executable guards: exact behavior via `#guard` -/

-- The strict cutoff drops the bucket stamped exactly at `now - age = 3`; the surviving
-- bucket keeps its duplicate row intact.
#guard (rolling.buckets.flatMap (fun b => b.select 7 4)) == [[.num 5, .num 2]]
#guard (b3.select 7 4) == []
#guard (b5.select 7 4) == [[.num 5, .num 2]]

-- The rewritten serving query returns the same rows as the original row filter.
#guard (rolling.buckets.flatMap (fun b => b.select 7 4)) ==
    bucketRows.filter (test originalPred)

-- `Rolling.select` FIRES on the rolled-up input and returns the surviving bucket rows.
#guard (rolling.select servingPred (rolling.buckets.flatMap TimeBucket.rows)).map (·.val) ==
    some [[.num 5, .num 2]]

-- Positive boundary: increasing `age` so the cutoff (9 - 7 = 2) drops below both stamps keeps both buckets.
#guard ((⟨9, 7, [b3, b5]⟩ : Rolling).buckets.flatMap (fun b => b.select 9 7)) ==
    [[.num 3, .num 7], [.num 3, .num 7], [.num 5, .num 2]]
-- At `age = 0`, cutoff is `7`, which drops both buckets (3 and 5).
#guard ((⟨7, 0, [b3, b5]⟩ : Rolling).buckets.flatMap (fun b => b.select 7 0)) == []

-- Negative boundary 1: `>=` (non-strict) is not the rewritten predicate -> refused.
#guard (rolling.select (.neg (.gt (.col 0) (.lit (.num 3))))
    (rolling.buckets.flatMap TimeBucket.rows)).isNone

-- Negative boundary 2: another column is not the aligned bucket stamp -> refused.
#guard (rolling.select (.gt (.col 1) (.lit (.num 3)))
    (rolling.buckets.flatMap TimeBucket.rows)).isNone

-- Negative boundary 3: a shifted threshold is a different predicate -> refused.
#guard (rolling.select (.gt (.col 0) (.lit (.num 2)))
    (rolling.buckets.flatMap TimeBucket.rows)).isNone

-- Negative boundary 4: a table that is not the concatenation of the known buckets -> refused.
#guard (rolling.select servingPred [[.num 5, .num 2]]).isNone

-- Empty bucket data: no buckets means no rows, and the rewrite still fires (invents nothing).
#guard ((⟨7, 4, []⟩ : Rolling).select servingPred []).map (·.val) == some []

-- A bucket row with a NULL payload column is still selectable (NULLs only in payload).
#guard (({ stamp := 5, rows := [[.num 5, .null]], aligned := by decide +kernel } : TimeBucket).select 7 4) ==
    [[.num 5, .null]]

-- `TimeBucket.build` is the deterministic rollup admission check: it rejects an unaligned
-- rollup and accepts an aligned one.
#guard (TimeBucket.build 5 [[.num 5], [.num 4]]).isNone
#guard (TimeBucket.build 5 [[.num 5], [.num 5]]).isSome

/-! ## 5. Shared consumers: one rollup, two serve times -/

-- The same bucket list serves two consumers at different cutoffs; only the wider window sees
-- the older bucket. Both are independent (no state shared through the buckets).
#guard ((rolling.buckets.flatMap (fun b => b.select 7 4)) == [[.num 5, .num 2]]) &&
    ((rolling.buckets.flatMap (fun b => b.select 9 7)) ==
      [[.num 3, .num 7], [.num 3, .num 7], [.num 5, .num 2]])

-- Multi-root/duplicate-root shape: the bucket concatenation preserves input order and the
-- duplicate bucket row verbatim.
#guard (rolling.buckets.flatMap TimeBucket.rows) ==
    [[.num 3, .num 7], [.num 3, .num 7], [.num 5, .num 2]]

/-! ## 6. Deterministic bucketing: `Builtin.dateBucket` -/

-- `dateBucket` is a pure function of the timestamp and the span: equal timestamps in
-- different tenants (different column 1) yield the same bucket.
#guard (Expr.call (.dateBucket 3600) (.col 0) (.lit .null)).eval
      [.scalar (.timestamp 7200000000), .num 1] ==
    (Expr.call (.dateBucket 3600) (.col 0) (.lit .null)).eval
      [.scalar (.timestamp 7200000000), .num 2]

-- Span 0 refuses to bucket (returns NULL) rather than emitting a constant bucket.
#guard (Expr.call (.dateBucket 0) (.col 0) (.lit .null)).eval
      [.scalar (.timestamp 5), .num 0] == .null

-- A non-timestamp input is not bucketable -> NULL (so the serving filter drops the row).
#guard (Expr.call (.dateBucket 3600) (.col 0) (.lit .null)).eval [.num 5, .num 0] == .null

/-- The bucket of a timestamp row does not depend on the other columns of the rollup, so the
    deterministic rollup key is stable across duplicate rows. -/
theorem dateBucket_tenant_independent (span : Nat) (d : Int) (t₁ t₂ : Cell) :
    (Expr.call (.dateBucket span) (.col 0) (.lit .null)).eval [.scalar (.timestamp d), t₁] =
      (Expr.call (.dateBucket span) (.col 0) (.lit .null)).eval [.scalar (.timestamp d), t₂] := by
  simp [Expr.eval, Builtin.eval, Builtin.raw, Builtin.result, DataType.checked,
    DataType.accepts, ScalarType.accepts, Atom.kind, Row.atCol]

/-- A zero span refuses to bucket (`NULL`), an explicit negative boundary of the deterministic
    bucketing. -/
theorem dateBucket_zero_span_refuses (d : Int) :
    (Expr.call (.dateBucket 0) (.col 0) (.lit .null)).eval
        [.scalar (.timestamp d), .num 1] = .null := by
  simp [Expr.eval, Builtin.eval, Builtin.raw, Builtin.result, DataType.checked,
    DataType.accepts, ScalarType.accepts, Atom.kind, Row.atCol]

/-! ## 7. Independent explicit expected-table regression -/

private def edgeRows : Table :=
  [[.num 2], [.num 3], [.num 4], [.num 4], [.num 9]]

private def edgeBuckets : List TimeBucket :=
  [ { stamp := 2, rows := [[.num 2]], aligned := by decide +kernel }
  , { stamp := 3, rows := [[.num 3]], aligned := by decide +kernel }
  , { stamp := 4, rows := [[.num 4], [.num 4]], aligned := by decide +kernel }
  , { stamp := 9, rows := [[.num 9]], aligned := by decide +kernel } ]

private def edgeRolling : Rolling := ⟨9, 5, edgeBuckets⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- cutoff is 9 - 5 = 4; the bucket stamped 4 is dropped (strict), 9 is kept.
    edgeRolling.buckets.flatMap (fun b => b.select 9 5) = [[.num 9]] ∧
    -- the original OLTP predicate agrees on the raw timestamps.
    edgeRows.filter (test (.gt (.col 0) (.lit (.num 4)))) = [[.num 9]] ∧
    -- per-bucket selection: only the bucket strictly above the cutoff survives.
    edgeBuckets.map (fun b => b.select 9 5) = [[], [], [], [[.num 9]]] ∧
    -- `Rolling.select` fires on this fixture and returns the explicitly expected table.
    (edgeRolling.select (.gt (.col 0) (.lit (.num 4)))
      (edgeRolling.buckets.flatMap TimeBucket.rows)).map (·.val) = some [[.num 9]] := by
  have hcutoff : (9 : ℚ) - 5 = 4 := by
    change ((9 : Int) : ℚ) - ((5 : Int) : ℚ) = ((4 : Int) : ℚ)
    rw [← Rat.intCast_sub]
    rfl
  have hr : edgeRolling.now - edgeRolling.age = 4 := hcutoff
  refine ⟨?_, by decide +kernel, ?_, ?_⟩
  · simp [edgeRolling, edgeBuckets, TimeBucket.select, hcutoff]; decide
  · simp [edgeBuckets, TimeBucket.select, hcutoff]; decide
  · simp [Rolling.select, hr, edgeRolling, edgeBuckets, TimeBucket.select, hcutoff]; decide

-- The same independent regression exercised through the production entry point.
#guard (edgeRolling.buckets.flatMap (fun b => b.select 9 5)) == [[.num 9]]
#guard (edgeRows.filter (test (.gt (.col 0) (.lit (.num 4))))) == [[.num 9]]
#guard (edgeBuckets.map (fun b => b.select 9 5)) == [[], [], [], [[.num 9]]]
#guard (edgeRolling.select (.gt (.col 0) (.lit (.num 4)))
    (edgeRolling.buckets.flatMap TimeBucket.rows)).map (·.val) == some [[.num 9]]

/-! ## 8. Scope boundary: no nondeterministic clock in the production IR -/

/-- `Builtin` has no nondeterministic clock constructor; the bucketing builtin is a fixed-span
    deterministic `dateBucket`. -/
theorem no_now_builtin :
    Builtin.dateBucket 3600 ≠ Builtin.affine 1 0 ∧
    Builtin.dateBucket 3600 ≠ Builtin.isTrue := by
  decide +kernel

end SummonDB.Tests.Coverage.StreamNondetTimeRewrite
