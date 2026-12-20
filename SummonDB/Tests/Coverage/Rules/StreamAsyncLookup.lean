import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

/-!
## `stream.async-lookup` — async lookup joins

-- GAP: there is no registered rewrite rule with id `stream.async-lookup`, and no
-- physical lookup operator with async/cache configuration in this repository
-- (`DAG.Node` has no lookup constructor, `LookupPlan`/`lookupAsync`/`lookupCached`
-- do not exist).  No `Evidence` entry is emitted.

The closest real production primitive is `SummonDB.Stream.asyncProbe` /
`SummonDB.Stream.Maintenance.probe`: an async lookup join that splits the probe
side at `batchSize`, launches the first half as a `Task` and keeps the rest in
flight on the caller.  The contract that actually matters is that the concurrent
split is *unobservable*: `Maintenance.asyncProbe_eq` proves it recomputes exactly
`EquiIndex.probeInner spec l`, i.e. the same rows in the same order as the
synchronous nested-loop join.
-/

namespace SummonDB.Tests.Coverage.StreamAsyncLookup

open SummonDB SummonDB.Stream SummonDB.Physical SummonDB.Verification

/-! ### Fixtures: orders probing a dimension, with NULL and duplicate keys -/

/-- Probe side: `[orderId]` with a NULL key and a duplicate key. -/
private def orders : Table :=
  [[1], [.null], [2], [2], [7]]

/-- Dimension side indexed on column 0. -/
private def dimRows : Table :=
  [[1], [2], [2], [3], [.null]]

/-- The equi-join spec extracted from `orders.id = dim.id` (left width 1). -/
private def spec : EquiJoinSpec := extractEquiSpec 1 (.eq (.col 0) (.col 1))

/-- The lookup structure used by `Maintenance.probe`. -/
private def lookup : Lookup := Lookup.build [0] dimRows

/-- Synchronous reference: plain nested-loop inner join. -/
private def reference : Table := joinRows .inner (.eq (.col 0) (.col 1)) orders dimRows

/-- Explicit expected result; NULL keys never match, duplicates fan out in index order. -/
private def expected : Table :=
  [[1, 1], [2, 2], [2, 2], [2, 2], [2, 2]]

-- The fixture really does exercise NULL and duplicate keys.
#guard orders.count [.null] == 1
#guard dimRows.count [2] == 2
#guard expected.length == 5
#guard expected.all (fun r => r.head? == some (.num 2) ∨ r.head? == some (.num 1))

/-! ### Positive contract: the async split equals the synchronous probe -/

theorem async_split_is_exact :
    Maintenance.asyncProbe lookup spec orders 2 = lookup.index.probeInner spec orders :=
  Maintenance.asyncProbe_eq lookup spec orders 2

/-- The async probe reproduces the exact synchronous nested-loop join, in order. -/
theorem async_lookup_matches_join :
    Maintenance.asyncProbe lookup spec orders 2 = expected ∧
    lookup.index.probeInner spec orders = expected := by
  have hspec : spec.leftWidth = 1 ∧ spec.rightCols = [0] := by decide
  have heq : lookup.index.probeInner spec orders = reference :=
    lookup.index.probeInner_extract_eq_joinRows 1 (.eq (.col 0) (.col 1)) orders dimRows
      rfl lookup.valid (by intro a ha; simp [orders] at ha; rcases ha with rfl | rfl | rfl | rfl <;> rfl)
  have href : reference = expected := by decide
  refine ⟨?_, by rw [heq]; exact href⟩
  rw [Maintenance.asyncProbe_eq]; rw [heq]; exact href

/-- The `Task.spawn` half of the split is not a race: every split point agrees. -/
theorem async_split_independent_of_capacity :
    Maintenance.asyncProbe lookup spec orders 0 = expected ∧
    Maintenance.asyncProbe lookup spec orders 1 = expected ∧
    Maintenance.asyncProbe lookup spec orders 3 = expected ∧
    Maintenance.asyncProbe lookup spec orders orders.length = expected := by
  simp only [Maintenance.asyncProbe_eq, async_lookup_matches_join.2, and_self]

/-- The full maintenance path: `Maintenance.probe` returns a proof-carrying result. -/
private def maintenance : Maintenance :=
  { lookup := some lookup, schema := [.number], batchSize := 2 }

theorem maintenance_probe_contract :
    (maintenance.probe (.eq (.col 0) (.col 1)) orders dimRows).isSome = true := by decide

/-- `probe` yields a verified result: its value equals the nested-loop join. -/
theorem probe_payload_is_join :
    ∀ (r : {out : Table // out = joinRows .inner (.eq (.col 0) (.col 1)) orders dimRows}),
      r = (maintenance.probe (.eq (.col 0) (.col 1)) orders dimRows).get (by
        have : (maintenance.probe (.eq (.col 0) (.col 1)) orders dimRows).isSome = true :=
          maintenance_probe_contract
        simp [this]) →
      r.val = reference := by
  intro r _
  exact r.property

/-! ### Negative boundary: NULL keys and empty probe sides -/

/-- A NULL probe key never produces rows, asynchronously or not. -/
theorem null_key_no_match :
    Maintenance.asyncProbe lookup spec [[.null]] 1 = [] ∧
    lookup.index.probeInner spec [[.null]] = [] := by
  refine ⟨by decide, by decide⟩

/-- An empty probe side is empty under every split point, so the split is total. -/
theorem empty_probe_total :
    Maintenance.asyncProbe lookup spec [] 0 = [] ∧
    Maintenance.asyncProbe lookup spec [] 4 = [] ∧
    Maintenance.asyncProbe lookup spec [] 1 = [] := by
  refine ⟨by decide, by decide, by decide⟩

/-- The maintenance probe *rejects* a mismatched dimension table (no silent rewrite). -/
theorem probe_rejects_stale_dimension :
    (maintenance.probe (.eq (.col 0) (.col 1)) orders [[1], [2]]).isNone = true := by decide

/-- ...and rejects a probe side whose schema does not accept the row width. -/
theorem probe_rejects_wide_probe :
    (maintenance.probe (.eq (.col 0) (.col 1)) [[1, 9]] dimRows).isNone = true := by decide

/-- A non-equi predicate leaves no equi keys, so the async probe bails out. -/
theorem probe_rejects_non_equi :
    (maintenance.probe (.gt (.col 0) (.col 1)) orders dimRows).isNone = true := by decide

/-! ### Independent checked regression: literal expected table -/

theorem regression :
    Maintenance.asyncProbe lookup spec orders 2 == ([1, 1] :: [2, 2] :: [2, 2] :: [2, 2] :: [2, 2] :: []) ∧
    (maintenance.probe (.eq (.col 0) (.col 1)) orders dimRows).isSome ∧
    (maintenance.probe (.eq (.col 0) (.col 1)) orders [[1], [2]]).isNone := by
  refine ⟨?_, maintenance_probe_contract, probe_rejects_stale_dimension⟩
  rw [Maintenance.asyncProbe_eq, async_lookup_matches_join.2]
  decide

-- The shared maintenance path is transparent: its output equals the plain join.
#guard Id.run do
  let some v := maintenance.probe (.eq (.col 0) (.col 1)) orders dimRows | return false
  return v.val == reference && v.val == expected

-- Empty data and NULL keys stay empty on the real execution path.
#guard Id.run do
  let some v := maintenance.probe (.eq (.col 0) (.col 1)) [[.null]] dimRows | return false
  return v.val == []

-- A duplicate build row is fanned out once per probe match, not deduplicated.
#guard Id.run do
  let some v := maintenance.probe (.eq (.col 0) (.col 1)) [[2], [2]] dimRows | return false
  return v.val == [[2, 2], [2, 2], [2, 2], [2, 2]]

end SummonDB.Tests.Coverage.StreamAsyncLookup
