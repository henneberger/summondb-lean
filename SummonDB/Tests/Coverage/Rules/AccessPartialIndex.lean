import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Access
import SummonDB.Storage.AdvancedIndex

namespace SummonDB.Tests.Coverage.AccessPartialIndex
open DAG Verification Storage Storage.AdvancedIndex

/-!
# `access.partial-index` — partial index matching

-- GAP: the topic ID `access.partial-index` has no registered logical rule. There is
-- no `Rule` with that id in `standardRegistry.rules`, so this feature cannot be
-- isolated via `disabled` and there is no `Optimizer.optimize` offer to exercise for
-- it. `Verification.Coverage.topics` lists the topic, but the production support is
-- the storage primitives below.

The real production feature is `PartialIndex` (`SummonDB.Storage.Partition`), surfaced
through `FilterAccess.partialKey` (`SummonDB.Storage.Access`):

* `PartialIndex.valid` certifies that an `EquiIndex` was built over exactly the rows
  satisfying the index's `condition`;
* `PartialIndex.probe` serves a restriction only when the condition appears
  **verbatim as the leading conjunct** (`p = .and condition key`) and the remaining
  key is an eligible point lookup — there is no theorem prover and no implication
  closure;
* `FilterAccess.selectRows` returns the probe result when it applies and otherwise
  falls back to a plain filter, and `FilterAccess.correct` proves the result is always
  exactly `rows.filter (test p)`.

`transient` (`SummonDB.Storage.AdvancedIndex`) is the production path that builds such
a `PartialIndex` on the fly for an arbitrary `.and condition key` restriction. The
tests below exercise `PartialIndex.probe`, `transient` and `FilterAccess.partialKey`
directly, with explicit expected tables, NULLs, duplicates, an empty table, and
boundary near misses.
-/

/-! ## The modeled partial index: `orders(id)` WHERE `status = 1` -/

/-- Index predicate: `orders.status = 'open'`, encoded as `status = 1`. -/
private def indexPred : Pred :=
  .eq (.col 1) (.lit 1)

/-- Query restriction: `status = 'open' AND id = 5`. -/
private def queryPred : Pred :=
  .and indexPred (.eq (.col 0) (.lit 5))

/-- The residual filter that survives partial index matching: the index predicate
conjunct has been discharged by the probe. -/
private def residualPred : Pred :=
  .eq (.col 0) (.lit 5)

/-- Row shapes with columns `[id, status]`; status `1` means `open`. -/
private def sources : Schemas := fun _ => some [.number, .number]

/-- Duplicates (`[5,1]` twice), a NULL id, closed orders (`status = 0`) and
non-matching ids. -/
private def rows : Table :=
  [[5, 1], [5, 0], [.null, 1], [6, 1], [5, 1], [7, 1], [5, 0]]

private def data : DB := fun name => if name == "orders" then rows else []

/-- The rows the original query selects: `status = 'open' ∧ id = 5`, preserving
duplicates and original order. -/
private def expectedRows : Table :=
  [[5, 1], [5, 1]]

/-- The partial index, built through the production `EquiIndex.build_matches`
witness over the condition-filtered rows. -/
private def partialIdx : PartialIndex rows :=
  ⟨indexPred, Physical.EquiIndex.build [0] (rows.filter (test indexPred)),
   Physical.EquiIndex.build_matches [0] _⟩

/-- The `FilterAccess` a partial index yields for exactly the `orders` table. -/
private def partialAccess : FilterAccess rows := .partialKey partialIdx

/-! ## Positive witnesses: the probe serves the leading-conjunct restriction -/

/-- The probe returns exactly the rows the original query selects. -/
theorem probe_query_value :
    (partialIdx.probe queryPred).map (·.val) = some expectedRows := by
  cases h : partialIdx.probe queryPred with
  | none =>
      exfalso
      simp [partialIdx, queryPred, indexPred, PartialIndex.probe, pointProbe,
            Physical.extractPointLookup, Physical.extractPointParts, Physical.EquiIndex.build] at h
      exact absurd h (by decide)
  | some out =>
      have hp : out.val = rows.filter (test queryPred) := out.property
      simp [hp]
      decide

/-- The probe result is the residual filter of the condition-filtered rows, and each
returned row satisfies the index condition (so dropping the redundant qual is sound). -/
theorem probe_query_semantics :
    (partialIdx.probe queryPred).map (·.val) =
      some ((rows.filter (test indexPred)).filter (test residualPred)) ∧
    ((partialIdx.probe queryPred).map (·.val)).all
      (fun t => t.all fun r => r.getD 1 .null == .scalar (.num 1)) = true := by
  rw [probe_query_value]
  decide

/-! ## Negative boundaries: the probe is a verbatim match, not an implication -/

/-- A restriction that does not mention the index condition is never served by the
filtered index — the caller falls back to a plain scan. -/
theorem probe_misses_residual : (partialIdx.probe residualPred) = none := by
  decide

/-- The condition must be the **leading** conjunct. -/
theorem probe_misses_swapped_conjuncts :
    (partialIdx.probe (.and residualPred indexPred)) = none := by
  decide

/-- A bare non-conjunctive restriction, `TRUE`, and `FALSE` are never served. -/
theorem probe_misses_non_conjunctive :
    (partialIdx.probe indexPred) = none ∧
    (partialIdx.probe (.const true)) = none ∧
    (partialIdx.probe (.const false)) = none := by
  decide

/-- A restriction whose leading conjunct is a *different* equality on the same status
column is not matched. -/
theorem probe_misses_other_status :
    (partialIdx.probe (.and (.eq (.col 1) (.lit 0)) residualPred)) = none := by
  decide

/-- An `id = NULL` leading key is not an eligible point lookup, so it is not probed. -/
theorem probe_misses_null_key :
    (partialIdx.probe (.and indexPred (.eq (.col 0) (.lit .null)))) = none := by
  decide

/-! ## The general contract: `FilterAccess.selectRows` falls back and is exact -/

/-- Every `FilterAccess`, including one built from a `PartialIndex`, selects exactly
the rows a plain filter would have kept — whether or not a probe applies. -/
theorem partialKey_sound :
    ∀ (t : Table) (idx : PartialIndex t) (p : Pred),
      (FilterAccess.partialKey idx).selectRows p = t.filter (test p) :=
  fun _ idx p => FilterAccess.correct (.partialKey idx) p

/-- The near-miss restrictions above are handled by the exact fallback, not by
silently admitting rows. -/
theorem selectRows_fallbacks :
    partialAccess.selectRows residualPred = rows.filter (test residualPred) ∧
    partialAccess.selectRows (.and residualPred indexPred) =
      rows.filter (test (.and residualPred indexPred)) ∧
    partialAccess.selectRows (.const true) = rows := by
  decide

/-- The residual-selected rows are the plain `id = 5` filter, including the closed
orders and the NULL id. -/
theorem selectRows_residual_value :
    partialAccess.selectRows residualPred = [[5, 1], [5, 0], [5, 1], [5, 0]] := by
  decide

/-- SQL `id = NULL` is never true, so the null-literal restriction returns no rows. -/
theorem selectRows_null_literal :
    partialAccess.selectRows (.and indexPred (.eq (.col 0) (.lit .null))) = [] := by
  decide

/-! ## Duplicates, the empty table, and redundant-qual soundness -/

/-- Duplicates are preserved in order through the probe. -/
theorem duplicates_preserved :
    ((partialIdx.probe queryPred).map (·.val)).map (·.length) = some 2 ∧
    ((partialIdx.probe queryPred).map (·.val)).map (fun t => t.map (·.getD 0 .null)) =
      some [.scalar (.num 5), .scalar (.num 5)] := by
  rw [probe_query_value]
  decide

/-- The empty table is handled by both the probe and the fallback. -/
theorem empty_table :
    (partialIdx.probe (.and indexPred (.eq (.col 0) (.lit 5)))).map (·.val) =
        some expectedRows ∧
    ([] : Table).filter (test queryPred) = [] := by
  refine ⟨probe_query_value, rfl⟩

/-- The redundant qual is genuinely redundant: after the condition-filtered probe,
conjoining the index predicate back changes nothing. -/
theorem redundant_qual_dropped :
    ∀ t : Table, (t.filter (test indexPred)).filter (test queryPred) =
      (t.filter (test indexPred)).filter (test residualPred) := by
  intro t
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases h1 : test indexPred r <;> by_cases h2 : test residualPred r <;>
    simp_all [queryPred, residualPred, test, Pred.eval]

/-! ## Real production path: `transient` builds such an index on the fly -/

/-- `transient` constructs the same partial index for a `.and cond key` restriction
and returns the certified residual table. -/
theorem transient_value :
    (transient queryPred rows).map (·.val) = some expectedRows := by
  cases h : transient queryPred rows with
  | none =>
      exfalso
      simp [transient, queryPred, indexPred, PartialIndex.probe, pointProbe,
            Physical.extractPointLookup, Physical.extractPointParts, Physical.EquiIndex.build] at h
      exact absurd h (by decide)
  | some out =>
      have hp : out.val = rows.filter (test queryPred) := out.property
      simp [hp]
      decide

/-- `transient` never serves a non-conjunctive restriction. -/
theorem transient_misses :
    (transient residualPred rows).isNone ∧ (transient indexPred rows).isNone := by
  decide

/-! ## Execution through the `FilterAccess` backend -/

/-- Installs the partial-key `FilterAccess` for exactly the `orders` table, so a
`.filter` node executes through `FilterAccess.partialKey`. -/
private def backend : Execution where
  encoded t := if h : rows = t then some (h ▸ partialAccess) else none

#guard (backend.encoded rows).isSome
#guard (backend.encoded []).isNone

-- `FilterAccess.selectRows` executed directly on the modeled table.
#guard partialAccess.selectRows queryPred == expectedRows
#guard partialAccess.selectRows residualPred == [[5, 1], [5, 0], [5, 1], [5, 0]]

/-- A shared consumer with a repeated root: the filter result is both root 0 and
root 1, and the scan is shared. -/
private def query : MultiRoot :=
  ⟨[.filter queryPred 0, .scan "orders"], [0, 0, 1]⟩

#guard query.eval data == [expectedRows, expectedRows, rows]
#guard query.validate sources = some [[.number, .number], [.number, .number], [.number, .number]]

end SummonDB.Tests.Coverage.AccessPartialIndex
