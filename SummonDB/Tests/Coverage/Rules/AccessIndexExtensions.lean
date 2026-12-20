import SummonDB.Storage.AdvancedIndex
import SummonDB.Storage.Advanced

-- GAP: the topic id `access.index-extensions` is not a production rule id. The access
-- family is `SummonDB.DAG.accessRules ++ [interleavedRule, ExclusionTopicRule,
-- TopFetchTopicRule]`, where `accessRules` registers only `access.values-filter` and
-- `access.prewhere-split`; no such rule exists in `standardRegistry.rules`, so there is
-- no optimizer-visible logical rewrite and no audited `Evidence` is emitted here.
-- What does exist is the storage primitive that implements the topic:
-- `Storage.AdvancedIndex.Extension`, which materializes a secondary index's implicit
-- primary-key suffix as usable key parts -- exactly the `ref on k_d using (d, i1)`
-- reach of the topic example. It is exercised directly and through the real production
-- access dispatcher `Storage.Advanced.Advanced.offer`.

/-!
## `access.index-extensions` — index extensions

A secondary index implicitly carries the primary key as a suffix, so the secondary key
`d` of `KEY k_d(d)` over `PK(i1,i2)` is usable as the key prefix `(d, i1, i2)`.
`Storage.AdvancedIndex.Extension.build` materializes that extension index, and
`Extension.probe` answers exactly `rows.filter (test p)` for its own source table.
-/
namespace SummonDB.Tests.Coverage.Rules.AccessIndexExtensions

open SummonDB
open SummonDB.DAG
open SummonDB.Physical
open SummonDB.Storage
open SummonDB.Storage.AdvancedIndex
open SummonDB.Storage.Advanced

/-! ### Fixture table: `t(i1, i2, d)` with PK(i1,i2) and secondary key k_d(d) -/

/-- Repeated rows and NULL keys are kept: the PK suffix must stay usable on both sides. -/
private def t : Table :=
  [[3, 1, 0], [3, 1, 0], [3, 2, 1], [4, 1, 0], [3, 1, .scalar .null], [.scalar .null, 1, 0]]

/-- `WHERE i1=3 AND d='2000-01-01'`: secondary part `d`, then the PK suffix part `i1`. -/
private def pBoth : Pred := .and (.eq (.col 0) (.lit 3)) (.eq (.col 2) (.lit 0))

/-- `WHERE i1=3 AND i2=1` — both key parts come from the PK suffix. -/
private def pSuffix : Pred := .and (.eq (.col 0) (.lit 3)) (.eq (.col 1) (.lit 1))

/-- `WHERE i1=2` — a legal probe whose extension key is empty. -/
private def pMiss : Pred := .eq (.col 0) (.lit 2)

/-- `WHERE d=NULL` — a NULL literal is not an eligible key part. -/
private def pNullKey : Pred := .and (.eq (.col 0) (.lit 3)) (.eq (.col 2) (.lit .null))

/-- Conjunct order swapped: key extraction must not depend on it. -/
private def pBothSwap : Pred := .and (.eq (.col 2) (.lit 0)) (.eq (.col 0) (.lit 3))

/-- Independent expected outcomes, derived by hand from `t`. -/
private def expectedBoth : Table := [[3, 1, 0], [3, 1, 0], [3, 2, 1], [4, 1, 0]]
private def expectedSuffix : Table := [[3, 1, 0], [3, 1, 0], [3, 1, .scalar .null]]
private def expectedMiss : Table := []

/-! ### The extension: secondary column 2 with implicit PK suffix columns [0,1] -/

private def ext : Extension := Extension.build t [2] [0, 1]

/-- The extension index carries the secondary column prepended to the *whole* primary
    key, deduplicated: `(d, i1, i2)`. -/
theorem extension_cols : ext.indexed.cols = [2, 0, 1] := by decide

/-- Its backing index is certified against `t`. -/
theorem extension_valid : ext.indexed.Matches t := by decide

/-- Negative boundary: an extension is only offered for its own exact source table. -/
theorem probe_rejects_other_rows :
    (ext.probe [[3, 1, 0]] pBoth).isNone = true := by decide

/-- Positive boundary: the extended `(d, i1)` key resolves both key parts at once and
    returns the matching rows in base-table order. -/
theorem probe_uses_extension_key :
    (ext.probe t pBoth).map (·.val) = some expectedBoth := by
  simp [ext, Extension.probe, Extension.build, Extension.valid, t, pBoth, expectedBoth,
    pointProbe, extractPointLookup, extractPointLookup_nonNull, EquiIndex.pointScan,
    EquiIndex.pointScan_extract_eq_filter]

/-- The extension is exact on every probe shape: secondary-plus-suffix, suffix-only,
    an empty extension key, and a swapped conjunct order. -/
theorem extension_matches_filter :
    (ext.probe t pBoth).map (·.val) = some expectedBoth ∧
    (ext.probe t pSuffix).map (·.val) = some expectedSuffix ∧
    (ext.probe t pMiss).map (·.val) = some expectedMiss ∧
    (ext.probe t pBothSwap).map (·.val) = some expectedBoth := by
  refine ⟨probe_uses_extension_key, ?_, ?_, ?_⟩
  · simp [ext, Extension.probe, Extension.build, Extension.valid, t, pSuffix, expectedSuffix,
      pointProbe, extractPointLookup, extractPointLookup_nonNull, EquiIndex.pointScan,
      EquiIndex.pointScan_extract_eq_filter]
  · simp [ext, Extension.probe, Extension.build, Extension.valid, t, pMiss, expectedMiss,
      pointProbe, extractPointLookup, extractPointLookup_nonNull, EquiIndex.pointScan,
      EquiIndex.pointScan_extract_eq_filter]
  · simp [ext, Extension.probe, Extension.build, Extension.valid, t, pBothSwap, expectedBoth,
      pointProbe, extractPointLookup, extractPointLookup_nonNull, EquiIndex.pointScan,
      EquiIndex.pointScan_extract_eq_filter]

/-- Negative: a NULL literal key is ineligible, so the extension declines the probe and
    the caller falls back to plain scanning. -/
theorem probe_declines_null_key :
    (ext.probe t pNullKey).isNone = true := by decide

/-- Negative: the extension never substitutes rows into a table it was not built for,
    nor into a duplicated table. -/
theorem probe_absent :
    (Extension.build t [2] [0, 1]).probe [[1, 1, 1]] pBoth = none ∧
    (Extension.build t [2] [0, 1]).probe (t ++ t) pBoth = none := by
  decide

/-- Order and multiplicity are preserved: every answer is the base table filtered, so
    duplicates survive and an empty match is still a successful (`.some []`) probe. -/
theorem extension_preserves_order_and_multiplicity :
    (ext.probe t pBoth).map (·.val) = some expectedBoth ∧
    expectedBoth.filter (test pBoth) = expectedBoth ∧
    (ext.probe t pMiss).map (·.val) = some [] := by
  refine ⟨probe_uses_extension_key, by decide, ?_⟩
  have h := extension_matches_filter.2.2.1
  rw [expectedMiss] at h
  exact h

/-! ### Type-level contract of the production `Extension.probe` -/

/-- Whatever the source table is, `Extension.probe` only answers its own table and its
    answer is the plain filtered table: the extension is a sound access path. -/
theorem probe_exact {rows : Table} (p : Pred) (x : Extension) (h : x.rows = rows) :
    (x.probe rows p).map (·.val) = some (rows.filter (test p)) := by
  unfold Extension.probe
  simp only [h, dite_true]
  split
  · rename_i hit
    exact congrArg some hit.property
  · rfl

/-- The certified `FilterAccess` layer the dispatcher falls back to is exact for every
    predicate and every certified access shape. -/
theorem filter_access_exact (p : Pred) (a : FilterAccess t) :
    a.selectRows p = t.filter (test p) :=
  a.correct p

/-! ### The real production access dispatcher -/

private def dbe : DB := fun _ => t

/-- The dispatcher takes the extension branch for a `.filter` node: it returns exactly
    the filtered base table, in order, inside the certified `FilterAccess` layer. -/
theorem advanced_offer_extension :
    (Advanced.offer { (default : Advanced) with extension := some ext } dbe (fun _ => t)
        (.filter pBoth 0)).map (·.val) = some expectedBoth := by
  simp [Advanced.offer, ext, Extension.probe, Extension.build, Extension.valid,
    t, pBoth, expectedBoth, pointProbe, extractPointLookup, extractPointLookup_nonNull,
    EquiIndex.pointScan, EquiIndex.pointScan_extract_eq_filter]

/-- The dispatcher's extension answer coincides with the certified access-path answer
    for the same node, for *any* access shape the node is given. -/
theorem advanced_offer_extension_agrees {rows : Table} (p : Pred) (x : Extension)
    (hrows : x.rows = rows) (hsrc : rows = t)
    (a : FilterAccess rows) (hp : p = pBoth) :
    (Advanced.offer { (default : Advanced) with extension := some x } dbe (fun _ => rows)
        (.filter p 0)).map (·.val) = some (a.selectRows p) := by
  subst hsrc
  subst hp
  rw [filter_access_exact pBoth a]
  simpa using probe_exact pBoth x hrows

/-- Negative: with no extension configured the dispatcher declines the node entirely, so
    the fallback (batch) execution owns it and the rows are unchanged. -/
theorem advanced_offer_without_extension :
    (Advanced.offer (default : Advanced) dbe (fun _ => t) (.filter pBoth 0)).isNone = true := by
  decide

/-! ### Bounded regression over the extension's key-part reach -/

/-- Secondary column `d` with different primary-key suffix widths. -/
private def suffixReach : List (List Nat × List Nat) :=
  [([0], [2, 0]), ([0, 1], [2, 0, 1]), ([1, 0], [2, 1, 0]), ([], [2])]

/-- The extension index columns are exactly the secondary column prepended to the
    requested PK suffix, deduplicated: the secondary column is never dropped and no key
    part is duplicated, whatever the PK width or order. -/
theorem suffix_reach :
    suffixReach.all (fun (pk, _) =>
      (Extension.build t [2] pk).indexed.cols == (([2] ++ pk).eraseDups)) = true ∧
    suffixReach.all (fun (pk, cols) =>
      (Extension.build t [2] pk).indexed.cols == cols) = true := by
  decide

/-- Every reachable configuration still probes its own source table with the extended
    key and reproduces the exact expected rows. -/
theorem suffix_reach_probe :
    suffixReach.all (fun (pk, _) =>
      ((Extension.build t [2] pk).probe t pBoth).map (·.val) == some expectedBoth) = true := by
  decide

#guard (ext.probe t pBoth).map (·.val) == some expectedBoth
#guard (ext.probe t pSuffix).map (·.val) == some expectedSuffix
#guard (ext.probe t pMiss).map (·.val) == some expectedMiss
#guard (ext.probe t pBothSwap).map (·.val) == some expectedBoth
#guard (ext.probe t pNullKey).isNone
#guard (ext.probe [[3, 1, 0]] pBoth).isNone
#guard (ext.probe (t ++ t) pBoth).isNone
#guard ext.indexed.cols == [2, 0, 1]
#guard (Advanced.offer { (default : Advanced) with extension := some ext } dbe
          (fun _ => t) (.filter pBoth 0)).map (·.val) == some expectedBoth
#guard (Advanced.offer (default : Advanced) dbe (fun _ => t) (.filter pBoth 0)).isNone

end SummonDB.Tests.Coverage.Rules.AccessIndexExtensions
