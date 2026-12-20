import SummonDB.Physical.Join.Kinds
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysRuntimeFilter
open SummonDB.Physical Verification

/-!
# `phys.runtime-filter` — runtime join filters (sideways information passing)

-- GAP: `phys.runtime-filter` is a *physical* property, not a registered rewrite rule. There is
-- no `Rule` with id `"phys.runtime-filter"` in `standardRegistry` (it is documented in the
-- comment at `SummonDB/Physical/Join/Kinds.lean:308` and exercised only by
-- `SummonDB.Tests.Integration.joinExecutionTopics`). The closest real production primitive is
-- `EquiIndex.domainFilter` plus the memoised/runtime probes that consume a build-side index, so
-- this file tests that primitive directly: no fake optimizer wrapper and no invented rule ID.

-- GAP: the production model summarises the consumed build side as an *exact* key domain
-- (`EquiIndex.containsKey`), i.e. the "small IN-list" variant of a runtime filter. Bloom bit
-- summaries exist separately (`SummonDB.Storage.BloomFilter`), and the distribution of a
-- summarised domain across exchanges / dynamic partition pruning is not modelled at all.
-/

private def key : Pred := .eq (.col 0) (.col 1)
private def spec : EquiJoinSpec := extractEquiSpec 1 key

/-- Build side: qualifying keys with a NULL and a duplicate. -/
private def buildRows : Table := [[1], [.null], [4], [4]]
/-- Probe side: hits, misses (9), NULLs and a duplicate (4). -/
private def probeRows : Table := [[4], [.null], [9], [4], [1], [.null]]

private def data : DB := fun name =>
  match name with
  | "build" => buildRows
  | "probe" => probeRows
  | _ => []

private def idx : EquiIndex := EquiIndex.build [0] buildRows

private theorem probeRows_width : ∀ a ∈ probeRows, a.length = 1 := by
  intro a ha
  simp [probeRows] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## The primitive itself: key summarisation and probe pre-filtering -/

/-- The summarised key domain: only non-NULL keys, `none` for a NULL key row. -/
theorem domainFilter_exact :
    idx.domainFilter [0] probeRows = [[4], [4], [1]] ∧
    idx.containsKey [4] = true ∧ idx.containsKey [9] = false ∧
    idx.containsKey [.null] = false := by
  native_decide

/-- `containsKey` is exactly non-empty bucket membership. -/
theorem containsKey_iff (k : List Cell) :
    idx.containsKey k = true ↔ k ∈ (buildRows.filterMap (extractKey? [0])) := by
  have hm := EquiIndex.build_matches [0] buildRows k
  unfold EquiIndex.containsKey EquiIndex.lookup
  rw [show idx.index.lookup k = buildRows.filter (fun b => extractKey? [0] b == some k) from hm]
  simp [List.isEmpty_eq_true, List.filter_eq_nil_iff, List.mem_filterMap, beq_iff_eq]

/-- Every probe row the filter rejects is provably not a match for any build row. -/
theorem domainFilter_reject {a : Row} (ha : a ∈ probeRows)
    (h : a ∉ idx.domainFilter [0] probeRows) :
    ∀ b ∈ buildRows, test key (a ++ b) = false := by
  intro b hb
  have hfilt : idx.domainFilter [0] probeRows = [[4], [4], [1]] := domainFilter_exact.1
  rw [hfilt] at h
  simp [probeRows] at ha
  simp [buildRows] at hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    decide

/-! ## Soundness on the two join kinds where pruning is legal -/

/-- The runtime filter is sound for `.inner` and `.semi` (it may discard rows) and is NOT
legal for `.anti` / `.left`, which must keep unmatched probe rows. -/
theorem sound :
    joinRows .inner key (idx.domainFilter spec.leftCols probeRows) buildRows =
      joinRows .inner key probeRows buildRows ∧
    joinRows .semi key (idx.domainFilter spec.leftCols probeRows) buildRows =
      joinRows .semi key probeRows buildRows ∧
    joinRows .anti key (idx.domainFilter spec.leftCols probeRows) buildRows ≠
      joinRows .anti key probeRows buildRows := by
  refine ⟨?_, ?_, ?_⟩
  · exact idx.domainFilter_inner_eq 1 key probeRows buildRows rfl
      (EquiIndex.build_matches _ _) probeRows_width
  · exact idx.domainFilter_semi_eq 1 key probeRows buildRows rfl
      (EquiIndex.build_matches _ _) probeRows_width
  · native_decide

/-! ## Independent explicit expectations -/

private def innerRows : Table :=
  [[4, 4], [4, 4], [4, 4], [4, 4], [1, 1]]

private def semiRows : Table := [[4], [4], [1]]

private def antiRows : Table := [[.null], [9], [.null]]

/-- The filter itself, the join results over build and probe, and both independent tables. -/
theorem filtered : idx.domainFilter spec.leftCols probeRows = [[4], [4], [1]] := by native_decide

theorem joinResults :
    joinRows .inner key probeRows buildRows = innerRows ∧
    joinRows .semi key probeRows buildRows = semiRows ∧
    joinRows .anti key probeRows buildRows = antiRows := by
  decide

/-- Pruning the probe side changes nothing for inner/semi and does change the (unsound) anti
case, where the filter would wrongly drop NULL and absent-key probe rows. -/
theorem pruning_effect :
    joinRows .inner key (idx.domainFilter spec.leftCols probeRows) buildRows = innerRows ∧
    joinRows .semi key (idx.domainFilter spec.leftCols probeRows) buildRows = semiRows ∧
    joinRows .anti key (idx.domainFilter spec.leftCols probeRows) buildRows = [] := by
  native_decide

/-- The index lookup path really consumes the filter: for a matching prebuilt index the
`.indexLookup` semi join returns the same rows with and without the filter applied. -/
theorem indexLookup_uses_filter :
    execEquiJoin .semi (.indexLookup spec) (some idx) key probeRows buildRows = semiRows ∧
    execEquiJoin .semi (.indexLookup spec) none key probeRows buildRows = semiRows ∧
    execEquiJoin .inner (.indexLookup spec) (some idx) key probeRows buildRows = innerRows := by
  native_decide

/-! ## Boundary behaviour: empty build, all NULL build, empty probe -/

private def emptyData : DB := fun _ => []

theorem empty_build :
    (EquiIndex.build [0] ([] : Table)).domainFilter [0] probeRows = [] ∧
    (EquiIndex.build [0] [[.null], [.null]]).domainFilter [0] probeRows = [] := by
  native_decide

theorem empty_probe :
    idx.domainFilter [0] ([] : Table) = [] ∧
    joinRows .semi key ([] : Table) buildRows = [] := by
  decide

/-! ## Compiled regression table over the production primitive -/

#guard idx.domainFilter spec.leftCols probeRows == [[4], [4], [1]]
#guard idx.containsKey [4] && !idx.containsKey [9] && !idx.containsKey [.null]
#guard joinRows .inner key (idx.domainFilter spec.leftCols probeRows) buildRows == innerRows
#guard joinRows .semi key (idx.domainFilter spec.leftCols probeRows) buildRows == semiRows
#guard joinRows .anti key (idx.domainFilter spec.leftCols probeRows) buildRows != antiRows
#guard execEquiJoin .semi (.indexLookup spec) (some idx) key probeRows buildRows == semiRows
#guard execEquiJoin .semi (.indexLookup spec) none key probeRows buildRows == semiRows
#guard ((EquiIndex.build [0] ([] : Table)).domainFilter [0] probeRows) == []

theorem regression :
    idx.domainFilter spec.leftCols probeRows = [[4], [4], [1]] := by
  native_decide

end SummonDB.Tests.Coverage.PhysRuntimeFilter
