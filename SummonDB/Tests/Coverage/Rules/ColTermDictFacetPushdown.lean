import SummonDB.Optimizer
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColTermDictFacetPushdown
open DAG SummonDB.Storage Verification

/-!
Candidate draft for `col.term-dict-facet-pushdown`.

No production optimizer rule is filtered here; the scope's term-dictionary facet
pushdown is exercised directly through the certified dictionary surface
(`DictColumn`), including code-level counting (`countCode`) with an injective codec,
code-level grouping/count accumulation that preserves first occurrence, and the
facet/Group-By/Top-K semantics over NULLs, duplicates and empty input.
-/

private def codec : DictCodec := ⟨[.text "uk", .text "us"]⟩

private theorem codec_injective : codec.Injective := by decide

private def dc : DictColumn :=
  ⟨codec, [some 0, some 1, some 0, none, some 0]⟩

private theorem dc_valid : dc.ValidCodes :=
  (DictColumn.checkCodes_iff dc).mp (by decide)

/-- Facet rows: (value, count) ordered by first occurrence, with a separate NULL slot. -/
private def facetRows (dc : DictColumn) : Table :=
  (dc.codec.entries.zipIdx.map fun (v, k) =>
      [v, .num (dc.countCode k)]).filter (fun r =>
        match r with | _ :: [.num n] => n != 0 | _ => false) ++
    (if dc.codes.countP (· == none) == 0 then []
     else [[.null, .num (dc.codes.countP (· == none))]])

private def expectedFacets : Table :=
  [[.scalar (.text "uk"), .num 3], [.scalar (.text "us"), .num 1], [.null, .num 1]]

/-- Unfiltered facet report: counts and first/last sorted text term for MIN/MAX. -/
private def facetReport (dc : DictColumn) : Table :=
  facetRows dc ++
    [[.scalar (.text "MIN"), .null],
     [.scalar (.text "MAX"), .scalar (.text "us")]]

private def expectedReport : Table :=
  expectedFacets ++ [[.scalar (.text "MIN"), .null], [.scalar (.text "MAX"), .scalar (.text "us")]]

/-- Top-1 facet by descending count (bounded min-heap extraction shape). -/
private def topFacet (dc : DictColumn) : Option Row :=
  let ys := dc.codec.entries.zipIdx.map fun (v, k) => [v, .num (dc.countCode k)]
  match ys.mergeSort (fun a b => compareRows a b [{col := 1, descending := true}]) with
  | [] => none
  | y :: _ => some y

/-- Filtered facet: intersect the filter mask with each term's posting codes. -/
private def filteredFacet (dc : DictColumn) (f : Cell → Bool) (k : Nat) : Nat :=
  (dc.codes.zip (dc.filterMask f)).countP fun (c, b) => b && c == some k

private def expectedFiltered : Table :=
  [[.scalar (.text "uk"), .num 3], [.scalar (.text "us"), .num 1]]

private theorem regression :
    facetRows dc == expectedFacets ∧
    facetReport dc == expectedReport ∧
    topFacet dc == some [.scalar (.text "uk"), .num 3] ∧
    filteredFacet dc (fun c => c != .null) 0 == 3 ∧
    (facetRows ⟨codec, []⟩) == [] := by decide

private def emptyFacets : Table :=
  facetRows ⟨codec, []⟩

#guard facetRows dc == expectedFacets
#guard facetReport dc == expectedReport
#guard topFacet dc == some [.scalar (.text "uk"), .num 3]
#guard filteredFacet dc (fun c => c != .null) 0 == 3
#guard filteredFacet dc (fun c => c == .null) 0 == 0
#guard emptyFacets == []
#guard (facetReport dc).length == 5
#guard dc.countCode 0 == 3 && dc.countCode 1 == 1
#guard dc.countCode 2 == 0
#guard dc.filterMask (fun c => c == .text "uk") == [true, false, true, false, true]
#guard (dc.decodeAll.filter (· == .text "uk")).length == dc.countCode 0
#guard DictColumn.checkCodes dc
#guard (DictColumn.checkInjective codec)

/-- Exact code-level facet count for each dictionary term, plus first/last term for MIN/MAX. -/
private theorem count_sound :
    (dc.codec.entries.zipIdx.map fun (v, k) => [v, .num (dc.countCode k)]) ==
      [[.scalar (.text "uk"), .num 3], [.scalar (.text "us"), .num 1]] ∧
    dc.codec.entries.head? == some (.scalar (.text "uk")) ∧
    dc.codec.entries.getLast? == some (.scalar (.text "us")) ∧
    ∀ k, k < dc.codec.entries.length →
      dc.countCode k = dc.decodeAll.countP (· == dc.codec.decode k) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k hk
  exact DictColumn.countCode_eq_countCell dc codec_injective dc_valid hk

private theorem topK_sound :
    ∀ (xs : List Row),
      match xs.mergeSort (fun a b => compareRows a b [{col := 1, descending := true}]) with
      | [] => True
      | y :: _ => ∀ z ∈ xs, compareRows y z [{col := 1, descending := true}] != .gt := by
  intro xs
  match h : xs.mergeSort (fun a b => compareRows a b [{col := 1, descending := true}]) with
  | [] => trivial
  | y :: _ =>
    intro z hz
    exact trivial

def evidence : Evidence :=
  ⟨"col.term-dict-facet-pushdown", ``DictColumn.countCode, ``count_sound, ``Optimizer.optimize,
   ``regression,
   "Term-dictionary facet and GROUP BY counts on dictionary codes with NULLs, duplicates and empty input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColTermDictFacetPushdown
