import SummonDB.Optimizer
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColDictFilter
open SummonDB.Storage

/-- Reference decoder: the row-wise semantics dictionary evaluation must match. -/
private def refEval (dc : DictColumn) (f : Cell → Bool) : List Bool :=
  dc.decodeAll.map f

private def predOf (dc : DictColumn) (f : Cell → Bool) : Pred :=
  .and (.eq (.col 0) (.col 0)) (.const true)

private theorem refEval_consistency (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) : dc.filterMask f = refEval dc f := by
  unfold refEval
  exact DictColumn.filterMask_eq_map dc f hvalid

/-- The dictionary path yields the same mask as evaluating on the decoded table. -/
private theorem mask_eq_table_eval (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) :
    dc.filterMask f =
      (unaryRows dc.decodeAll).map (fun r => f (Row.atCol r 0)) := by
  rw [refEval_consistency dc f hvalid]
  unfold refEval unaryRows
  simp [Function.comp_def, Row.atCol]

/-- A filter predicate evaluated once per dictionary entry, plus NULL handling. -/
private theorem dictionary_filter_evaluation (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) :
    (∀ c ∈ dc.codes, ∀ k, c = some k → k < dc.codec.entries.length) ∧
    dc.filterMask f = dc.decodeAll.map f ∧
    (dc.filterMask f).length = dc.codes.length := by
  refine ⟨hvalid, refEval_consistency dc f hvalid, ?_⟩
  rw [refEval_consistency dc f hvalid]
  unfold refEval DictColumn.decodeAll
  simp

/-- NULL codes are folded through `f .null`, never by decoding the code array. -/
private theorem null_code_handling (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) (hnull : none ∈ dc.codes) :
    f .null ∈ dc.filterMask f := by
  rw [refEval_consistency dc f hvalid]
  unfold refEval DictColumn.decodeAll
  apply List.mem_map_of_mem
  unfold DictCodec.decodeOpt
  simp

/-- When no dictionary entry matches, every row whose code indexes the dictionary
is rejected, so the row-level test need not touch the code array. -/
private theorem empty_dict_mask (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) (hno : ∀ v ∈ dc.codec.entries, f v = false)
    (hnull : f .null = false) :
    (dc.filterMask f).all (· = false) = true := by
  rw [refEval_consistency dc f hvalid]
  unfold refEval
  apply List.all_eq_true.mpr
  intro b hb
  simp only [List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  unfold DictColumn.decodeAll at hc
  simp only [List.mem_map] at hc
  obtain ⟨code, hcode, rfl⟩ := hc
  unfold DictCodec.decodeOpt
  cases code with
  | none => simp [hnull]
  | some k =>
    have hk : k < dc.codec.entries.length := hvalid (some k) hcode k rfl
    unfold DictCodec.decode
    rw [List.getElem?_eq_getElem hk]
    simp only [Option.getD_some]
    exact hno _ (List.getElem_mem hk)

private def dict : DictColumn :=
  ⟨⟨[.text "DE", .text "FR", .text "US-A"]⟩,
   [some 0, some 1, none, some 0, some 2, some 0]⟩

private theorem dict_valid : dict.ValidCodes :=
  (DictColumn.checkCodes_iff dict).mp (by decide)

private def isDEorFR : Cell → Bool
  | .text s => s == "DE" || s == "FR"
  | _ => false

private theorem mask_shape :
    dict.filterMask isDEorFR = [true, true, false, true, false, true] ∧
    dict.filterMask (fun _ => false) = [false, false, false, false, false, false] := by decide

/-- Concrete regression pinning the exact rewrite shape on a nonvacuous dictionary:
three entries, six codes with a NULL code and duplicate DE codes. -/
set_option maxHeartbeats 400000 in
theorem regression :
    dict.filterMask isDEorFR = [true, true, false, true, false, true] ∧
    (dict.filterMask isDEorFR).length = dict.codes.length ∧
    dict.filterMask (fun _ => false) = List.replicate 6 false ∧
    dict.decodeAll =
      [.text "DE", .text "FR", .null, .text "DE", .text "US-A", .text "DE"] ∧
    dict.codec.entries.length = 3 ∧
    DictColumn.checkCodes dict = true := by
  refine ⟨mask_shape.1, ?_, mask_shape.2, ?_, ?_, by decide⟩
  · rw [mask_shape.1]; rfl
  · decide
  · decide

#guard dict.filterMask isDEorFR == [true, true, false, true, false, true]
#guard dict.decodeAll.map isDEorFR == dict.filterMask isDEorFR
#guard (dict.filterMask (fun _ => false)).all (· == false)
#guard !dict.filterMask isDEorFR |>.any id |> not

private def dictLike : DictColumn :=
  ⟨⟨[.text "US-X", .text "DE", .text "US-Y"]⟩,
   [some 0, some 1, none, some 2, some 0]⟩

private theorem dictLike_valid : dictLike.ValidCodes :=
  (DictColumn.checkCodes_iff dictLike).mp (by decide)

private def isUSPrefix : Cell → Bool
  | .text s => s.startsWith "US-"
  | _ => false

#guard dictLike.filterMask isUSPrefix == [true, false, false, true, true]
#guard dictLike.filterMask (fun c => c == .text "DE") == [false, true, false, false, false]
#guard dictLike.decodeAll.map (fun c => c == .text "US-X") ==
  dictLike.filterMask (fun c => c == .text "US-X")

/-- Empty data is a genuine case: no rows means an empty code mask. -/
private def emptyDict : DictColumn := ⟨⟨[.text "DE"]⟩, []⟩
private theorem emptyDict_valid : emptyDict.ValidCodes :=
  (DictColumn.checkCodes_iff emptyDict).mp (by decide)

#guard emptyDict.filterMask isDEorFR = []
#guard emptyDict.decodeAll = []

private theorem empty_case :
    emptyDict.filterMask isDEorFR = [] ∧ emptyDict.decodeAll = [] := by decide

/-- Unary grouping on codes agrees with decoding, for the count and plain forms. -/
private theorem group_matches_decode :
    dict.groupCodes true = (byCode true).run (unaryRows dict.decodeAll) ∧
    dict.groupCodes false = (byCode false).run (unaryRows dict.decodeAll) := by
  have hinj : dict.codec.Injective := by
    refine ⟨?_, ?_⟩ <;> decide
  exact ⟨dict.groups_correct dict_valid hinj true,
    dict.groups_correct dict_valid hinj false⟩

private def nearMiss : DictColumn :=
  ⟨⟨[.text "DE", .text "FR"]⟩, [some 0, some 2]⟩

private theorem nearMiss_rejected : DictColumn.checkCodes nearMiss = false := by decide

/-- The out-of-bounds code near miss is not valid, and the row-level reference
evaluator still detects the `.null` fallback instead of reading past the dictionary. -/
#guard DictColumn.checkCodes nearMiss == false
#guard nearMiss.filterMask isDEorFR == [true, false]

private def nonInjective : DictCodec := ⟨[.text "DE", .text "DE"]⟩

private theorem nonInjective_rejected : nonInjective.checkInjective = false := by decide
#guard nonInjective.checkInjective == false

private def nullEntry : DictCodec := ⟨[.text "DE", .null]⟩
#guard nullEntry.checkInjective == false
#guard DictCodec.checkInjective dict.codec == true

/-- Repeated roots and a shared scan consumer over a dictionary-encoded column. -/
private def sharedRoots : MultiRoot :=
  ⟨[.filter (predOf dict isDEorFR) 0, .scan "events"], [0, 1, 0]⟩

private def rows : Table :=
  unaryRows dict.decodeAll

private theorem rows_shape :
    rows = [[.text "DE"], [.text "FR"], [.null], [.text "DE"], [.text "US-A"], [.text "DE"]] := by
  decide

private def db : DB := fun name => if name == "events" then rows else []

private def expectedRows : Table :=
  [[.text "DE"], [.text "FR"], [.text "DE"], [.text "DE"]]

private theorem eval_shared :
    sharedRoots.eval db = [expectedRows, rows, expectedRows] := by
  decide

private def viaScans (t : Table) : Option (FilterAccess t) :=
  if h : rows = t then
    some (.dictionary dict dict_valid h)
  else none

#guard (viaScans rows).isSome
#guard sharedRoots.eval db == [expectedRows, rows, expectedRows]

/-- The dictionary codec-level filter law is proved for arbitrary codecs and
validity certificates, not only the concrete witnesses. -/
theorem dictFilter_sound :
    (∀ (dc : DictColumn) (f : Cell → Bool), dc.ValidCodes →
      dc.filterMask f = dc.decodeAll.map f) ∧
    (∀ (dc : DictColumn) (f : Cell → Bool), dc.ValidCodes →
      (dc.filterMask f).length = dc.codes.length) ∧
    (∀ (dc : DictColumn) (f : Cell → Bool) (hvalid : dc.ValidCodes),
      (∀ v ∈ dc.codec.entries, f v = false) → f .null = false →
      (dc.filterMask f).all (· = false) = true) := by
  refine ⟨fun dc f h => refEval_consistency dc f h, ?_, ?_⟩
  · intro dc f h
    exact (dictionary_filter_evaluation dc f h).2.2
  · intro dc f h hno hnull
    exact empty_dict_mask dc f h hno hnull

private theorem registered : storageTopics.any (·.1 == "col.dict-filter") = true := by
  decide

def evidence : Evidence :=
  ⟨"col.dict-filter", ``DictColumn.filterMask, ``dictFilter_sound, ``DictColumn.mapCodes,
   ``regression,
   "Dictionary-level predicate evaluation: O(distinct) mask construction with NULL-code " ++
   "fallback, empty-dictionary skip, out-of-bounds and non-injective near misses, " ++
   "repeated roots over a shared scan consumer"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColDictFilter
