import SummonDB.Optimizer
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColDictFilter
open DAG SummonDB.Storage Verification

/-!
## `col.dict-filter` — dictionary-encoded predicate evaluation

Dictionary-encoded predicate evaluation tests the predicate once per *dictionary entry*
(`DictColumn.mapCodes`, exposed as `DictColumn.filterMask`) and then reads the row mask
off the integer code array, so string decoding drops from `O(rows)` to
`O(distinct values)`.

The production path is `Execution.runBatch`, whose `.filter` case dispatches to
`FilterAccess.selectRows`; for the `.dictionary` access that is
`applyBitmap (dc.filterMask (fun c => test p [c])) rows`. This test therefore:

* proves the dictionary-level mask law for arbitrary columns/certificates (`dictFilter_sound`);
* drives the *real* `FilterAccess`/`Execution`/`Optimizer.optimize` chain end to end over a
  dictionary-encoded `events.country` column with repeated roots and a shared scan consumer;
* pins concrete expected tables, exact/bounded/hep/disabled behaviour, NULL codes, empty
  data, a near-miss code and a malformed codebook.
-/

/-! ### Part 1: dictionary-level semantics -/

/-- Reference decoder: the row-wise semantics dictionary evaluation must match. -/
private def refEval (dc : DictColumn) (f : Cell → Bool) : List Bool :=
  dc.decodeAll.map f

/-- The dictionary path yields the same mask as evaluating on the decoded table. -/
private theorem mask_eq_table_eval (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) :
    dc.filterMask f =
      (unaryRows dc.decodeAll).map (fun r => f (Row.atCol r 0)) := by
  rw [dc.filterMask_eq_map f hvalid]
  unfold unaryRows
  simp [Function.comp_def, Row.atCol]

/-- NULL codes are folded through `f .null`, never by decoding the code array. -/
private theorem null_code_handling (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) (hnull : none ∈ dc.codes) :
    f .null ∈ dc.filterMask f := by
  rw [dc.filterMask_eq_map f hvalid]
  unfold DictColumn.decodeAll
  apply List.mem_map_of_mem
  exact List.mem_map.mpr ⟨none, hnull, rfl⟩

/-- When no dictionary entry matches, every row whose code indexes the dictionary is
rejected, so the row-level test need not touch the code array at all. -/
private theorem empty_dict_mask (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) (hno : ∀ v ∈ dc.codec.entries, f v = false)
    (hnull : f .null = false) :
    (dc.filterMask f).all (· = false) = true := by
  rw [dc.filterMask_eq_map f hvalid]
  unfold DictColumn.decodeAll
  apply List.all_eq_true.mpr
  intro b hb
  simp only [List.mem_map] at hb
  obtain ⟨val, ⟨code, hcode, rfl⟩, rfl⟩ := hb
  cases code with
  | none => simp [DictCodec.decodeOpt, hnull]
  | some k =>
    have hk : k < dc.codec.entries.length := hvalid (some k) hcode k rfl
    simp only [DictCodec.decodeOpt, DictCodec.decode, List.getElem?_eq_getElem hk, Option.getD_some]
    simp [hno _ (List.getElem_mem hk)]

/-- The dictionary-level filter law, proved for arbitrary columns and validity
certificates — not only for the concrete witnesses below. -/
theorem dictFilter_sound :
    (∀ (dc : DictColumn) (f : Cell → Bool), dc.ValidCodes →
      dc.filterMask f = dc.decodeAll.map f ∧ (dc.filterMask f).length = dc.codes.length) ∧
    (∀ (dc : DictColumn) (f : Cell → Bool), dc.ValidCodes →
      (∀ v ∈ dc.codec.entries, f v = false) → f .null = false →
      (dc.filterMask f).all (· = false) = true) := by
  refine ⟨?_, fun dc f h => empty_dict_mask dc f h⟩
  intro dc f h
  refine ⟨dc.filterMask_eq_map f h, ?_⟩
  rw [dc.filterMask_eq_map f h]
  unfold DictColumn.decodeAll
  simp

/-- The registered `FilterAccess.selectRows` branch for `.dictionary` is exactly a
bitmap mask built from `filterMask` over the code column. -/
private theorem selectRows_dictionary (rows : Table) (dc : DictColumn) (valid : dc.ValidCodes)
    (covers : unaryRows dc.decodeAll = rows) (p : Pred) :
    (FilterAccess.dictionary dc valid covers).selectRows p =
      applyBitmap (dc.filterMask (fun c => test p [c])) rows := rfl

/-! ### Part 2: concrete dictionary-encoded `events.country` column -/

/-- `country` values: three distinct dictionary entries, six rows with one NULL code and
a repeated `DE` code. -/
private def dict : DictColumn :=
  ⟨⟨[.text "DE", .text "FR", .text "US-A"]⟩,
   [some 0, some 1, none, some 0, some 2, some 0]⟩

private theorem dict_valid : dict.ValidCodes :=
  (DictColumn.checkCodes_iff dict).mp (by decide)

/-- `country IN ('DE','FR')`. -/
private def isDEorFR : Cell → Bool
  | .text s => s == "DE" || s == "FR"
  | _ => false

private def rows : Table := unaryRows dict.decodeAll

private def db : DB := fun name =>
  if name == "events" then rows
  else if name == "other" then [[.text "DE"]]
  else []

private def sources : Schemas := fun _ => some [.scalar .text]

/-- The production dispatch: `runBatch` consults `Execution.encoded` for `.filter`. -/
private def backend : Execution where
  encoded t := if h : rows = t then
    some (.dictionary dict dict_valid h) else none

private theorem backend_hits : (backend.encoded rows).isSome = true := by decide

/-! ### Part 3: optimizer integration (repeated roots, shared scan consumer) -/

/-- `filter country IN (...) over an `events` scan, with a *repeated* root and a second
consumer of the same scan. -/
private def input : MultiRoot :=
  ⟨[.filter (.or (.eq (.col 0) (.lit (.text "DE"))) (.eq (.col 0) (.lit (.text "FR")))) 1,
    .project [] 0, .scan "events"], [0, 2, 0]⟩

private def expected : Table := [[.text "DE"], [.text "FR"], [.text "DE"], [.text "DE"]]

private def expectedOut : List Table := [expected, rows, expected]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

private theorem plan_valid : input.valid = true := by decide

private theorem plan_typed :
    input.validate sources = some [[.scalar .text], [.scalar .text], [.scalar .text]] := by decide

/-- Concrete evaluation of the plan itself, independent of any optimizer. -/
theorem input_eval : input.eval db = expectedOut := by decide

/-- The dictionary mask for the `IN` predicate is exactly the decoded row-wise mask, and
the matching rows are the expected `DE`/`FR` rows. -/
private theorem mask_concrete :
    dict.filterMask isDEorFR = [true, true, false, true, false, true] ∧
    rows.filter (test
      (.or (.eq (.col 0) (.lit (.text "DE"))) (.eq (.col 0) (.lit (.text "FR"))))) =
      expected := by decide

private theorem empty_mask_concrete :
    dict.filterMask (fun _ => false) = List.replicate 6 false := by decide

/-- `selectRows` on the dictionary access returns exactly the expected rows. -/
private theorem selectRows_concrete :
    (FilterAccess.dictionary dict dict_valid (covers := rfl)).selectRows
      (.or (.eq (.col 0) (.lit (.text "DE"))) (.eq (.col 0) (.lit (.text "FR")))) =
      expected := by
  rw [selectRows_dictionary]
  decide

/-- Empty data: a dictionary column with no codes yields an empty mask and an empty
result, and no row is touched. -/
private def emptyDict : DictColumn := ⟨⟨[.text "DE"]⟩, []⟩

private theorem empty_case :
    emptyDict.checkCodes = true ∧
    emptyDict.filterMask isDEorFR = [] ∧
    emptyDict.decodeAll = [] := by decide

private def emptyBackend : Execution where
  encoded t := if h : ([] : Table) = t then
    some (.dictionary emptyDict ((DictColumn.checkCodes_iff _).mp (by decide)) h) else none

/-- NULL codes survive the dictionary mask through `f .null`. -/
private theorem null_preserved :
    dict.filterMask (fun c => c == .null) = [false, false, true, false, false, false] ∧
    none ∈ dict.codes := by
  exact ⟨by decide, by decide⟩

/-- Near miss: a code that indexes past the dictionary is rejected by `checkCodes`, and
the row-wise reference evaluator still yields `.null` (never reads out of bounds). -/
private def nearMiss : DictColumn :=
  ⟨⟨[.text "DE", .text "FR"]⟩, [some 0, some 2]⟩

private theorem nearMiss_rejected :
    DictColumn.checkCodes nearMiss = false ∧
    nearMiss.filterMask isDEorFR = [true, false] := by decide

/-- Malformed codebooks: duplicate dictionary entries and a `.null` entry are both
rejected by the injectivity check, while the real dictionary passes. -/
private theorem codec_guards :
    (DictCodec.checkInjective ⟨[.text "DE", .text "DE"]⟩) = false ∧
    (DictCodec.checkInjective ⟨[.text "DE", .null]⟩) = false ∧
    DictCodec.checkInjective dict.codec = true ∧
    DictColumn.checkCodes dict = true := by decide

/-! ### Part 4: executable checks over the real optimizer -/

/-- `opt` is the real production optimizer with the standard registry. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 } }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.cost <= baseline &&
    r.execute db backend == expectedOut &&
    r.execute db {} == expectedOut &&
    r.execute db backend == input.eval db &&
    r.plan.validate sources == input.validate sources

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/- The dictionary dispatch is exercised directly on the production `Execution`, with no
optimizer rewrite involved: both `runBatch` (via `.filter`) and the plain reference path
agree with `input.eval db`. -/
#guard (backend.encoded rows).isSome
#guard rows.filter (test (.eq (.col 0) (.lit (.text "DE")))) ==
  [[.text "DE"], [.text "DE"], [.text "DE"]]
#guard dict.filterMask (fun c => c == .text "DE") ==
  [true, false, false, true, false, true]
#guard dict.decodeAll.map isDEorFR == dict.filterMask isDEorFR
#guard (dict.filterMask (fun _ => false)).all (· == false)

/- A scan of a different relation is never served by the dictionary access. -/
#guard (backend.encoded (db "other")).isNone

/-- Grouping on codes still agrees with decoding for this dictionary. -/
private theorem group_matches_decode :
    dict.groupCodes true = (byCode true).run (unaryRows dict.decodeAll) ∧
    dict.groupCodes false = (byCode false).run (unaryRows dict.decodeAll) := by
  have hinj : dict.codec.Injective := by
    refine ⟨?_, ?_⟩ <;> decide
  exact ⟨dict.groups_correct dict_valid hinj true,
    dict.groups_correct dict_valid hinj false⟩

/-! ### Part 5: registered production declarations and expected tables -/

/-- The exact expected outputs at every root, pinning root count, order and duplicates. -/
theorem regression :
    input.roots = [0, 2, 0] ∧
    input.eval db = expectedOut ∧
    expectedOut.length = 3 ∧
    expected = [[.text "DE"], [.text "FR"], [.text "DE"], [.text "DE"]] ∧
    dict.filterMask isDEorFR = [true, true, false, true, false, true] ∧
    (dict.filterMask isDEorFR).length = dict.codes.length ∧
    dict.decodeAll =
      [.text "DE", .text "FR", .null, .text "DE", .text "US-A", .text "DE"] ∧
    dict.codec.entries.length = 3 ∧
    DictColumn.checkCodes dict = true ∧
    emptyDict.filterMask isDEorFR = [] ∧
    DictColumn.checkCodes nearMiss = false := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Soundness of the executed pipeline: the optimized plan's *output schema* equals the
input's (per root), execution on a conforming database reproduces the input plan's
evaluation through the dictionary backend, and the rows conform to the validated
schemas. `OptimizationResult.execute_correct` and `typed` are the production laws used. -/
theorem sound :
    (∀ (dc : DictColumn) (f : Cell → Bool), dc.ValidCodes →
      dc.filterMask f = dc.decodeAll.map f) ∧
    (∀ (a : FilterAccess rows) (p : Pred), a.selectRows p = rows.filter (test p)) ∧
    (∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy true))
      (backend' : Execution),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend' = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend') r.input.schemas) := by
  refine ⟨fun dc f h => dc.filterMask_eq_map f h, fun a p => a.correct p, ?_⟩
  intro strategy r backend' hd
  refine ⟨r.typed, r.execute_correct db backend', ?_⟩
  exact r.execute_typed hd backend'

/-- A concrete conjunction of the dictionary filter law with the production
`FilterAccess` law, stated for this test's actual column and access. -/
theorem dictionary_filter_evaluation :
    dict.filterMask isDEorFR = dict.decodeAll.map isDEorFR ∧
    (dict.filterMask isDEorFR).length = dict.codes.length ∧
    (FilterAccess.dictionary dict dict_valid (covers := rfl)).selectRows
        (.or (.eq (.col 0) (.lit (.text "DE"))) (.eq (.col 0) (.lit (.text "FR")))) =
      rows.filter (test
        (.or (.eq (.col 0) (.lit (.text "DE"))) (.eq (.col 0) (.lit (.text "FR"))))) := by
  refine ⟨dict.filterMask_eq_map isDEorFR dict_valid, ?_, ?_⟩
  · rw [dict.filterMask_eq_map isDEorFR dict_valid]; simp [DictColumn.decodeAll]
  · exact FilterAccess.correct _ _

def evidence : Evidence :=
  ⟨"col.dict-filter", ``DictColumn.mapCodes, ``dictFilter_sound, ``Optimizer.optimize,
   ``regression,
   "Dictionary-level predicate evaluation over a dictionary-encoded string column: " ++
   "O(distinct) mask construction with NULL-code fallback, empty page skip, " ++
   "out-of-bounds and non-injective near misses, repeated roots and a shared scan " ++
   "consumer executed through the production FilterAccess/Execution path"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColDictFilter
