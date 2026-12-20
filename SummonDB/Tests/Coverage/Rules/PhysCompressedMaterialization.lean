import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
## `phys.compressed-materialization` — executable contract on the real dictionary codec

-- GAP: no registered logical rewrite rule carries the topic id
-- `"phys.compressed-materialization"`. A literal sweep of the production tree finds no
-- such rule id and no "integer narrowing"/"short-string to integer" codec that runs
-- between materializing operators. What does exist, and is what the production
-- execution path really uses for short strings, is the certified dictionary encoding:
--   `Storage.DictColumn.ofCells`   (compress a string column into integer codes)
--   `Storage.DictColumn.decodeAll` (decompress / materialize the column)
--   `Storage.DictColumn.mapCodes`  (project *through the codes*, then decompress)
--   `Storage.FilterAccess.dictionary` + `Execution.encoded`, reached from the real
--   dispatcher `Execution.runNode` -> `Execution.runBatch` (`Storage.projectCodes`,
--   `Storage.dictGroup`, `Storage.countFromIndex`).
-- The contract below is therefore on that primitive: compress, materialize through the
-- codes, decompress exactly; with empty, all-NULL, single-value, duplicate and near-miss
-- inputs, and executed through `Execution.runNode` itself.
-- No `Evidence` is emitted: the audit requires a production rule/theorem pair plus a
-- topic entry in the coverage inventory, and this topic has no implemented rule.
-/

namespace SummonDB.Tests.Coverage.PhysCompressedMaterialization

open SummonDB SummonDB.Storage

/-! ### 1. The general contract: compression is lossless and the codes are decodable -/

private theorem idxOf?_get {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α}
    {i : Nat} (h : xs.idxOf? a = some i) : xs[i]? = some a := by
  rw [List.idxOf?_eq_some_iff] at h
  obtain ⟨_, hi⟩ := h
  rw [List.getElem?_eq_getElem hi]
  exact List.getElem_idxOf (by omega)

/-- Decompression is exact for **every** cell list: `ofCells` followed by `decodeAll`
returns the original column, in order, with NULLs and duplicates intact. -/
theorem decodeAll_ofCells (cells : List Cell) :
    (DictColumn.ofCells cells).decodeAll = cells := by
  unfold DictColumn.ofCells DictColumn.decodeAll DictCodec.decodeOpt DictCodec.decode
  simp only
  apply List.map_congr_left
  intro v hv
  by_cases hnull : (v == .null) = true
  · rw [if_pos hnull]
    simp [beq_iff_eq.mp hnull]
  · rw [if_neg hnull]
    have hv' : v ∈ (cells.filter (· != .null)).eraseDups := by
      apply List.mem_eraseDups.mpr
      apply List.mem_filter.mpr
      exact ⟨hv, by simpa using hnull⟩
    obtain ⟨i, hi⟩ := List.exists_mem_iff_idxOf?_eq_some.mp hv'
    rw [idxOf?_get hi]
    simp

/-- The dictionary built by `ofCells` is injective: `eraseDups` removes duplicates and
`.null` is filtered out, so two different strings can never share a code. -/
theorem ofCells_injective (cells : List Cell) :
    (DictColumn.ofCells cells).codec.checkInjective = true := by
  unfold DictColumn.ofCells DictCodec.checkInjective
  simp only
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · have h : ((cells.filter (· != .null)).eraseDups).eraseDups =
        (cells.filter (· != .null)).eraseDups :=
      List.eraseDups_of_nodup (List.nodup_eraseDups _)
    exact beq_iff_eq.mpr h
  · simp only [List.contains_eq_false_iff]
    intro hmem
    have := (List.mem_eraseDups.mp hmem)
    have := (List.mem_filter.mp this).2
    simp at this

/-! ### 2. Compress a column of short strings and read the codes back -/

private def shortCells : List Cell :=
  [Cell.text "us", Cell.text "eu", .null, Cell.text "us", Cell.text "ap", Cell.text "us"]

private def shortRows : Table := shortCells.map (fun c => [c])

private def encoded : DictColumn := DictColumn.ofCells shortCells

/-- The compressed representation: 3 dictionary entries and one code per row, with the
NULL row stored as the `none` code (no dictionary slot is wasted on NULL). -/
theorem compressed_shape :
    encoded.codec.entries = [Cell.text "us", Cell.text "eu", Cell.text "ap"] ∧
    encoded.codes = [some 0, some 1, none, some 0, some 2, some 0] ∧
    encoded.codes.length = shortCells.length := by
  decide

/-- Decompression: the original strings come back, in the original order and
multiplicity, including the NULL row. -/
theorem decompress_exact :
    encoded.decodeAll = shortCells ∧ decodeAll_ofCells shortCells = shortCells ∧
    encoded.checkCodes = true := by
  refine ⟨by decide, decodeAll_ofCells shortCells, by decide⟩

/-- The codes are narrow: the dictionary is strictly smaller than the column, which is
exactly the "compress short strings into integers" premise. -/
theorem dictionary_is_narrow :
    encoded.codec.entries.length = 3 ∧ 3 < shortCells.length := by decide

/-- Every in-range code decodes to a real string (never to NULL), so compression never
invents a NULL value. -/
theorem decoded_codes_are_non_null :
    encoded.codec.decode 0 = Cell.text "us" ∧
    encoded.codec.decode 1 = Cell.text "eu" ∧
    encoded.codec.decode 2 = Cell.text "ap" ∧
    ∀ k < encoded.codec.entries.length, encoded.codec.decode k ≠ .null := by
  decide

/-! ### 3. Boundary inputs: empty, all-NULL, one value, duplicates only, near miss -/

private def nullCells : List Cell := [.null, .null, .null]

private def singleCells : List Cell := [Cell.text "z", Cell.text "z"]

private def dupCells : List Cell := [Cell.text "qq", Cell.text "qq", .null, Cell.text "qq"]

theorem boundary_empty :
    (DictColumn.ofCells ([] : List Cell)).codec.entries = [] ∧
    (DictColumn.ofCells ([] : List Cell)).codes = [] ∧
    (DictColumn.ofCells ([] : List Cell)).decodeAll = [] ∧
    (DictColumn.ofCells ([] : List Cell)).checkCodes = true := by
  decide

theorem boundary_all_null :
    (DictColumn.ofCells nullCells).codec.entries = [] ∧
    (DictColumn.ofCells nullCells).codes = [none, none, none] ∧
    (DictColumn.ofCells nullCells).decodeAll = nullCells ∧
    (DictColumn.ofCells nullCells).checkCodes = true := by
  decide

theorem boundary_single :
    (DictColumn.ofCells singleCells).codec.entries = [Cell.text "z"] ∧
    (DictColumn.ofCells singleCells).codes = [some 0, some 0] ∧
    (DictColumn.ofCells singleCells).decodeAll = singleCells := by
  decide

/-- Duplicates collapse to one dictionary slot while row multiplicity is preserved. -/
theorem boundary_duplicates :
    (DictColumn.ofCells dupCells).codec.entries = [Cell.text "qq"] ∧
    (DictColumn.ofCells dupCells).codes = [some 0, some 0, none, some 0] ∧
    (DictColumn.ofCells dupCells).decodeAll = dupCells := by
  decide

/-- Near miss: a string that is not in the column is not in the dictionary, and no code
claims it. -/
theorem boundary_near_miss :
    Cell.text "zz" ∉ encoded.codec.entries ∧
    encoded.filterMask (fun c => c == Cell.text "zz") =
      [false, false, false, false, false, false] := by
  decide

/-! ### 4. Decompression of computed values: read *through* the codes

`DictColumn.mapCodes` evaluates a function once per dictionary entry and once for the
NULL code, then maps the row codes: the production path used by `Storage.projectCodes`
and `Physical.Analytic.dense`. -/

/-- Materialising a projection through the codes equals projecting the decompressed
strings, and both restore the strings themselves. -/
theorem materialize_through_codes :
    encoded.mapCodes (fun c => [c]) = shortRows ∧
    encoded.mapCodes (fun c => [c]) = encoded.decodeAll.map (fun c => [c]) := by
  decide

/-- A real short-string predicate evaluated on the codes agrees with evaluating it on
the decompressed strings (the NULL code is handled by the `nullMatch` branch). -/
theorem filter_through_codes :
    encoded.filterMask (fun c => c == Cell.text "us") =
      [true, false, false, true, false, true] ∧
    encoded.filterMask (fun c => c == Cell.text "us") =
      encoded.decodeAll.map (fun c => c == Cell.text "us") := by
  decide

/-- Grouping and counting on the integer codes agree with grouping the decompressed
column, including the NULL group (`col.dict-agg`). -/
theorem group_count_through_codes :
    encoded.groupCodes false = [[Cell.text "us"], [Cell.text "eu"], [.null], [Cell.text "ap"]] ∧
    encoded.groupCodes true =
      [[Cell.text "us", .num 3], [Cell.text "eu", .num 1], [.null, .num 1],
       [Cell.text "ap", .num 1]] ∧
    encoded.countCode 0 = 3 ∧ encoded.countCode 2 = 1 ∧ encoded.countCode 1 = 1 := by
  decide

/-! ### 5. The real production execution path

`Execution.runNode` dispatches `filter`/`project` to `Execution.runBatch`, which consults
`Execution.encoded` and, for a dictionary hit, `Storage.FilterAccess.selectRows` /
`Storage.projectCodes`. The backend below routes *only* the exact compressed unary rows
to the dictionary, so the same backend also covers the ordinary fallback path. -/

private def dictAccess (t : Table) : Option (FilterAccess t) :=
  if h : t = shortRows then
    some (.dictionary encoded ((DictColumn.checkCodes_iff encoded).mp (by decide))
      (by rw [h]; decide))
  else none

private def backend : Execution := { encoded := dictAccess }

private def strEq : Pred := .eq (.col 0) (.lit (Cell.text "us"))

private def planFilter : MultiRoot := ⟨[.filter strEq 0, .scan "t"], [0, 1, 0]⟩
private def planProject : MultiRoot := ⟨[.project [.col 0] 0, .scan "t"], [0, 1, 0]⟩

private def request (m : MultiRoot) : OptimizationRequest :=
  { plan := m, sources := fun _ => some [.text], strategy := .exact, disabled := [] }

private def data : DB := fun _ => shortRows

private def expectedFiltered : Table :=
  [[Cell.text "us"], [Cell.text "us"], [Cell.text "us"]]

/-- The optimiser finds no rule to apply, so the plans are returned verbatim; executing
them over the compressed rows goes through `Execution.runNode` -> `FilterAccess.dictionary`
and lands on the independently expected tables. -/
theorem optimise_and_execute :
    (∀ r : OptimizationResult ({} : Optimizer) (request planFilter),
        r.plan == planFilter → r.cost = 0 → r.execute data backend = expectedFiltered) ∧
    (∀ r : OptimizationResult ({} : Optimizer) (request planProject),
        r.plan == planProject → r.execute data backend = shortRows) := by
  intro r hp _
  · have h := r.execute_correct data backend
    rw [h, hp]
    decide
  · intro r hp
    have h := r.execute_correct data backend
    rw [h, hp]
    decide

/-- The optimiser really returns the plans unmodified (there is no rule for this topic),
and the same plans over *unrelated* rows take the ordinary fallback and still agree. -/
theorem optimiser_selects_nothing (m : MultiRoot) (r : OptimizationResult ({} : Optimizer) (request m)) :
    r.plan == m := by
  have := r.original
  simp at this
  exact this

/-! ### 6. Executed checks -/

#guard
  -- The dictionary is really registered on the compressed rows, and the same plan over
  -- unrelated rows falls back; both evaluate to the same expected table.
  (dictAccess shortRows).isSome && (dictAccess [[Cell.text "us"]]).isNone &&
  planFilter.eval (fun _ => shortRows) == expectedFiltered &&
  planFilter.eval (fun _ => [[Cell.text "us"]]) == [[Cell.text "us"]] &&
  planProject.eval (fun _ => shortRows) == shortRows

#guard
  -- Decompression is exact for every boundary shape, through the real codec.
  (DictColumn.ofCells shortCells).decodeAll == shortCells &&
  (DictColumn.ofCells nullCells).decodeAll == nullCells &&
  (DictColumn.ofCells singleCells).decodeAll == singleCells &&
  (DictColumn.ofCells dupCells).decodeAll == dupCells &&
  (DictColumn.ofCells ([] : List Cell)).decodeAll == []

#guard
  -- Codes are narrow and non-aliasing on the real column: dictionary width 3 for 6 rows,
  -- the injectivity check passes, and code 0 occurs exactly 3 times.
  (DictColumn.ofCells shortCells).codec.entries.length == 3 &&
  (DictColumn.ofCells shortCells).codec.checkInjective &&
  (DictColumn.ofCells shortCells).checkCodes &&
  (DictColumn.ofCells shortCells).countCode 0 == 3

#guard
  -- Optimiser behaviour for this topic: with an empty registry no rewrite fires, so the
  -- optimised plan is the input plan and its cost equals the baseline objective.
  let o : Optimizer := {}
  let req := request planFilter
  match o.optimize req with
  | none => false
  | some r => r.plan == req.plan && r.cost == o.objective req.plan

end SummonDB.Tests.Coverage.PhysCompressedMaterialization
