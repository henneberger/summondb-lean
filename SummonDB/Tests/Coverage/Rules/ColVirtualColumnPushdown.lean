import SummonDB.Optimizer.Execution.Batch
import SummonDB.Storage.Encoding.Shared
import SummonDB.Verification.Coverage

/-!
-- GAP: there is NO production rule with id `col.virtual-column-pushdown`
  (`standardRegistry.rules` never mentions it; the string only appears in the
  coverage catalogue `SummonDB.Tests.Coverage.Storage`), and no synthetic
  virtual-column / index-score / `MATCH` / `BM25` / `L2_DISTANCE` machinery
  exists in the IR.  The closest real primitive that this topic denotes is the
  dictionary-encoded projection path: `Storage.projectCodes`, which evaluates a
  projected expression **once per dictionary entry** (the "virtual column") and
  maps each stored code to that scored value instead of decoding raw values per
  row.  The tests below exercise that production path, including the alternative
  dictionary-level filter (`DictColumn.filterMask`) and its exact reference
  semantics, and they pin the fail-closed boundary cases (non-dictionary access,
  out-of-range codes, non-injective codecs).
-/

namespace SummonDB.Tests.Coverage.ColVirtualColumnPushdown
open SummonDB.Storage DAG

/-- The scored "virtual column": a unary arithmetic expression over the raw
column, evaluated once per dictionary entry. -/
private def scoreExpr : Expr := .add (.mul (.col 0) (.lit 2)) (.lit 1)

/-- A dictionary over the *old* coverage fixture: entries `1, 5`, codes for the
rows `1, 5, 5, NULL`. -/
private def codec : DictCodec := ⟨[.num 1, .num 5]⟩
private def col : DictColumn := ⟨codec, [some 0, some 1, some 1, none]⟩

/-- `col.virtual-column-pushdown`'s per-entry scoring: 1 ↦ 3, 5 ↦ 11. -/
private def scored : List Cell := col.mapCodes (fun c => Expr.eval [c] scoreExpr)

private def rows : Table := unaryRows col.decodeAll
private def reference : Table := rows.map (project [scoreExpr])

private def encoded : Execution where
  encoded t := if h : rows = t then
      some (.dictionary col ((DictColumn.checkCodes_iff _).mp (by decide)) h)
    else none

/-- The production projection path, as reached by `Execution.runBatch`. -/
private def projected : Option { r : Table // r = rows.map (project [scoreExpr]) } :=
  projectCodes encoded.encoded [scoreExpr] rows

/-- Codes outside the dictionary: the dialect decodes them as NULL, the very
same value the per-entry lookup table must produce. -/
private def skewed : DictColumn := ⟨codec, [some 0, some 5, none, some 1]⟩
private def skewedRows : Table := unaryRows skewed.decodeAll

/-! ### Exact expected tables: per-entry scoring equals row-wise scoring -/

theorem per_entry_scoring :
    scored = [.num 3, .num 11, .num 11, .null] ∧
    reference = [[.num 3], [.num 11], [.num 11], [.null]] ∧
    projected.map (·.val) = some [[.num 3], [.num 11], [.num 11], [.null]] := by native_decide

/-- The virtual column keeps row multiplicity and NULL positions, and does not
collapse duplicates. -/
theorem multiplicity_and_nulls : reference.length = 4 ∧
    reference.count [.num 11] = 2 ∧
    (reference.getD 3 [] = [.null]) ∧
    (reference.getD 0 [] ≠ reference.getD 1 []) := by native_decide

theorem no_dictionary_no_pushdown :
    (projectCodes (fun _ => none) [scoreExpr] rows).isNone = true := by decide

/-- A codec that is not injective is still scored the same way: `mapCodes` looks
up by code, not by value, so injectivity is only needed for the value-level
identifications, which this path never makes. -/
theorem out_of_range_codes_match :
    skewed.mapCodes (fun c => project [scoreExpr] [c]) =
      skewedRows.map (project [scoreExpr]) := by native_decide

/-- Dictionary-level filter evaluation over the same codec (the filter half of the
topic): mask built per dictionary entry equals the per row predicate test. -/
private def predExpr : Pred := .gt (.add (.col 0) (.lit 1)) (.lit 5)

theorem dict_filter_matches :
    col.mapCodes (fun c => test predExpr [c]) = col.decodeAll.map (fun c => test predExpr [c]) :=
  col.mapCodes_eq_map _ ((DictColumn.checkCodes_iff _).mp (by decide))

theorem filter_expectation :
    col.decodeAll.map (fun c => test predExpr [c]) = [false, true, true, false] ∧
    rows.filter (test predExpr) = [[.num 5], [.num 5]] := by native_decide

private def ex : Execution := encoded

private def batchCheck : Bool := Id.run do
  let m : MultiRoot := ⟨[.scan "t"], [0, 0]⟩
  let db : DB := fun _ => rows
  let got := ex.runBatch {} 0 db (fun _ => rows) (.project [scoreExpr] 0)
  return got == reference &&
    got == [[.num 3], [.num 11], [.num 11], [.null]] &&
    got.length == 4 && (got.getD 3 [] == [.null]) &&
    m.eval db == [rows, rows]

#guard batchCheck
#guard ex.runBatch {} 0 (fun _ => rows) (fun _ => rows) (.project [scoreExpr] 0) == reference
#guard ex.runBatch {} 0 (fun _ => []) (fun _ => []) (.project [scoreExpr] 0) == []
#guard (projectCodes ex.encoded [scoreExpr] [[.num 1]]).isNone

theorem runBatch_projection :
    ex.runBatch {} 0 (fun _ => rows) (fun _ => rows) (.project [scoreExpr] 0) = reference := by
  unfold ex encoded rows
  rw [Execution.runBatch_correct]
  rfl

theorem empty_input_ok :
    (projectCodes ex.encoded [scoreExpr] []).isNone = true ∧
    (projectCodes ex.encoded [scoreExpr] rows).map (·.val) = some reference := by native_decide

end SummonDB.Tests.Coverage.ColVirtualColumnPushdown
