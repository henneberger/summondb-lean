import SummonDB.Optimizer
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprInverseDictLookup
open DAG SummonDB.Storage Verification

/-!
-- GAP: no production rule has ID `expr.inverse-dict-lookup`. It appears in no
-- registered rule set (`explorationRules`, `normalizationRules`, `joinRules`,
-- `physicalRules`, `storageRules`, `streamCandidateRules`, `standardRegistry`),
-- and there is no dictionary-lookup expression in `Pred`/`Expr`. The closest
-- real production feature is the certified dictionary-encoded column path of
-- `col.dict-filter`: `DictColumn.ofCells` builds an injective codebook,
-- `DictColumn.filterMask` evaluates a unary predicate once per dictionary entry
-- instead of once per row, and `DictColumn.countCode` counts matches directly
-- on integer codes. That is exactly the "collect the keys whose attribute
-- matches, then test the raw key code" direction described by the topic, so
-- this file contracts those real declarations. No optimizer wrapper is used
-- and no `Evidence` is supplied.
-/

/-! ### Dictionary fixture: a dictionary table of (key code -> attribute) -/

-- Attribute cells as stored in the dictionary column, with a repeated
-- attribute (`book` three times), NULLs, and distinct entries.
private def dictCells : List Cell :=
  [.text "book", .text "toy", .null, .text "book", .text "film", .text "book"]

private def dict : DictColumn := DictColumn.ofCells dictCells

/-! ### Structural facts about this instance (`decide`, explicit expectations) -/

-- The codebook is injective and every code is in range, so a per-entry
-- predicate decision is exact for every row.
theorem codebook : dict.codec.checkInjective = true ∧ dict.checkCodes = true := by decide

-- The dictionary table itself: distinct non-NULL attribute values in order,
-- no `.null` entry, hence the injectivity certificate.
theorem codebook_entries :
    dict.codec.entries = [.text "book", .text "toy", .text "film"] ∧
    dict.codec.checkInjective = true ∧
    dict.codec.entries.length = 3 := by decide

/-! ### The production law: evaluate the attribute predicate per entry -/

theorem dictionary_level :
    dict.codec.checkInjective = true ∧ dict.checkCodes = true ∧
    -- per-entry mask: one decision per dictionary entry, not per row
    dict.codec.entries.map (fun c => c == .text "book") == [true, false, false] ∧
    -- row mask: code-level evaluation, repeated attribute and NULL preserved
    dict.filterMask (fun c => c == .text "book") ==
      [true, false, false, true, false, true] ∧
    -- the rows selected by the attribute filter, in order, multiplicity kept
    dict.codes.map dict.codec.decodeOpt == dictCells ∧
    dict.decodeAll.filter (fun c => c == .text "book") ==
      [.text "book", .text "book", .text "book"] := by decide

/-- Soundness of the dictionary path (`DictColumn.filterMask_eq_map`): the
code-level filter mask equals the mask obtained by decoding every row first.
This is what licenses evaluating the attribute predicate once per dictionary
entry instead of once per fact row. -/
theorem filterMask_sound :
    dict.codec.checkInjective = true ∧
    dict.filterMask (fun c => c == .text "book") =
      dict.decodeAll.map (fun c => c == .text "book") := by
  refine ⟨by decide, ?_⟩
  exact dict.filterMask_eq_map (fun c => c == .text "book")
    ((DictColumn.checkCodes_iff dict).mp (by decide))

/-! ### Counting matching keys at code level -/

theorem count_code :
    dict.countCode 0 = 3 ∧ dict.countCode 1 = 1 ∧ dict.countCode 2 = 1 ∧
    dict.countCode 3 = 0 := by decide

/-- `DictColumn.countCode_eq_countCell`: a code count equals the decoded count. -/
theorem count_code_sound :
    dict.countCode 0 = dict.decodeAll.countP (· == .text "book") := by
  have hinj : dict.codec.Injective := by
    refine ⟨?_, ?_⟩ <;> decide
  have h := DictColumn.countCode_eq_countCell dict hinj
    ((DictColumn.checkCodes_iff dict).mp (by decide))
    (k := 0) (by decide)
  rw [h]
  rfl

/-! ### The real `FilterAccess.dictionary` backend -/

private def unary : Table :=
  [[.text "book"], [.text "toy"], [.null], [.text "book"], [.text "film"],
   [.text "book"]]

private def access : FilterAccess unary :=
  .dictionary dict ((DictColumn.checkCodes_iff dict).mp (by decide)) rfl

theorem access_correct (p : Pred) :
    access.selectRows p = unary.filter (test p) :=
  FilterAccess.correct access p

-- Positive hits keep order and duplicate rows.
#guard access.selectRows (.eq (.col 0) (.lit (.text "book"))) ==
  [[.text "book"], [.text "book"], [.text "book"]]
#guard access.selectRows (.eq (.col 0) (.lit (.text "toy"))) == [[.text "toy"]]
#guard access.selectRows (.eq (.col 0) (.lit (.text "film"))) == [[.text "film"]]
-- Negative: an attribute no entry carries matches nothing.
#guard access.selectRows (.eq (.col 0) (.lit (.text "missing"))) == []
-- NULL-safety: the NULL row is only reachable through IS NULL.
#guard access.selectRows (.isNull (.col 0)) == [[.null]]
#guard access.selectRows (.neg (.isNull (.col 0))) ==
  [[.text "book"], [.text "toy"], [.text "book"], [.text "film"], [.text "book"]]

-- Counts computed from the code mask, never by decoding rows.
#guard (access.countWhere (.eq (.col 0) (.lit (.text "book")))).map (fun n => n.val) == some 3
#guard (access.countWhere (.eq (.col 0) (.lit (.text "toy")))).map (fun n => n.val) == some 1
#guard (access.countWhere (.isNull (.col 0))).map (fun n => n.val) == some 1

/-! ### Boundary: out-of-range codes and the certificate that rejects them -/

-- Code `5` is out of range for a two-entry codebook: `checkCodes` must reject
-- it, and the out-of-range decode is `.null`, never a spurious match.
private def sketchy : DictColumn :=
  ⟨⟨[.text "a", .text "b"]⟩, [some 0, some 5, none]⟩

theorem boundary_checkCodes :
    sketchy.checkCodes = false ∧
    sketchy.codec.checkInjective = true ∧
    sketchy.codec.decode 5 = .null ∧
    sketchy.codec.decode 0 = .text "a" := by decide

-- Positive control of the same shape with in-range codes.
private def okCol : DictColumn :=
  ⟨⟨[.text "a", .text "b"]⟩, [some 0, some 1, none]⟩

#guard okCol.checkCodes == true
#guard sketchy.checkCodes == false
-- The mask still maps the out-of-range code to the NULL decision (false).
#guard sketchy.filterMask (fun c => c == .text "a") == [true, false, false]
#guard sketchy.codes.map sketchy.codec.decodeOpt == [.text "a", .null, .null]

/-! ### Empty dictionary table (defensive boundary) -/

private def noRows : DictColumn := DictColumn.ofCells []
#guard noRows.decodeAll == []
#guard noRows.checkCodes == true
#guard noRows.filterMask (fun c => c == .text "book") == []
#guard noRows.countCode 0 == 0

/-! ### Single-entry dictionary: repeated and NULL behaviour -/

private def oneCol : DictColumn := DictColumn.ofCells [.text "book", .null, .text "book"]
#guard oneCol.codec.entries == [.text "book"]
#guard oneCol.filterMask (fun c => c == .text "book") == [true, false, true]
#guard oneCol.countCode 0 == 2
#guard oneCol.countCode 1 == 0

end SummonDB.Tests.Coverage.ExprInverseDictLookup
