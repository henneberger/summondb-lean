import SummonDB.Optimizer
import SummonDB.Storage.AdvancedIndex
import SummonDB.Verification.Coverage

/-!
# `col.inverted-skip` — Inverted posting-list filtering over array columns

The topic describes a *logical* rewrite replacing a filter over an array column by a
posting-list probe, driven by skip pointers. Checked against production:

* No `Rule` / `Pass` / `Expansion` carrying the topic id exists in
  `standardRegistry.rules`, and no optimizer rule offers it. The id is only a
  catalogue string (see `SummonDB.Tests.Integration.storageTopics`).
* The matching production primitive is `SummonDB.Storage.AdvancedIndex.ArrayIndex`:
  it builds a term → posting-list inverted index over an array column
  (`ArrayIndex.build`) and certifies a posting-based answer with a `Posting` witness
  (`ArrayIndex.contains` → `Posting.check`), returning `none` when the candidate row
  ids do not reproduce the predicate exactly.
* `ArrayIndex` has no query-time rule hook and is not reachable from
  `Optimizer.optimize`, so an optimizer-shaped `Evidence` entry for this topic would
  be unsupported. This file pins down the real contract of the inverted index —
  posting ids, duplicate collapsing, NULL and empty-array handling, misses, and the
  certification gate — and omits `Evidence`.

-- GAP: no registered rewrite rule for `col.inverted-skip` exists; the scope described
--      (rewriting a `Pred` filter into a posting probe) is not implemented.
-- GAP: `ArrayIndex` exposes no `advance`/skip-pointer API, so the skip semantics
--      named in the topic cannot be asserted from production.
-/

namespace SummonDB.Tests.Coverage.ColInvertedSkip
open Verification SummonDB.Storage.AdvancedIndex

/-- The predicate `ArrayIndex.contains` certifies: membership from a scalar term. -/
private def membership (term : Atom) : Pred :=
  .eq (.call .inArray (.lit (.scalar term)) (.col 0)) (.lit (.scalar (.bool true)))

private def storageTerm : Pred := membership (.text "storage")

private def missingPred : Pred := membership (.text "missing")

private def arrRows : Table :=
  [[.array [.text "storage", .text "columnar"]],
   [.array [.text "compression", .text "columnar"]],
   [.array [.text "storage"]],
   [.array []],
   [.null],
   [.array [.text "storage", .text "storage"]],
   [.array [.text "compression"]],
   [.array [.text "storage", .text "columnar"]]]

private def storageIndex := ArrayIndex.build 0 arrRows

/-- Row positions whose array cell at `col` contains `term`, computed directly from the
rows, independently of `ArrayIndex`. -/
private def expectedIds (rows : Table) (col : Nat) (term : Atom) : List Nat :=
  rows.zipIdx.filterMap fun (row, i) =>
    match Row.atCol row col with
    | .array terms => if terms.contains term then some i else none
    | _ => none

/-! ## Independent explicit expectation tables

Duplicated terms inside one row (`row 5`) contribute that row once; an empty array
(`row 3`) and a NULL cell (`row 4`) match no term, so a missing term yields an empty
posting list rather than `none`. Expected ids are written out literally and checked
against the index and against the independent row scan. -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    arrRows.length = 8 ∧
    (ArrayIndex.build 0 arrRows).lists.getD (.text "storage") [] = [0, 2, 5, 7] ∧
    (ArrayIndex.build 0 arrRows).lists.getD (.text "columnar") [] = [0, 1, 7] ∧
    (ArrayIndex.build 0 arrRows).lists.getD (.text "compression") [] = [1, 6] ∧
    (ArrayIndex.build 0 arrRows).lists.getD (.text "missing") [] = [] ∧
    (storageIndex.contains (.text "storage")).map (·.ids) = some [0, 2, 5, 7] ∧
    (storageIndex.contains (.text "missing")).map (·.ids) = some [] ∧
    expectedIds arrRows 0 (.text "storage") = [0, 2, 5, 7] ∧
    arrRows.filter (test storageTerm) =
      [[.array [.text "storage", .text "columnar"]], [.array [.text "storage"]],
       [.array [.text "storage", .text "storage"]],
       [.array [.text "storage", .text "columnar"]]] ∧
    arrRows.filter (test missingPred) = [] := by
  native_decide

#guard arrRows.length == 8
#guard (ArrayIndex.build 0 arrRows).lists.getD (.text "storage") [] == [0, 2, 5, 7]
#guard (ArrayIndex.build 0 arrRows).lists.getD (.text "columnar") [] == [0, 1, 7]
#guard (ArrayIndex.build 0 arrRows).lists.getD (.text "compression") [] == [1, 6]
#guard (ArrayIndex.build 0 arrRows).lists.getD (.text "missing") [] == []
#guard (storageIndex.contains (.text "storage")).map (·.ids) == some [0, 2, 5, 7]
#guard (storageIndex.contains (.text "missing")).map (·.ids) == some []
#guard expectedIds arrRows 0 (.text "storage") == [0, 2, 5, 7]
#guard arrRows.filter (test storageTerm) ==
    [[.array [.text "storage", .text "columnar"]], [.array [.text "storage"]],
     [.array [.text "storage", .text "storage"]],
     [.array [.text "storage", .text "columnar"]]]
#guard arrRows.filter (test missingPred) == []

/-! ## The certification gate

`Posting.check` returns `none` unless the candidate row ids reproduce the predicate's
filter exactly, and a certified posting list therefore gathers to that filter. -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem check_gate :
    (Posting.check arrRows storageTerm [0, 5, 2, 7]).isSome = false ∧
    (Posting.check arrRows storageTerm [0, 2, 5, 7]).isSome = true ∧
    (Posting.check arrRows storageTerm [0, 2, 5]).isSome = false ∧
    (Posting.check arrRows missingPred [0]).isSome = false ∧
    (Posting.check arrRows missingPred []).isSome = true := by
  native_decide

#guard (Posting.check arrRows storageTerm [0, 5, 2, 7]).isSome == false
#guard (Posting.check arrRows storageTerm [0, 2, 5, 7]).isSome == true
#guard (Posting.check arrRows storageTerm [0, 2, 5]).isSome == false
#guard (Posting.check arrRows missingPred [0]).isSome == false
#guard (Posting.check arrRows missingPred []).isSome == true

/-- Every certified posting list gathers back to the predicate filter, so the index
answer and the scan oracle agree. -/
theorem certified_gathers :
    ∀ p : Posting, (ArrayIndex.build 0 arrRows).contains (.text "storage") = some p →
      p.data.gather p.ids = arrRows.filter (test storageTerm) := by
  intro p hp
  simp only [ArrayIndex.contains, Posting.check] at hp
  split at hp
  · injection hp with hp
    subst hp
    assumption
  · cases hp

/-! ## Empty data and a single-row boundary -/

private def singleRow : Table := [[.array [.text "storage"]]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem boundaries :
    (ArrayIndex.build 0 ([] : Table)).lists.getD (.text "storage") [] = [] ∧
    ((ArrayIndex.build 0 ([] : Table)).contains (.text "storage")).map (·.ids) = some [] ∧
    (ArrayIndex.build 0 singleRow).lists.getD (.text "storage") [] = [0] ∧
    ((ArrayIndex.build 0 singleRow).contains (.text "storage")).isSome = true := by
  native_decide

#guard (ArrayIndex.build 0 ([] : Table)).lists.getD (.text "storage") [] == []
#guard ((ArrayIndex.build 0 ([] : Table)).contains (.text "storage")).map (·.ids) == some []
#guard (ArrayIndex.build 0 singleRow).lists.getD (.text "storage") [] == [0]
#guard ((ArrayIndex.build 0 singleRow).contains (.text "storage")).isSome == true

end SummonDB.Tests.Coverage.ColInvertedSkip
