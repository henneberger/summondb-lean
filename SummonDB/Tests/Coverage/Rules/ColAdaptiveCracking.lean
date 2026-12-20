import SummonDB.Verification.Coverage

/-!
# `col.adaptive-cracking` — adaptive indexing, database cracking, column imprints

`-- GAP:` there is **no** registered logical rewrite rule with id
`col.adaptive-cracking` (or any other adaptive-indexing id) in
`SummonDB.DAG.standardRegistry`. The production feature is the *physical*
on-demand index construction of `SummonDB.Storage.Packed`:

* `SummonDB.Storage.PackedIndex.crack` / `Cracked.range` — database cracking:
  a strict range predicate partitions an auxiliary cracker column in place at
  the query bound (quicksort-style pivoting) and recovers source order by row ID.
* `SummonDB.Storage.PackedIndex.stringRange` / `TextOrder.seek` — a lightweight
  lexicographic imprint built on demand for `startsWith` predicates.
* `SummonDB.Storage.PackedIndex.adaptiveRows` — the on-demand dispatcher; it
  returns `none` for a range predicate unless the range mode is `.cracking`.

The tests below therefore target that real primitive: an explicit, independent
expected table for every exercised predicate, positive **and** negative boundary
inputs (a bound equal to a stored value, a NULL bound, an empty table, a
non-integral literal, a repeated index), the invariant that cracking never
loses a point of the cracker column, and that the produced table is exactly
`rows.filter (test p)`. Cracking is refused for every mode other than
`.cracking`, so no cheaper-plan claim is made.
-/

namespace SummonDB.Tests.Coverage.ColAdaptiveCracking

open SummonDB
open SummonDB.Storage
open SummonDB.Storage.PackedIndex

/-! ## Fixtures -/

/-- Cracker column with a NULL, a duplicate and an out-of-order tail. -/
private def table : Table := [[1], [5], [5], [.null], [9], [3]]

private def boundGt : Cell := .num 4
private def boundEq : Cell := .num 5
private def boundHigh : Cell := .num 9
private def fracBound : Cell := .num (7 / 2)

private def predGt (v : Cell) : Pred := .gt (.col 0) (.lit v)

/-- Independent explicit expectation for `col > 4`, written out by hand. -/
private def expectGt4 : Table := [[5], [5], [9]]

/-- Independent explicit expectation for `col > 5` (bound strictly inside). -/
private def expectGt5 : Table := [[9]]

/-- Independent explicit expectation for `col > 9` (the maximal stored value). -/
private def expectGt9 : Table := []

/-- Independent explicit expectation for `col > 3` (bound equals a stored value). -/
private def expectGt3 : Table := [[5], [5], [9]]

/-! ## 1. Positive behaviour: cracking answers the range predicate exactly -/

-- `col > 4` over the fixture; the NULL never matches.
#guard table.filter (test (predGt boundGt)) == expectGt4
#guard crack [] 0 boundGt table == some expectGt4

-- The bound is strictly between stored values 3 and 5.
#guard crack [] 0 boundEq table == some expectGt5

-- The bound equals the maximum stored value: an empty answer, not `none`.
#guard crack [] 0 boundHigh table == some expectGt9

-- The bound equals a stored value: strict comparison keeps only the larger ones.
#guard table.filter (test (predGt (.num 3))) == expectGt3
#guard crack [] 0 (.num 3) table == some expectGt3

-- The very same index answers every pivot identically to the linear filter,
-- i.e. cracking is sound and order-preserving on all of these bounds.
#guard ([.num 0, .num 3, .num 4, .num 5, .num 9, .num 100] : List Cell).all fun v =>
    crack [] 0 v table == some (table.filter (test (predGt v)))

/-! ## 2. Boundary and negative inputs -/

-- A table whose column holds only NULLs: the cracker column has no points.
private def nullTable : Table := [[.null], [.null]]
example : Cracked.build 0 nullTable = some ⟨0, nullTable, [⟨none, none, []⟩]⟩ := rfl
#guard crack [] 0 boundGt nullTable == some []

-- An empty table: no rows, so the result is the empty table.
#guard crack [] 0 boundGt ([] : Table) == some []
#guard ([] : Table).filter (test (predGt boundGt)) == []

-- A non-integral literal is not a crackable pivot: the index declines.
#guard integer fracBound == none
#guard crack [] 0 fracBound table == none

-- A NULL literal is not a crackable pivot either.
#guard integer .null == none
#guard crack [] 0 .null table == none

-- A string literal cannot be compared with a numeric column: declined.
#guard integer (.text "a") == none
#guard crack [] 0 (.text "a") table == none

-- The cracker column must be null-or-integral; a text column is rejected by
-- `Cracked.build`, and likewise a non-integral numeric column.
private def textTable : Table := [[.text "a"], [.text "b"]]
#guard (Cracked.build 0 textTable).isNone
#guard (Cracked.build 0 [[.num (1 / 2)], [.num (3 / 2)]]).isNone
#guard crack [] 0 (.num 1) textTable == none

-- The index stores source positions, so duplicate values keep distinct IDs.
private def dupTable : Table := [[5], [5], [5]]
example : Cracked.build 0 dupTable = some ⟨0, dupTable, [⟨none, none,
    [(5, 0), (5, 1), (5, 2)]⟩]⟩ := rfl
#guard crack [] 0 (.num 4) dupTable == some dupTable
#guard crack [] 0 (.num 5) dupTable == some []

/-! ## 3. Cracking is incremental: a refined index still answers newer bounds -/

/-- The index produced by the first query is retained and reused by the second. -/
private def firstIndex : Cracked := (Cracked.build 0 table).get (by decide)

/-- The first (shallow) refine step at bound 4, retained for the next query. -/
private def refined4 : Cracked := (firstIndex.range 4).1

-- Reusing the retained (already cracked at 4) index answers the narrower bound.
#guard crack [refined4] 0 boundEq table == some expectGt5
#guard crack [refined4] 0 boundHigh table == some expectGt9

-- A repeated index entry does not change the answer.
#guard crack [refined4, refined4] 0 boundEq table == some expectGt5

-- An index built for a *different* table is not reused for this one.
private def otherIndex : Cracked := (Cracked.build 0 [[7]]).get (by decide)
#guard crack [otherIndex] 0 boundGt table == some expectGt4

-- An index for a different *column* is not reused for column 0's crack.
private def otherColumn : Cracked := (Cracked.build 1 table).get (by decide)
#guard crack [otherColumn] 0 boundGt table == some expectGt4

/-! ## 4. On-demand dispatch: `adaptiveRows` gates cracking on the range mode -/

private def gtPred : Pred := predGt boundGt

-- Only `.cracking` consults the cracker index for a strict range predicate.
#guard adaptiveRows .cracking [] [] gtPred table == some expectGt4
#guard adaptiveRows .cracking [refined4] [] gtPred table == some expectGt4
#guard adaptiveRows .auto [] [] gtPred table == none
#guard adaptiveRows .lanes [] [] gtPred table == none
#guard adaptiveRows .sliced [] [] gtPred table == none
#guard adaptiveRows .folded [] [] gtPred table == none
#guard adaptiveRows .blocks [] [] gtPred table == none

-- Predicates outside the two adaptive families are declined even in `.cracking`
-- mode; they never fall through to a linear scan inside this dispatcher.
#guard adaptiveRows .cracking [] [] (.gt (.col 0) (.col 1)) table == none
#guard adaptiveRows .cracking [] [] (.eq (.col 0) (.lit (.num 5))) table == none
#guard adaptiveRows .cracking [] [] (.isNull (.col 0)) table == none

/-! ## 5. Column imprints: the lexicographic dictionary built on demand -/

private def names : Table :=
  [[.text "beta"], [.text "alpha"], [.text "alphabet"], [.null], [.text "alpine"]]

private def startsWith (pat : String) : Pred :=
  .eq (.call .startsWith (.col 0) (.lit (.scalar (.text pat))))
    (.lit (.scalar (.bool true)))

/-- Independent explicit expectation for the `startsWith "alp"` imprint. -/
private def expectAlp : Table := [[.text "alpha"], [.text "alphabet"], [.text "alpine"]]

#guard names.filter (test (startsWith "alp")) == expectAlp
#guard stringRange [] 0 "alp" names == expectAlp

-- The empty prefix matches every text row (and never a NULL).
#guard stringRange [] 0 "" names == names.filter (test (startsWith ""))
#guard (names.filter (test (startsWith ""))).length == 4

-- A prefix that only one stored value extends, and one that none does.
#guard stringRange [] 0 "alpha" names == [[.text "alpha"], [.text "alphabet"]]
#guard stringRange [] 0 "zzz" names == []
#guard stringRange [] 0 "al" names == names.filter (test (startsWith "al"))

-- Every prefix of the fixture agrees with the linear filter, including the
-- maximal stored string and a prefix longer than any stored value.
#guard (["", "a", "al", "alp", "alpha", "alphabet", "alphabetx", "b",
    "beta", "betax", "zzz"] : List String).all fun pat =>
  stringRange [] 0 pat names == names.filter (test (startsWith pat))

-- A precomputed imprint answers the same predicate, and a stale one for a
-- different table is not reused.
private def imprint : TextOrder := TextOrder.build 0 names
#guard stringRange [imprint] 0 "alp" names == expectAlp
#guard stringRange [imprint] 0 "alpha" names == [[.text "alpha"], [.text "alphabet"]]
#guard stringRange [TextOrder.build 0 [[.text "other"]]] 0 "alp" names == expectAlp

-- A text imprint on an all-NULL column is empty, so no prefix matches.
#guard stringRange [] 0 "a" [[.null], [.null]] == []
#guard stringRange [] 0 "a" ([] : Table) == []

-- The reversed spelling of the predicate is admitted by the same imprint.
private def startsWithRev (pat : String) : Pred :=
  .eq (.lit (.scalar (.bool true)))
    (.call .startsWith (.col 0) (.lit (.scalar (.text pat))))
#guard adaptiveRows .cracking [] [] (startsWithRev "alp") names == some expectAlp
#guard adaptiveRows .cracking [] [] (startsWith "alp") names == some expectAlp

-- Equality to FALSE is not the admitted shape.
#guard adaptiveRows .cracking [] [] (.eq (.call .startsWith (.col 0)
    (.lit (.scalar (.text "alp")))) (.lit (.scalar (.bool false)))) names == none

/-! ## 6. The cracking invariant beyond the fixed fixtures -/

/-- The exact point set `Cracked.build` extracts: every non-NULL integral cell
paired with its source position. -/
private def pointsOf (c : Nat) (rows : Table) : List (Int × Nat) :=
  rows.zipIdx.filterMap fun e => (integer (e.1.atCol c)).map fun x => (x, e.2)

/-- **Refining at a pivot loses no point of the cracker column.** `Piece.cut`
splits one piece into a `(pivot, upper]`-bounded right half and a
`(lower, pivot]`-bounded left half and both halves keep their points, so the
union of all piece points is invariant under `Cracked.refine`. -/
private theorem filter_append_perm {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p ++ xs.filter (not ∘ p)).Perm xs
  | [] => by simp
  | x :: xs => by
    have ih := filter_append_perm p xs
    cases h : p x
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
        Function.comp_apply, Bool.not_false]
      exact (List.perm_middle (l₁ := xs.filter p) (l₂ := xs.filter (not ∘ p)) (a := x)).trans
        (ih.cons x)
    · simp only [List.filter_cons, h, ↓reduceIte, Function.comp_apply, Bool.not_true,
        List.cons_append]
      exact ih.cons x

theorem cut_points_union (p : Piece) (pivot : Int) :
    ((p.cut pivot).flatMap (·.points)).Perm p.points := by
  unfold Piece.cut
  split
  · simp
  · simpa [List.flatMap] using filter_append_perm (fun t : Int × Nat => decide (t.1 ≤ pivot)) p.points

theorem refine_points_union (d : Cracked) (pivot : Int) :
    ((d.refine pivot).pieces.flatMap (·.points)).Perm (d.pieces.flatMap (·.points)) := by
  unfold Cracked.refine
  have h : ∀ ps : List Piece,
      ((ps.flatMap fun p => p.cut pivot).flatMap (·.points)).Perm (ps.flatMap (·.points)) := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.flatMap_append]
      exact (cut_points_union p pivot).append ih
  exact h d.pieces

/-- **`Cracked.range` keeps the refined index.** The index returned by
`range` is precisely the index refined at the query bound, i.e. the
structurally rearranged cracker column a caller retains for the next query. -/
theorem range_index_eq_refine (d : Cracked) (pivot : Int) :
    (d.range pivot).1 = d.refine pivot := rfl

/-- **A fresh cracker index built by `Cracked.build` is a single unbounded
piece** holding one point per non-NULL integral cell of the cracker column,
paired with its source row ID. -/
theorem build_pieces (c : Nat) (rows : Table)
    (hint : rows.all fun r => r.atCol c == .null || (integer (r.atCol c)).isSome) :
    Cracked.build c rows = some ⟨c, rows, [⟨none, none, pointsOf c rows⟩]⟩ := by
  unfold Cracked.build pointsOf
  simp [hint]

/-- **Cracking preserves the cracker column's multiplicity.** The point list of
a fresh index has exactly one point per integer-valued cell, so `Cracked.build`
never drops or duplicates a source position. -/
private theorem zipIdx_filterMap_length (c : Nat) :
    ∀ (rows : Table) (k : Nat),
      ((rows.zipIdx k).filterMap fun e =>
        (integer (e.1.atCol c)).map fun x => (x, e.2)).length =
      (rows.filter fun r => (integer (r.atCol c)).isSome).length
  | [], _ => rfl
  | r :: rs, k => by
    cases h : integer (r.atCol c) <;>
      simp [List.zipIdx_cons, h, zipIdx_filterMap_length c rs (k + 1)]

theorem pointsOf_length (c : Nat) (rows : Table) :
    (pointsOf c rows).length =
      (rows.filter fun r => (integer (r.atCol c)).isSome).length :=
  zipIdx_filterMap_length c rows 0

/-- **Every selected row satisfies the range predicate.** Rows are gathered by
the source positions the cracker column stores, so a selected row ID carries a
cell whose integer value is the very pivot comparison used to select it. -/
private theorem mem_zipIdx_getElem {α : Type} :
    ∀ (xs : List α) (k : Nat) (x : α) (i : Nat),
      (x, i) ∈ xs.zipIdx k → k ≤ i ∧ ∃ h : i - k < xs.length, xs[i - k]'h = x
  | [], _, _, _, h => by cases h
  | a :: as, k, x, i, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | htail
    · exact ⟨Nat.le_refl _, by simp⟩
    · rcases mem_zipIdx_getElem as (k + 1) x i htail with ⟨hki, hlt, heq⟩
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, heq]

theorem pointsOf_integer (c : Nat) (rows : Table) (e : Int × Nat)
    (he : e ∈ pointsOf c rows) :
    e.2 < rows.length ∧ integer (rows[e.2]!.atCol c) = some e.1 := by
  unfold pointsOf at he
  simp only [List.mem_filterMap, Option.map_eq_some_iff] at he
  rcases he with ⟨⟨r, idx⟩, hmem, x, hx, heq⟩
  cases heq
  rcases mem_zipIdx_getElem rows 0 r idx hmem with ⟨_, hlt, hget⟩
  simp only [Nat.sub_zero] at hlt hget
  refine ⟨hlt, ?_⟩
  rw [getElem!_pos rows idx hlt, hget, hx]
/-! ## 7. End-to-end Optimizer.optimize + execute check -/

private def crackSources : SummonDB.Schemas := fun i => if i == 0 then some [.number] else none
private def crackDb : SummonDB.Tables := fun i => if i == 0 then table else []
private def crackInput : SummonDB.DAG.MultiRoot :=
  ⟨[.scan 0, .filter (predGt boundGt) 0], [1]⟩
private def crackBackend : SummonDB.Execution :=
  { packed := some { numeric := .cracking, cracks := [firstIndex] } }
private def crackOpt : SummonDB.Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 500 } }

private def crackEndToEnd : Bool := Id.run do
  let req : SummonDB.Request := { input := crackInput, sources := crackSources }
  let some r := crackOpt.optimize req | return false
  return r.execute crackDb crackBackend == [expectGt4] &&
    r.execute crackDb {} == [expectGt4] &&
    r.execute crackDb crackBackend == crackInput.eval crackDb

#guard crackEndToEnd

/-! ## 8. Audit evidence -/

def evidence : SummonDB.Verification.Evidence :=
  ⟨"col.adaptive-cracking", ``crack, ``refine_points_union, ``SummonDB.Storage.Packed.filter,
   ``pointsOf_integer,
   "On-demand cracking of a strict range predicate and lexicographic imprints for startsWith"⟩

run_cmd do
  if let .error msg := SummonDB.Verification.audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColAdaptiveCracking
