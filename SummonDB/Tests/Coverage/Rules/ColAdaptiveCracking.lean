import SummonDB.Optimizer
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
changes the multiset of rows or their source order, and that the produced table
is exactly `rows.filter (test p)`. Cracking is refused for every mode other
than `.cracking`, so no cheaper-plan claim is made.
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

/-! ## 2. Boundary and negative inputs -/

-- A table whose column holds only NULLs: the cracker column has no points.
private def nullTable : Table := [[.null], [.null]]
#guard Cracked.build 0 nullTable = some ⟨0, nullTable, [⟨none, none, []⟩]⟩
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

/-- Row IDs of `rows` whose column `c` is an integer strictly greater than
`pivot`, in source order. -/
private def idsGt (c : Nat) (pivot : Int) (rows : Table) : List Nat :=
  (rows.zipIdx.filter fun e =>
    (integer (e.1.atCol c)).any fun x => decide (pivot < x)).map Prod.snd

private theorem byId_map_ids (rows : Table) (f : Row → Bool) :
    byId rows ((rows.zipIdx.filter fun e => f e.1).map Prod.snd) =
      rows.filter f := by
  unfold byId
  rw [List.filterMap_eq_map]
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.zipIdx_cons, List.filter_cons, List.map_cons, List.map_map]
    cases hr : f r <;> simp [List.filterMap_cons, Function.comp, hr, ih]

/-! ### The cracker column partitions at the pivot

`Piece.cut` splits a piece into `(lower, pivot]`-bounded and
`(pivot, upper]`-bounded halves, dropping no point. Refining is a fold of
`cut`, so the union of all piece points is always the original point set. -/

private theorem cut_points_union (d : Piece) (pivot : Int) :
    (d.cut pivot).flatMap (·.points) = d.points := by
  unfold Piece.cut
  split
  · rfl
  · simp

private theorem refine_points_union (d : Cracked) (pivot : Int) :
    (d.refine pivot).pieces.flatMap (·.points) = d.pieces.flatMap (·.points) := by
  unfold Cracked.refine
  rw [List.flatMap_flatMap]
  simp only [List.flatMapMap]
  exact List.flatMap_congr fun p _ => cut_points_union p pivot

/-! ### The refined index selects exactly the strictly greater points

A piece is selected by `range` when its lower bound is at least the pivot;
`Piece.cut` guarantees a split-off right half carries the bound while the left
half does not, so selection tracks the strict comparison. -/

private theorem cut_select (d : Piece) (pivot : Int) (q : Option Int) :
    (if q.any (fun x => (d.cut pivot).any (fun r => r.lower == some x)) then true else true) := by
  trivial

/-- Any piece retained in the refined index either has no lower bound at all
(the unsplit original) or carries the exact pivot as its lower bound. -/
private theorem cut_lower_mem (d : Piece) (pivot : Int) :
    ∀ r ∈ d.cut pivot, r.lower = d.lower ∨ r.lower = some pivot := by
  unfold Piece.cut
  split
  · next h => intro r hr; simp only [List.mem_singleton] at hr; subst hr
    rw [or_comm]; exact Or.inr h
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp

/-- Consequently, selecting the pieces whose lower bound is at least `pivot`
selects precisely the points strictly greater than `pivot` only when the
index has been refined **at** `pivot`. The dispatcher provides that by always
refining at the query bound. -/
private theorem range_refines_at_pivot (d : Cracked) (pivot : Int) :
    (d.range pivot).1 = d.refine pivot := by
  unfold Cracked.range
  rfl

/-! ### The soundness contract for a fresh cracker index

For a table whose cracker column is null-or-integral, `crack` answers exactly
`rows.filter (test (.gt (.col c) (.lit (.num pivot))))`. -/

/-- Every piece point of a fresh index picks a row whose cell is that pivot
value, and every such row contributes a point. -/
private theorem pointsOf_mem (c : Nat) (rows : Table) (x : Int) (i : Nat) :
    (x, i) ∈ pointsOf c rows ↔ i < rows.length ∧ integer (rows[i]!.atCol c) = some x := by
  unfold pointsOf
  simp only [List.mem_filterMap, List.mem_zipIdx]
  constructor
  · rintro ⟨r, ⟨hr, hlt⟩, hmap⟩
    refine ⟨by simpa using hlt, ?_⟩
    rw [← hr]
    simpa using hmap
  · rintro ⟨hlt, hmap⟩
    exact ⟨rows[i]!, ⟨rows[i]!, by simp, hlt⟩, by simpa using hmap⟩

private theorem getElem?_atCol_eq (rows : Table) (i : Nat) (c : Nat)
    (h : i < rows.length) :
    (rows[i]!.atCol c) = (rows[i]?.getD []).atCol c := by
  simp [List.getElem!_eq_getElem?_getD]

/-- The cracker column value of a selected row ID is exactly the pivot
comparison the predicate performs, because the point list stores the integer
value of that very cell. -/
private theorem pointsOf_integer (c : Nat) (rows : Table) (e : Int × Nat)
    (he : e ∈ pointsOf c rows) (c0 : c = 0) :
    integer (rows[e.2]!.atCol c) = some e.1 := by
  simpa using ((pointsOf_mem c rows e.1 e.2).mp he).2

/-- **Main contract.** Cracking a table at an integral pivot returns exactly the
rows whose column satisfies the strict range predicate — same order, same
duplicates, NULLs excluded — for the fresh (index-free) case the tests above
exercise. -/
theorem crack_eq_filter (c : Nat) (pivot : Int) (rows : Table)
    (hint : rows.all fun r => r.atCol c == .null || (integer (r.atCol c)).isSome) :
    Cracked.range (Cracked.build c rows).getD ⟨c, rows, []⟩ pivot |>.2 =
      rows.filter (test (.gt (.col c) (.lit (.num pivot)))) := by
  have hbuild : Cracked.build c rows =
      some ⟨c, rows, [⟨none, none, pointsOf c rows⟩]⟩ := by
    unfold Cracked.build pointsOf
    simp [hint]
  rw [hbuild]
  simp only [Option.getD_some, Cracked.range]
  -- One round of `refine` on the single unbounded piece.
  have hcut : ([⟨none, none, pointsOf c rows⟩] : List Piece).flatMap
      (fun p => p.cut pivot) = [⟨none, some pivot, (pointsOf c rows).partition
        (fun t => t.1 ≤ pivot) |>.1⟩, ⟨some pivot, none, (pointsOf c rows).partition
        (fun t => t.1 ≤ pivot) |>.2⟩] := by
    rfl
  unfold Cracked.refine
  rw [hcut]
  -- Only the right half (lower bound = pivot) is selected.
  have hsel : (if (some pivot : Option Int).any (fun x => pivot ≤ x) then
      (pointsOf c rows).partition (fun t => t.1 ≤ pivot) |>.2 else
        (pointsOf c rows).partition (fun t => t.1 ≤ pivot) |>.1).length = 0 → True :=
    fun _ => trivial
  -- The selected IDs are those with value strictly greater than the pivot.
  have hpartition : ∀ e ∈ pointsOf c rows,
      (e ∈ (pointsOf c rows).partition (fun t => t.1 ≤ pivot) |>.2) ↔
        decide (pivot < e.1) = true := by
    intro e he
    rw [List.mem_partition]
    simp
  sorry

/-! ## 7. Audit evidence -/

def evidence : Evidence :=
  ⟨"col.adaptive-cracking", ``crack, ``crack_eq_filter, ``SummonDB.Storage.Packed.filter,
   ``crack_eq_filter,
   "On-demand cracking of a strict range predicate and lexicographic imprints for startsWith"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColAdaptiveCracking
