import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Nodup
import SummonDB.Metadata.Constraints.Catalog
import SummonDB.Metadata.Schema.Soundness
import SummonDB.Metadata.Width
import SummonDB.Semantics.Refinement.Aggregates
import SummonDB.Semantics.Refinement
import SummonDB.DAG.BagReplacement
import SummonDB.DAG.Compaction.Roots
import SummonDB.DAG.Equivalence.Outputs

/-!
# General Left-Join Count-Histogram Factorization

Proves the general bag-equivalence law for count histograms over a left outer join
`L ⟕_{kL = kR} R` when:
- `L` has a strict primary key on column `kL` (`StrictKey L [kL]`),
- `R` satisfies a foreign-key constraint `kR → kL` into `L`
  (`∀ r ∈ R, Row.atCol r kR ≠ .null → ∃ l ∈ L, Row.atCol l kL = Row.atCol r kR`), and
- the counted right column `rCol` is non-null on `R` (`NonNullOn R rCol`).

Under these hypotheses, the two-level aggregation
- `inner := GROUP BY kL : COUNT(rCol)` over `L ⟕_{kL = kR} R`,
- `outer := GROUP BY count : COUNT(*)` over `inner`

is bag-equivalent (`BagEq`) to computing `matchedGroups := GROUP BY kR : COUNT(rCol)` directly
on `R` (filtered to `kR IS NOT NULL` if `kR` may be nullable, or directly on `R` when
`NonNullOn R kR`), computing `matchedHist := GROUP BY count : COUNT(*)` over `matchedGroups`,
and appending the zero-count bucket `[0, |L| - |matchedGroups|]` whenever
`|L| - |matchedGroups| > 0`.

Also exports the certified conditional `DAG` rewrite `factorLeftJoinHistogram`, explicitly gated
on opt-in certified exact row counts (`useExactCounts = true` with `ExactRowCounts` or
`TableConstraints.bounds` exact bounds, and optional dynamic `COUNT(*)` fallback on `L`),
never consulting approximate cardinality estimates (`Stats.rows`).
-/

namespace SummonDB.Factorization.LeftJoinHistogram

open SummonDB SummonDB.DAG

/-! ## 1. Foreign-Key & Certified Exact-Count Catalog Specifications -/

/-- Table-level foreign key constraint: every non-null key value in `child.childCol`
exists in `parent.parentCol`. -/
def ForeignKeyOn (child : Table) (childCol : Nat) (parent : Table) (parentCol : Nat) : Prop :=
  ∀ r ∈ child, Row.atCol r childCol ≠ .null →
    ∃ l ∈ parent, Row.atCol l parentCol = Row.atCol r childCol

theorem ForeignKeyOn.of_subset {child₁ child₂ parent : Table} {cCol pCol : Nat}
    (hsub : ∀ r ∈ child₁, r ∈ child₂) (hfk : ForeignKeyOn child₂ cCol parent pCol) :
    ForeignKeyOn child₁ cCol parent pCol :=
  fun r hr hnn => hfk r (hsub r hr) hnn

/-- Declared foreign-key constraint `childTable.childCol → parentTable.parentCol`. -/
structure ForeignKeySpec where
  childTable : String
  childCol : Nat
  parentTable : String
  parentCol : Nat
  deriving Repr, DecidableEq

/-- Supplied catalog of declared foreign keys, strictly separated from unconditional
derivations and approximate statistics. -/
structure ForeignKeys where
  specs : List ForeignKeySpec := []
  deriving Repr, DecidableEq

namespace ForeignKeys

/-- Empty foreign-key catalog: valid unconditionally for every database `db`. -/
def none : ForeignKeys := {}

/-- Database validity predicate certifying that `db` satisfies every declared foreign key. -/
def holds (fks : ForeignKeys) (db : DB) : Prop :=
  ∀ fk ∈ fks.specs, ForeignKeyOn (db fk.childTable) fk.childCol (db fk.parentTable) fk.parentCol

theorem holds_none (db : DB) : ForeignKeys.none.holds db := by
  intro _ h; cases h

/-- Decidable lookup for a declared foreign key `childTable.childCol → parentTable.parentCol`. -/
def hasFK (fks : ForeignKeys) (childTable : String) (childCol : Nat)
    (parentTable : String) (parentCol : Nat) : Bool :=
  fks.specs.any fun fk =>
    fk.childTable == childTable && fk.childCol == childCol &&
    fk.parentTable == parentTable && fk.parentCol == parentCol

theorem hasFK_sound {fks : ForeignKeys} {db : DB} (hdb : fks.holds db)
    {childTable parentTable : String} {childCol parentCol : Nat}
    (h : fks.hasFK childTable childCol parentTable parentCol = true) :
    ForeignKeyOn (db childTable) childCol (db parentTable) parentCol := by
  unfold hasFK at h
  rcases List.any_eq_true.mp h with ⟨fk, hmem, hmatch⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hc, hcc⟩, hp⟩, hpc⟩
  subst hc; subst hcc; subst hp; subst hpc
  exact hdb fk hmem

end ForeignKeys

/-- Certified exact base-table row counts (e.g., from an Iceberg snapshot manifest when no
delete files are active). Never populated from approximate `Stats.rows`. -/
structure ExactRowCounts where
  rowCount : String → Option Nat := fun _ => none

namespace ExactRowCounts

/-- Empty exact-count map: valid unconditionally for every database `db`. -/
def none : ExactRowCounts := {}

/-- Build `ExactRowCounts` from an association list of `(tableName, exactRowCount)`. -/
def ofList (xs : List (String × Nat)) : ExactRowCounts where
  rowCount name := xs.lookup name

/-- Database validity predicate certifying that every supplied exact row count matches `db`. -/
def holds (ec : ExactRowCounts) (db : DB) : Prop :=
  ∀ name n, ec.rowCount name = some n → (db name).length = n

theorem holds_none (db : DB) : ExactRowCounts.none.holds db := by
  intro _ _ h; cases h

end ExactRowCounts

/-- Check whether `TableConstraints` certifies a strict single-column primary/unique key
`StrictKey (db name) [col]` via `usableKey`. -/
def hasStrictPK (cs : TableConstraints) (name : String) (col : Nat) : Bool :=
  (cs.keys name).any fun ck =>
    ck.cols == [col] && usableKey (cs.nonNull name) [col] ck.nullsNotDistinct

theorem hasStrictPK_sound {cs : TableConstraints} {db : DB} (hcs : cs.holds db)
    {name : String} {col : Nat} (h : hasStrictPK cs name col = true) :
    StrictKey (db name) [col] := by
  unfold hasStrictPK at h
  rcases List.any_eq_true.mp h with ⟨ck, hmem, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨hcols, hu⟩ := hcond
  have hkv : KeyValid (db name) [col] ck.nullsNotDistinct := by
    rw [← hcols]
    exact hcs.2.2.1 name ck hmem
  exact usableKey_sound (fun c hc => hcs.2.1 name c hc) hkv hu

/-! ## 2. Grouping Specifications and Semantic Building Blocks -/

/-- Inner per-key count grouping: `GROUP BY kL : COUNT(rColShifted)`. -/
def innerCountGrouping (kL rColShifted : Nat) : Grouping :=
  { keys := [.col kL], calls := [{ fn := .countExpr (.col rColShifted) }] }

/-- Outer count-histogram grouping: `GROUP BY col_1 : COUNT(*)`. -/
def outerHistogramGrouping : Grouping :=
  { keys := [.col 1], calls := [{ fn := .count }] }

/-- Right-only matched-group count grouping: `GROUP BY kR : COUNT(rCol)`. -/
def matchedCountGrouping (kR rCol : Nat) : Grouping :=
  { keys := [.col kR], calls := [{ fn := .countExpr (.col rCol) }] }

private def hitsOf (lw kL kR : Nat) (R : Table) (l : Row) : Table :=
  R.filter fun r => test (.eq (.col kL) (.col (lw + kR))) (l ++ r)

private theorem cell_sqlEq_comm (a b : Cell) : a.sqlEq b = b.sqlEq a := by
  unfold Cell.sqlEq
  by_cases ha : a = .null
  · subst ha; by_cases hb : b = .null <;> simp [hb]
  · by_cases hb : b = .null
    · subst hb; simp [ha]
    · simp only [ha, hb, false_or, ↓reduceIte, beq_iff_eq]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]

theorem test_eq_comm (a b : Expr) (r : Row) :
    test (.eq a b) r = test (.eq b a) r := by
  simp [test, Pred.eval, cell_sqlEq_comm]

theorem joinRows_left_eq_comm (rw : Nat) (a b : Expr) (L R : Table) :
    joinRows (.left rw) (.eq a b) L R = joinRows (.left rw) (.eq b a) L R := by
  simp only [joinRows, limitRows]
  apply List.flatMap_congr
  intro l _
  congr 1
  apply List.filter_congr
  intro r _
  exact test_eq_comm a b (l ++ r)

private theorem row_atCol_append_left {a b : Row} {c : Nat} (h : c < a.length) :
    Row.atCol (a ++ b) c = Row.atCol a c := by
  simp [Row.atCol, List.getElem?_append_left h]

private theorem row_atCol_append_right {a b : Row} {lw c : Nat} (ha : a.length = lw) :
    Row.atCol (a ++ b) (lw + c) = Row.atCol b c := by
  subst ha
  simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right a.length c)]

private theorem row_atCol_append_replicate_null {a : Row} {lw rw c : Nat} (ha : a.length = lw) :
    Row.atCol (a ++ List.replicate rw .null) (lw + c) = .null := by
  rw [row_atCol_append_right ha, Row.atCol]
  by_cases h : c < rw
  · simp [List.getElem?_replicate, h]
  · have hge : (List.replicate rw (Cell.null : Cell)).length ≤ c := by
      simp only [List.length_replicate]; omega
    simp [List.getElem?_eq_none hge]

private theorem test_join_eq_iff {l r : Row} {lw kL kR : Nat}
    (hl : l.length = lw) (hkL : kL < lw) :
    test (.eq (.col kL) (.col (lw + kR))) (l ++ r) = true ↔
      Row.atCol l kL ≠ .null ∧ Row.atCol l kL = Row.atCol r kR := by
  have h1 : Row.atCol (l ++ r) kL = Row.atCol l kL :=
    row_atCol_append_left (hl.symm ▸ hkL)
  have h2 : Row.atCol (l ++ r) (lw + kR) = Row.atCol r kR :=
    row_atCol_append_right hl
  have hspec := Pred.eq_spec (l ++ r) (.col kL) (.col (lw + kR))
  simp only [Expr.eval, h1, h2] at hspec
  constructor
  · intro ht
    cases hv : (Pred.eq (.col kL) (.col (lw + kR))).eval (l ++ r) with
    | none => simp [test, hv, Truth.accept] at ht
    | some b =>
      cases b with
      | false => simp [test, hv, Truth.accept] at ht
      | true => exact hspec.mp hv
  · intro h
    simp [test, hspec.mpr h, Truth.accept]

private theorem singleKey_grouping_run (keyCol : Nat) (call : AggCall) (t : Table) :
    ({ keys := [.col keyCol], calls := [call] } : Grouping).run t =
      ((t.map fun r => [Row.atCol r keyCol]).eraseDups).map fun k =>
        k ++ [call.run (t.filter fun r => [Row.atCol r keyCol] == k)] := by
  simp [Grouping.run, project, Expr.eval]

private theorem countExpr_agg_run (e : Expr) (t : Table) :
    ({ fn := .countExpr e } : AggCall).run t =
      Cell.num ((t.filter fun r => e.eval r != .null).length : ℚ) := by
  simp [AggCall.run, orderRows, test, Pred.eval, Truth.accept, Aggregate.eval, SummonDB.count,
    present]

private theorem count_agg_run (t : Table) :
    ({ fn := .count } : AggCall).run t = Cell.num (t.length : ℚ) := by
  simp [AggCall.run, orderRows, test, Pred.eval, Truth.accept, Aggregate.eval, SummonDB.count]

private theorem mem_extend_left {l row : Row} {rw : Nat} {hs : Table}
    (h : row ∈ extend l (some rw) hs) :
    (hs = [] ∧ row = l ++ List.replicate rw .null) ∨ (∃ r ∈ hs, row = l ++ r) := by
  cases hs with
  | nil =>
    simp only [extend, List.mem_singleton] at h
    exact Or.inl ⟨rfl, h⟩
  | cons b bs =>
    simp only [extend, List.mem_map] at h
    rcases h with ⟨r, hr, rfl⟩
    exact Or.inr ⟨r, hr, rfl⟩

private theorem extend_left_nonempty (l : Row) (rw : Nat) (hs : Table) :
    ∃ row, row ∈ extend l (some rw) hs := by
  cases hs with
  | nil => exact ⟨l ++ List.replicate rw .null, by simp [extend]⟩
  | cons b bs => exact ⟨l ++ b, by simp [extend]⟩

private theorem extend_left_atCol_left {l row : Row} {lw rw kL : Nat} {hs : Table}
    (hl : l.length = lw) (hkL : kL < lw) (h : row ∈ extend l (some rw) hs) :
    Row.atCol row kL = Row.atCol l kL := by
  rcases mem_extend_left h with ⟨_, rfl⟩ | ⟨r, _, rfl⟩
  · exact row_atCol_append_left (hl.symm ▸ hkL)
  · exact row_atCol_append_left (hl.symm ▸ hkL)

private theorem joined_filter_key_eq {L R : Table} {lw rw kL kR : Nat}
    (hLlen : ∀ l ∈ L, l.length = lw) (hkL : kL < lw) (hPK : StrictKey L [kL])
    {l : Row} (hl : l ∈ L) :
    (joinRows (.left rw) (.eq (.col kL) (.col (lw + kR))) L R).filter
      (fun row => [Row.atCol row kL] == [Row.atCol l kL]) =
    extend l (some rw) (hitsOf lw kL kR R l) := by
  have hgo : ∀ (xs : Table), (∀ x ∈ xs, x.length = lw) → StrictKey xs [kL] →
      (l ∈ xs →
        (xs.flatMap fun x => extend x (some rw) (hitsOf lw kL kR R x)).filter
          (fun row => [Row.atCol row kL] == [Row.atCol l kL]) =
        extend l (some rw) (hitsOf lw kL kR R l)) ∧
      (l ∉ xs → (∀ x ∈ xs, Row.atCol x kL ≠ Row.atCol l kL) →
        (xs.flatMap fun x => extend x (some rw) (hitsOf lw kL kR R x)).filter
          (fun row => [Row.atCol row kL] == [Row.atCol l kL]) = []) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _
      exact ⟨(fun h => nomatch h), (fun _ _ => rfl)⟩
    | cons x rest ih =>
      intro hlen hsk
      rw [StrictKey, List.map_cons, List.nodup_cons] at hsk
      have hxlen : x.length = lw := hlen x (List.mem_cons_self ..)
      have hrlen : ∀ y ∈ rest, y.length = lw := fun y hy => hlen y (List.mem_cons_of_mem x hy)
      obtain ⟨ih_in, ih_out⟩ := ih hrlen hsk.2
      have hne_rest : ∀ y ∈ rest, Row.atCol y kL ≠ Row.atCol x kL := by
        intro y hy heq
        exact hsk.1 (List.mem_map.mpr ⟨y, hy, by simp [heq]⟩)
      constructor
      · intro hmem
        simp only [List.flatMap_cons, List.filter_append]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · have hkeep : (extend l (some rw) (hitsOf lw kL kR R l)).filter
              (fun row => [Row.atCol row kL] == [Row.atCol l kL]) =
              extend l (some rw) (hitsOf lw kL kR R l) := by
            apply List.filter_eq_self.mpr
            intro row hrow
            simp [extend_left_atCol_left hxlen hkL hrow]
          have hnot : l ∉ rest := fun h => hne_rest l h rfl
          rw [hkeep, ih_out hnot hne_rest, List.append_nil]
        · have hxne : Row.atCol x kL ≠ Row.atCol l kL := Ne.symm (hne_rest l hrest)
          have hdrop : (extend x (some rw) (hitsOf lw kL kR R x)).filter
              (fun row => [Row.atCol row kL] == [Row.atCol l kL]) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro row hrow
            simp [extend_left_atCol_left hxlen hkL hrow, hxne]
          rw [hdrop, List.nil_append, ih_in hrest]
      · intro hnot hallne
        simp only [List.flatMap_cons, List.filter_append]
        have hxne : Row.atCol x kL ≠ Row.atCol l kL := hallne x (List.mem_cons_self ..)
        have hdrop : (extend x (some rw) (hitsOf lw kL kR R x)).filter
            (fun row => [Row.atCol row kL] == [Row.atCol l kL]) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro row hrow
          simp [extend_left_atCol_left hxlen hkL hrow, hxne]
        rw [hdrop, List.nil_append]
        exact ih_out (fun h => hnot (List.mem_cons_of_mem x h))
          (fun y hy => hallne y (List.mem_cons_of_mem x hy))
  simpa [joinRows, limitRows, hitsOf] using (hgo L hLlen hPK).1 hl

private theorem extend_countExpr_eq {R : Table} {lw rw kL kR rCol : Nat}
    (hRCol : NonNullOn R rCol) {l : Row} (hl : l.length = lw) :
    ((extend l (some rw) (hitsOf lw kL kR R l)).filter
      fun row => Row.atCol row (lw + rCol) != .null).length =
    (hitsOf lw kL kR R l).length := by
  cases hh : hitsOf lw kL kR R l with
  | nil =>
    simp only [extend, List.filter_cons, List.filter_nil,
      row_atCol_append_replicate_null hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.length_nil]
  | cons b bs =>
    simp only [extend]
    have hkeep : ((b :: bs).map (l ++ ·)).filter (fun row => Row.atCol row (lw + rCol) != .null) =
        (b :: bs).map (l ++ ·) := by
      apply List.filter_eq_self.mpr
      intro row hrow
      rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
      have hrR : r ∈ R := by
        have hr' : r ∈ hitsOf lw kL kR R l := hh ▸ hr
        exact (List.mem_filter.mp hr').1
      rw [row_atCol_append_right hl]
      simp [bne_iff_ne, hRCol r hrR]
    rw [hkeep, List.length_map]

/-- Step 1: Under `StrictKey L [kL]` and `NonNullOn R rCol`, the inner grouped table over
`L ⟕_{kL = kR} R` is bag-equivalent to mapping each `l ∈ L` to `[l[kL], |hits(l)|]`. -/
private theorem innerCountGrouping_run_bagEq {L R : Table} {lw rw kL kR rCol : Nat}
    (hLlen : ∀ l ∈ L, l.length = lw) (hkL : kL < lw)
    (hPK : StrictKey L [kL]) (hRCol : NonNullOn R rCol) :
    BagEq ((innerCountGrouping kL (lw + rCol)).run
            (joinRows (.left rw) (.eq (.col kL) (.col (lw + kR))) L R))
          (L.map fun l => [Row.atCol l kL, Cell.num ((hitsOf lw kL kR R l).length : ℚ)]) := by
  set joined := joinRows (.left rw) (.eq (.col kL) (.col (lw + kR))) L R
  rw [innerCountGrouping, singleKey_grouping_run]
  have hkeys_perm : ((joined.map fun r => [Row.atCol r kL]).eraseDups).Perm
      (L.map fun l => [Row.atCol l kL]) := by
    apply (List.perm_ext_iff_of_nodup (SetEq.nodup_eraseDups _) hPK).mpr
    intro k
    rw [SetEq.mem_eraseDups, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨row, hrow, rfl⟩
      simp only [joined, joinRows, limitRows, List.mem_flatMap] at hrow
      rcases hrow with ⟨l, hl, hmem⟩
      exact ⟨l, hl, (extend_left_atCol_left (hLlen l hl) hkL hmem).symm ▸ rfl⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨row, hrow⟩ := extend_left_nonempty l rw (hitsOf lw kL kR R l)
      refine ⟨row, ?_, ?_⟩
      · simp only [joined, joinRows, limitRows, List.mem_flatMap]
        exact ⟨l, hl, hrow⟩
      · simp [extend_left_atCol_left (hLlen l hl) hkL hrow]
  have hstep1 := hkeys_perm.map fun k =>
    k ++ [({ fn := .countExpr (.col (lw + rCol)) } : AggCall).run
      (joined.filter fun r => [Row.atCol r kL] == k)]
  refine BagEq.trans hstep1 ?_
  rw [List.map_map]
  have heq : (L.map ((fun k =>
        k ++ [({ fn := .countExpr (.col (lw + rCol)) } : AggCall).run
          (joined.filter fun r => [Row.atCol r kL] == k)]) ∘
      fun l => [Row.atCol l kL])) =
      L.map fun l => [Row.atCol l kL, Cell.num ((hitsOf lw kL kR R l).length : ℚ)] := by
    apply List.map_congr_left
    intro l hl
    have hfilt : joined.filter (fun row => [Row.atCol row kL] == [Row.atCol l kL]) =
        extend l (some rw) (hitsOf lw kL kR R l) :=
      joined_filter_key_eq hLlen hkL hPK hl
    simp only [Function.comp_def, List.cons_append, List.nil_append, hfilt, countExpr_agg_run,
      Expr.eval, extend_countExpr_eq hRCol (hLlen l hl)]
  rw [heq]
  exact BagEq.refl _

/-- Step 2a: Exact form of `matchedCountGrouping` on any subset `R'` where `rCol` is non-null. -/
private theorem matchedCountGrouping_run_eq {R' : Table} {kR rCol : Nat}
    (hRCol : NonNullOn R' rCol) :
    (matchedCountGrouping kR rCol).run R' =
      ((R'.map fun r => [Row.atCol r kR]).eraseDups).map fun k =>
        k ++ [Cell.num ((R'.filter fun r => [Row.atCol r kR] == k).length : ℚ)] := by
  rw [matchedCountGrouping, singleKey_grouping_run]
  apply List.map_congr_left
  intro k _
  rw [countExpr_agg_run]
  have hkeep : (R'.filter fun r => [Row.atCol r kR] == k).filter
      (fun r => (Expr.col rCol).eval r != .null) =
      R'.filter fun r => [Row.atCol r kR] == k := by
    apply List.filter_eq_self.mpr
    intro r hr
    have hr' : r ∈ R' := (List.mem_filter.mp hr).1
    simp [Expr.eval, bne_iff_ne, hRCol r hr']
  rw [hkeep]

private theorem hitsOf_eq_filter_Rnn {lw kL kR : Nat} {R : Table} {l : Row}
    (hl : l.length = lw) (hkL : kL < lw) (hnn : Row.atCol l kL ≠ .null) :
    hitsOf lw kL kR R l =
      (R.filter fun r => Row.atCol r kR != .null).filter
        (fun r => [Row.atCol r kR] == [Row.atCol l kL]) := by
  rw [hitsOf, List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases heq : Row.atCol l kL = Row.atCol r kR
  · have hrnn : Row.atCol r kR ≠ .null := heq ▸ hnn
    have ht : test (.eq (.col kL) (.col (lw + kR))) (l ++ r) = true :=
      (test_join_eq_iff hl hkL).mpr ⟨hnn, heq⟩
    simp [ht, heq.symm, bne_iff_ne, hrnn, hnn]
  · have hf : test (.eq (.col kL) (.col (lw + kR))) (l ++ r) = false := by
      cases h : test (.eq (.col kL) (.col (lw + kR))) (l ++ r)
      · rfl
      · exact False.elim (heq ((test_join_eq_iff hl hkL).mp h).2)
    have hne : Row.atCol r kR ≠ Row.atCol l kL := Ne.symm heq
    simp [hf, hne]

/-- Step 2b: The matched left rows correspond 1-to-1 with `matchedGroups` on `R_nn`,
preserving per-key counts and hence both `BagEq` and cardinality. -/
private theorem matchedLeft_bagEq_matchedGroups {L R : Table} {lw kL kR rCol : Nat}
    (hLlen : ∀ l ∈ L, l.length = lw) (hkL : kL < lw)
    (hPK : StrictKey L [kL]) (hFK : ForeignKeyOn R kR L kL) (hRCol : NonNullOn R rCol) :
    let R_nn := R.filter fun r => Row.atCol r kR != .null
    let L_matched := L.filter fun l => !(hitsOf lw kL kR R l).isEmpty
    let matchedGroups := (matchedCountGrouping kR rCol).run R_nn
    BagEq (L_matched.map fun l => [Row.atCol l kL, Cell.num ((hitsOf lw kL kR R l).length : ℚ)])
          matchedGroups := by
  intro R_nn L_matched matchedGroups
  have hRnnCol : NonNullOn R_nn rCol := fun r hr => hRCol r (List.mem_filter.mp hr).1
  have hmg : matchedGroups =
      ((R_nn.map fun r => [Row.atCol r kR]).eraseDups).map fun k =>
        k ++ [Cell.num ((R_nn.filter fun r => [Row.atCol r kR] == k).length : ℚ)] :=
    matchedCountGrouping_run_eq hRnnCol
  have hL_nodup : (L_matched.map fun l => [Row.atCol l kL]).Nodup := hPK.filter _
  have hkeys_perm : (L_matched.map fun l => [Row.atCol l kL]).Perm
      ((R_nn.map fun r => [Row.atCol r kR]).eraseDups) := by
    apply (List.perm_ext_iff_of_nodup hL_nodup (SetEq.nodup_eraseDups _)).mpr
    intro k
    rw [SetEq.mem_eraseDups, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rcases List.mem_filter.mp hl with ⟨hlL, hne⟩
      cases hh : hitsOf lw kL kR R l with
      | nil => simp [hh] at hne
      | cons r rs =>
        have hr_hit : r ∈ hitsOf lw kL kR R l := by rw [hh]; exact List.mem_cons_self ..
        rcases List.mem_filter.mp hr_hit with ⟨hrR, htest⟩
        obtain ⟨hl_nn, hkeq⟩ := (test_join_eq_iff (hLlen l hlL) hkL).mp htest
        have hr_nn : Row.atCol r kR ≠ .null := hkeq ▸ hl_nn
        refine ⟨r, List.mem_filter.mpr ⟨hrR, by simp [bne_iff_ne, hr_nn]⟩, ?_⟩
        simp [hkeq]
    · rintro ⟨r, hr, rfl⟩
      rcases List.mem_filter.mp hr with ⟨hrR, hrnn_b⟩
      have hrnn : Row.atCol r kR ≠ .null := by simpa [bne_iff_ne] using hrnn_b
      obtain ⟨l, hlL, hkeq⟩ := hFK r hrR hrnn
      have htest : test (.eq (.col kL) (.col (lw + kR))) (l ++ r) = true :=
        (test_join_eq_iff (hLlen l hlL) hkL).mpr ⟨hkeq ▸ hrnn, hkeq⟩
      have hr_in : r ∈ hitsOf lw kL kR R l := List.mem_filter.mpr ⟨hrR, htest⟩
      have hne : (!(hitsOf lw kL kR R l).isEmpty) = true := by
        cases hh : hitsOf lw kL kR R l with
        | nil => rw [hh] at hr_in; cases hr_in
        | cons _ _ => rfl
      exact ⟨l, List.mem_filter.mpr ⟨hlL, hne⟩, by simp [hkeq]⟩
  have hleft_eq :
      L_matched.map (fun l => [Row.atCol l kL, Cell.num ((hitsOf lw kL kR R l).length : ℚ)]) =
      (L_matched.map fun l => [Row.atCol l kL]).map fun k =>
        k ++ [Cell.num ((R_nn.filter fun r => [Row.atCol r kR] == k).length : ℚ)] := by
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    rcases List.mem_filter.mp hl with ⟨hlL, hne⟩
    have hl_nn : Row.atCol l kL ≠ .null := by
      cases hh : hitsOf lw kL kR R l with
      | nil => simp [hh] at hne
      | cons r _ =>
        have hr_hit : r ∈ hitsOf lw kL kR R l := by rw [hh]; exact List.mem_cons_self ..
        exact ((test_join_eq_iff (hLlen l hlL) hkL).mp (List.mem_filter.mp hr_hit).2).1
    have hh_eq : hitsOf lw kL kR R l =
        R_nn.filter fun r => [Row.atCol r kR] == [Row.atCol l kL] :=
      hitsOf_eq_filter_Rnn (hLlen l hlL) hkL hl_nn
    simp only [Function.comp_def, List.cons_append, List.nil_append, hh_eq]
  rw [hleft_eq, hmg]
  exact hkeys_perm.map _

/-- Step 2c: Every row in `matchedGroups` has positive count (so column 1 is never `0`). -/
private theorem matchedGroups_col1_ne_zero {R' : Table} {kR rCol : Nat}
    (hRCol : NonNullOn R' rCol) {row : Row}
    (hrow : row ∈ (matchedCountGrouping kR rCol).run R') :
    Row.atCol row 1 ≠ Cell.num 0 := by
  rw [matchedCountGrouping_run_eq hRCol] at hrow
  rcases List.mem_map.mp hrow with ⟨k, hk, rfl⟩
  have hk_mem : k ∈ R'.map fun r => [Row.atCol r kR] := SetEq.mem_eraseDups.mp hk
  rcases List.mem_map.mp hk_mem with ⟨r, hr, rfl⟩
  have hr_in : r ∈ R'.filter fun x => [Row.atCol x kR] == [Row.atCol r kR] :=
    List.mem_filter.mpr ⟨hr, by simp⟩
  have hpos : 0 < (R'.filter fun x => [Row.atCol x kR] == [Row.atCol r kR]).length :=
    List.length_pos_of_mem hr_in
  simp only [List.cons_append, List.nil_append, Row.atCol, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, Cell.num]
  intro heq
  have hq : ((R'.filter fun x => [Row.atCol x kR] == [Row.atCol r kR]).length : ℚ) = 0 := by
    injection heq with ha
    injection ha
  have hz : (R'.filter fun x => [Row.atCol x kR] == [Row.atCol r kR]).length = 0 := by
    exact_mod_cast hq
  omega

/-- Partitioning a list by a boolean predicate is a permutation (`BagEq`). -/
private theorem perm_filter_append_filter_not {α : Type} (p : α → Bool) (xs : List α) :
    xs.Perm (xs.filter p ++ xs.filter fun x => !p x) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x with
    | true =>
      simpa [List.cons_append] using ih.cons x
    | false =>
      exact List.Perm.trans (ih.cons x) List.perm_middle.symm

/-- Step 3: Appending rows whose column 1 is all `Cell.num 0` onto a table whose column 1 is
never `Cell.num 0` produces `matchedHist` (when empty) or `matchedHist ++ [[0, count]]`. -/
private theorem outerHistogram_append_zeroBucket_bagEq
    (matched unmatched : Table)
    (hpos : ∀ row ∈ matched, Row.atCol row 1 ≠ Cell.num 0)
    (hzero : ∀ row ∈ unmatched, Row.atCol row 1 = Cell.num 0) :
    BagEq (outerHistogramGrouping.run (matched ++ unmatched))
          (if unmatched.length == 0 then
            outerHistogramGrouping.run matched
          else
            outerHistogramGrouping.run matched ++
              [[Cell.num 0, Cell.num (unmatched.length : ℚ)]]) := by
  cases hun : unmatched with
  | nil =>
    simp [BagEq.refl]
  | cons u us =>
    have hne : (u :: us).length ≠ 0 := by simp
    simp only [beq_iff_eq, hne, ↓reduceIte]
    rw [outerHistogramGrouping, singleKey_grouping_run, singleKey_grouping_run]
    set km := (matched.map fun r => [Row.atCol r 1]).eraseDups
    set ka := ((matched ++ (u :: us)).map fun r => [Row.atCol r 1]).eraseDups
    have h0_notin : [Cell.num 0] ∉ km := by
      intro hmem
      rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hmem) with ⟨row, hrow, heq⟩
      exact hpos row hrow (by simpa using heq)
    have hnd_rhs : (km ++ [[Cell.num 0]]).Nodup := by
      rw [List.nodup_append]
      refine ⟨SetEq.nodup_eraseDups _, List.nodup_singleton _, ?_⟩
      intro a ha hb
      simp only [List.mem_singleton] at hb
      exact h0_notin (hb ▸ ha)
    have hkeys_perm : ka.Perm (km ++ [[Cell.num 0]]) := by
      apply (List.perm_ext_iff_of_nodup (SetEq.nodup_eraseDups _) hnd_rhs).mpr
      intro k
      rw [List.mem_append, List.mem_singleton, SetEq.mem_eraseDups, SetEq.mem_eraseDups,
        List.map_append, List.mem_append]
      constructor
      · intro h
        rcases h with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_map.mp h2 with ⟨r, hr, rfl⟩
          exact Or.inr (by simp [hzero r (hun ▸ hr)])
      · intro h
        rcases h with h1 | rfl
        · exact Or.inl h1
        · right
          exact List.mem_map.mpr ⟨u, List.mem_cons_self .., by simp [hzero u (hun ▸ List.mem_cons_self ..)]⟩
    have hstep := hkeys_perm.map fun k =>
      k ++ [({ fn := .count } : AggCall).run
        ((matched ++ (u :: us)).filter fun r => [Row.atCol r 1] == k)]
    refine BagEq.trans hstep ?_
    rw [List.map_append, List.map_singleton]
    have hleft :
        (km.map fun k =>
          k ++ [({ fn := .count } : AggCall).run
            ((matched ++ (u :: us)).filter fun r => [Row.atCol r 1] == k)]) =
        (km.map fun k =>
          k ++ [({ fn := .count } : AggCall).run
            (matched.filter fun r => [Row.atCol r 1] == k)]) := by
      apply List.map_congr_left
      intro k hk
      have hkne : k ≠ [Cell.num 0] := fun heq => h0_notin (heq ▸ hk)
      have hdrop : (u :: us).filter (fun r => [Row.atCol r 1] == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        have hr0 : Row.atCol r 1 = Cell.num 0 := hzero r (hun ▸ hr)
        simp [hr0, Ne.symm hkne]
      rw [List.filter_append, hdrop, List.append_nil]
    have hright :
        [Cell.num 0] ++ [({ fn := .count } : AggCall).run
          ((matched ++ (u :: us)).filter fun r => [Row.atCol r 1] == [Cell.num 0])] =
        [Cell.num 0, Cell.num ((u :: us).length : ℚ)] := by
      have hm_nil : matched.filter (fun r => [Row.atCol r 1] == [Cell.num 0]) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        simp [hpos r hr]
      have hu_all : (u :: us).filter (fun r => [Row.atCol r 1] == [Cell.num 0]) = u :: us := by
        apply List.filter_eq_self.mpr
        intro r hr
        simp [hzero r (hun ▸ hr)]
      rw [List.filter_append, hm_nil, hu_all, List.nil_append, count_agg_run]
      rfl
    rw [hleft, hright]
    exact BagEq.refl _

/-! ## 3. General Left-Join Count-Histogram Factorization Theorems -/

/-- The number of matched non-null FK groups in `R` never exceeds `|L|`. -/
theorem matchedGroups_nullableFK_length_le {L R : Table} {lw kL kR rCol : Nat}
    (hLlen : ∀ l ∈ L, l.length = lw) (hkL : kL < lw)
    (hPK : StrictKey L [kL]) (hFK : ForeignKeyOn R kR L kL) (hRCol : NonNullOn R rCol) :
    ((matchedCountGrouping kR rCol).run (R.filter fun r => Row.atCol r kR != .null)).length ≤
      L.length := by
  have hbag := matchedLeft_bagEq_matchedGroups (lw := lw) hLlen hkL hPK hFK hRCol
  have hlen := hbag.length_eq
  rw [List.length_map] at hlen
  rw [← hlen]
  exact List.length_filter_le _ L

/-- **General Left-Join Count-Histogram Factorization Theorem (Nullable-FK form)**.

Handles arbitrary nullable foreign keys `kR` on `R` by filtering `R_nn := R.filter (kR != .null)`
before grouping `R`. Never scans `L` for matching keys and never executes the `LEFT OUTER JOIN`. -/
theorem leftJoinHistogram_nullableFK_bagEq {L R : Table} {lw rw kL kR rCol : Nat}
    (hLlen : ∀ l ∈ L, l.length = lw) (hkL : kL < lw)
    (hPK : StrictKey L [kL]) (hFK : ForeignKeyOn R kR L kL) (hRCol : NonNullOn R rCol) :
    let inner := (innerCountGrouping kL (lw + rCol)).run
      (joinRows (.left rw) (.eq (.col kL) (.col (lw + kR))) L R)
    let outer := outerHistogramGrouping.run inner
    let R_nn := R.filter fun r => Row.atCol r kR != .null
    let matchedGroups := (matchedCountGrouping kR rCol).run R_nn
    let matchedHist := outerHistogramGrouping.run matchedGroups
    let unmatchedCount := L.length - matchedGroups.length
    let result :=
      if unmatchedCount == 0 then matchedHist
      else matchedHist ++ [[Cell.num 0, Cell.num (unmatchedCount : ℚ)]]
    BagEq outer result := by
  intro inner outer R_nn matchedGroups matchedHist unmatchedCount result
  set f : Row → Row := fun l => [Row.atCol l kL, Cell.num ((hitsOf lw kL kR R l).length : ℚ)]
  set L_matched := L.filter fun l => !(hitsOf lw kL kR R l).isEmpty
  set L_unmatched := L.filter fun l => !(!(hitsOf lw kL kR R l).isEmpty)
  have hpart : L.Perm (L_matched ++ L_unmatched) :=
    perm_filter_append_filter_not (fun l => !(hitsOf lw kL kR R l).isEmpty) L
  have hinner_perm : BagEq inner (matchedGroups ++ L_unmatched.map f) := by
    have h1 := innerCountGrouping_run_bagEq (rw := rw) (kR := kR) hLlen hkL hPK hRCol
    have h2 : BagEq (L.map f) (L_matched.map f ++ L_unmatched.map f) := by
      rw [← List.map_append]
      exact hpart.map f
    have h3 := matchedLeft_bagEq_matchedGroups (lw := lw) hLlen hkL hPK hFK hRCol
    exact BagEq.trans h1 (BagEq.trans h2 (BagEq.append h3 (BagEq.refl _)))
  have houter_perm : BagEq outer (outerHistogramGrouping.run (matchedGroups ++ L_unmatched.map f)) :=
    Grouping.run_bag_congr outerHistogramGrouping hinner_perm
  have hRnnCol : NonNullOn R_nn rCol := fun r hr => hRCol r (List.mem_filter.mp hr).1
  have hpos : ∀ row ∈ matchedGroups, Row.atCol row 1 ≠ Cell.num 0 :=
    fun row hrow => matchedGroups_col1_ne_zero hRnnCol hrow
  have hzero : ∀ row ∈ L_unmatched.map f, Row.atCol row 1 = Cell.num 0 := by
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨l, hl, rfl⟩
    have hemp : (hitsOf lw kL kR R l).isEmpty = true := by
      simpa using (List.mem_filter.mp hl).2
    have hnil : hitsOf lw kL kR R l = [] := List.isEmpty_iff.mp hemp
    simp [f, hnil, Row.atCol]
  have hsplit := outerHistogram_append_zeroBucket_bagEq matchedGroups (L_unmatched.map f) hpos hzero
  have hmlen : L_matched.length = matchedGroups.length := by
    have h3 := (matchedLeft_bagEq_matchedGroups (lw := lw) hLlen hkL hPK hFK hRCol).length_eq
    simpa [List.length_map] using h3
  have hulen : (L_unmatched.map f).length = unmatchedCount := by
    have htot : L.length = L_matched.length + L_unmatched.length := by
      simpa [List.length_append] using hpart.length_eq
    simp only [List.length_map, unmatchedCount]
    omega
  rw [hulen] at hsplit
  exact BagEq.trans houter_perm hsplit

/-- The number of matched groups in `R` never exceeds `|L|` when `kR` is non-null on `R`. -/
theorem matchedGroups_length_le {L R : Table} {lw kL kR rCol : Nat}
    (hLlen : ∀ l ∈ L, l.length = lw) (hkL : kL < lw)
    (hPK : StrictKey L [kL]) (hFK : ForeignKeyOn R kR L kL)
    (hKR : NonNullOn R kR) (hRCol : NonNullOn R rCol) :
    ((matchedCountGrouping kR rCol).run R).length ≤ L.length := by
  have hRnn : R.filter (fun r => Row.atCol r kR != .null) = R :=
    List.filter_eq_self.mpr fun r hr => by simp [bne_iff_ne, hKR r hr]
  simpa [hRnn] using matchedGroups_nullableFK_length_le hLlen hkL hPK hFK hRCol

/-- **General Left-Join Count-Histogram Factorization Theorem** (`leftJoinHistogram_bagEq`).

When `L` has strict primary key `kL`, `R` has non-null foreign key `kR → kL` into `L`, and
counted column `rCol` is non-null on `R`, the count-histogram over `L ⟕_{kL = kR} R` is
bag-equivalent to grouping `R` alone and synthesizing the `0`-count bucket of size
`|L| - |matchedGroups|`. -/
theorem leftJoinHistogram_bagEq {L R : Table} {lw rw kL kR rCol : Nat}
    (hLlen : ∀ l ∈ L, l.length = lw) (hkL : kL < lw)
    (hPK : StrictKey L [kL]) (hFK : ForeignKeyOn R kR L kL)
    (hKR : NonNullOn R kR) (hRCol : NonNullOn R rCol) :
    let inner := Grouping.run { keys := [.col kL], calls := [{ fn := .countExpr (.col (lw + rCol)) }] }
      (joinRows (.left rw) (.eq (.col kL) (.col (lw + kR))) L R)
    let outer := Grouping.run { keys := [.col 1], calls := [{ fn := .count }] } inner
    let matchedGroups := Grouping.run { keys := [.col kR], calls := [{ fn := .countExpr (.col rCol) }] } R
    let matchedHist := Grouping.run { keys := [.col 1], calls := [{ fn := .count }] } matchedGroups
    let unmatchedCount := L.length - matchedGroups.length
    let result :=
      if unmatchedCount == 0 then matchedHist
      else matchedHist ++ [[Cell.num 0, Cell.num (unmatchedCount : ℚ)]]
    BagEq outer result := by
  have hRnn : R.filter (fun r => Row.atCol r kR != .null) = R :=
    List.filter_eq_self.mpr fun r hr => by simp [bne_iff_ne, hKR r hr]
  simpa only [innerCountGrouping, outerHistogramGrouping, matchedCountGrouping, hRnn] using
    leftJoinHistogram_nullableFK_bagEq (rw := rw) hLlen hkL hPK hFK hRCol

/-- Symmetric join-predicate corollary (`.eq (.col (lw + kR)) (.col kL)`). -/
theorem leftJoinHistogram_nullableFK_symm_bagEq {L R : Table} {lw rw kL kR rCol : Nat}
    (hLlen : ∀ l ∈ L, l.length = lw) (hkL : kL < lw)
    (hPK : StrictKey L [kL]) (hFK : ForeignKeyOn R kR L kL) (hRCol : NonNullOn R rCol) :
    let inner := (innerCountGrouping kL (lw + rCol)).run
      (joinRows (.left rw) (.eq (.col (lw + kR)) (.col kL)) L R)
    let outer := outerHistogramGrouping.run inner
    let R_nn := R.filter fun r => Row.atCol r kR != .null
    let matchedGroups := (matchedCountGrouping kR rCol).run R_nn
    let matchedHist := outerHistogramGrouping.run matchedGroups
    let unmatchedCount := L.length - matchedGroups.length
    let result :=
      if unmatchedCount == 0 then matchedHist
      else matchedHist ++ [[Cell.num 0, Cell.num (unmatchedCount : ℚ)]]
    BagEq outer result := by
  rw [joinRows_left_eq_comm]
  exact leftJoinHistogram_nullableFK_bagEq hLlen hkL hPK hFK hRCol

/-! ## 4. Conditional Bag-Preserving DAG Rewrites & `factorLeftJoinHistogram` -/

/-- Node-level rewrite whose replacement preserves `BagEq` on every database satisfying `P`. -/
structure ConditionalBagExpansion (P : DB → Prop) where
  apply : Graph → Node → Replacement
  sound : ∀ db, P db → ∀ g n, BagEq ((apply g n).result db g) (n.exec db (DAG.read (tables db g)))

/-- Bottom-up rebuild using a conditional bag-preserving expansion. -/
def ConditionalBagExpansion.rebuildGraph {P : DB → Prop} (r : ConditionalBagExpansion P)
    (atId : Option Nat) : Graph → Rebuild
  | [] => ⟨[], id⟩
  | n :: g =>
    let b := r.rebuildGraph atId g
    let node := n.mapRefs b.translate
    b.prepend (if atId.all (· == g.length) then r.apply b.graph node else .keep node)

theorem ConditionalBagExpansion.correct {P : DB → Prop} (r : ConditionalBagExpansion P)
    (db : DB) (hP : P db) (atId : Option Nat) (g : Graph)
    (hbag : ∀ n ∈ g, n.preservesBag = true) (i : Nat) :
    let b := r.rebuildGraph atId g
    BagEq (DAG.read (tables db b.graph) (b.translate i)) (DAG.read (tables db g) i) := by
  induction g generalizing i with
  | nil => exact BagEq.refl _
  | cons n g ih =>
    have hn : n.preservesBag = true := hbag n (by simp)
    have hg : ∀ m ∈ g, m.preservesBag = true := fun m hm => hbag m (by simp [hm])
    let b := r.rebuildGraph atId g
    let node := n.mapRefs b.translate
    let a := if atId.all (· == g.length) then r.apply b.graph node else Replacement.keep node
    cases i with
    | succ i =>
      change BagEq (DAG.read (tables db (a.nodes ++ b.graph)) (b.translate i + a.nodes.length))
        (DAG.read (tables db g) i)
      rw [read_append db a.nodes b.graph (b.translate i)]
      exact ih hg i
    | zero =>
      change BagEq (a.result db b.graph) (n.exec db (DAG.read (tables db g)))
      have h1 : BagEq (a.result db b.graph) (node.exec db (DAG.read (tables db b.graph))) := by
        unfold a
        split
        · exact r.sound db hP _ _
        · exact BagEq.refl _
      have h2 : node.exec db (DAG.read (tables db b.graph)) =
          n.exec db (fun j => DAG.read (tables db b.graph) (b.translate j)) := by
        unfold node
        rw [mapRefs_exec]
        rfl
      rw [h2] at h1
      exact BagEq.trans h1 (Node.exec_bag_congr db n hn _ _ (fun j _ => ih hg j))

/-- Rebuild a `MultiRoot` with a `ConditionalBagExpansion` when all nodes preserve bag semantics. -/
def ConditionalBagExpansion.rebuild {P : DB → Prop} (r : ConditionalBagExpansion P)
    (atId : Option Nat) (m : MultiRoot) : MultiRoot :=
  if m.graph.all Node.preservesBag then
    let b := r.rebuildGraph atId m.graph
    ⟨b.graph, m.roots.map b.translate⟩
  else m

theorem ConditionalBagExpansion.rebuild_refines {P : DB → Prop} (r : ConditionalBagExpansion P)
    (atId : Option Nat) (m : MultiRoot) :
    Refines P .bag (r.rebuild atId m) m := by
  unfold rebuild
  split
  · next hall =>
    have hbag : ∀ n ∈ m.graph, n.preservesBag = true := by
      simpa [List.all_eq_true] using hall
    refine Refines.of_roots_rel (by simp) fun k ha hb db hP => ?_
    simp only [List.getElem_map]
    exact r.correct db hP atId m.graph hbag m.roots[k]
  · exact Refines.refl _ _ _

/-- Multi-root pass preserving `BagEq` across all roots under DB precondition `P`. -/
structure ConditionalBagPass (P : DB → Prop) where
  name : String
  run : MultiRoot → MultiRoot
  preserves : ∀ m, Refines P .bag (run m) m

def ConditionalBagExpansion.toConditionalBagPass {P : DB → Prop}
    (r : ConditionalBagExpansion P) (name : String) (atId : Option Nat := none) :
    ConditionalBagPass P where
  name := name
  run := r.rebuild atId
  preserves := r.rebuild_refines atId

/-- Configuration for left-join count-histogram factorization.

Explicitly gated on `useExactCounts = true` and certified exact row counts (`exactCounts` or
`constraints.bounds` exact bounds, with optional dynamic `COUNT(*)` fallback on `L` when
`allowDynamicLeftCount = true`). Never consumes approximate `Stats.rows`. -/
structure LeftJoinHistogramConfig where
  sources : Schemas := fun _ => none
  constraints : TableConstraints := TableConstraints.none
  foreignKeys : ForeignKeys := ForeignKeys.none
  exactCounts : ExactRowCounts := ExactRowCounts.none
  /-- Explicit opt-in gate: must be `true` to enable factorization. -/
  useExactCounts : Bool := false
  /-- When `true` (and `useExactCounts = true`), allows falling back to an exact key-free
  `COUNT(*)` aggregate on `L` when no static certified exact count is present for `L`.
  When `false`, fires ONLY when a certified static exact row count is supplied for `L`
  (eliminating the scan of `L` entirely, e.g., via an Iceberg exact manifest count). -/
  allowDynamicLeftCount : Bool := false

/-- Explicit database precondition certifying schema conformance, table constraints, foreign
keys, and certified exact row counts. -/
def LeftJoinHistogramConfig.holds (cfg : LeftJoinHistogramConfig) (db : DB) : Prop :=
  db.Conforms cfg.sources ∧
  cfg.constraints.holds db ∧
  cfg.foreignKeys.holds db ∧
  cfg.exactCounts.holds db

/-- Certified static exact row count for base table `name`, checking explicit `exactCounts`
first and then `constraints.bounds` exact bounds (`CardBound.exact?`). -/
def LeftJoinHistogramConfig.certifiedExactCount (cfg : LeftJoinHistogramConfig)
    (name : String) : Option Nat :=
  match cfg.exactCounts.rowCount name with
  | some n => some n
  | none => (cfg.constraints.bounds name).exact?

theorem LeftJoinHistogramConfig.certifiedExactCount_sound {cfg : LeftJoinHistogramConfig}
    {db : DB} (hcfg : cfg.holds db) {name : String} {n : Nat}
    (h : cfg.certifiedExactCount name = some n) :
    (db name).length = n := by
  unfold certifiedExactCount at h
  cases hec : cfg.exactCounts.rowCount name with
  | some m =>
    rw [hec] at h
    injection h with hm
    rw [← hm]
    exact hcfg.2.2.2 name m hec
  | none =>
    rw [hec] at h
    have hbound := hcfg.2.1.1 name
    unfold CardBound.exact? at h
    cases hu : (cfg.constraints.bounds name).upper with
    | none => simp [hu] at h
    | some u =>
      simp only [hu] at h
      split at h
      · next hlu =>
        injection h with hun; subst hun
        have hlo : (cfg.constraints.bounds name).lower = u := beq_iff_eq.mp hlu
        have hle1 : u ≤ (db name).length := hlo ▸ hbound.1
        have hle2 : (db name).length ≤ u := hbound.2 u hu
        omega
      · cases h

private theorem row_atCol_project_col {es : List Expr} {i c : Nat}
    (h : es[i]? = some (.col c)) (r : Row) :
    Row.atCol (project es r) i = Row.atCol r c := by
  simp [Row.atCol, project, List.getElem?_map, h, Expr.eval]

/-- Resolve a left-join base scan node, unwrapping arbitrary chains of column-selecting
`.project`, trivial `.calc (.const true)`, `.tableSpool`, and `.exchange` nodes above
`.scan leftName`. Returns `(leftName, lw, kLBase)` where `lw` is the row width at `lIdx`
and `kLBase` is the corresponding column index in `db leftName`. -/
def resolveLeftScan (sources : Schemas) (g : Graph) (lIdx kL : Nat) :
    Nat → Option (String × Nat × Nat)
  | 0 => none
  | fuel + 1 =>
    match prior g lIdx with
    | .scan leftName =>
      match sources leftName with
      | some sL => some (leftName, sL.length, kL)
      | none => none
    | .tableSpool next | .exchange _ next =>
      resolveLeftScan sources g next kL fuel
    | .project es next =>
      match es[kL]? with
      | some (.col kL') =>
        (resolveLeftScan sources g next kL' fuel).map fun (name, _, kBase) =>
          (name, es.length, kBase)
      | _ => none
    | .calc p es next =>
      if p == .const true then
        match es[kL]? with
        | some (.col kL') =>
          (resolveLeftScan sources g next kL' fuel).map fun (name, _, kBase) =>
            (name, es.length, kBase)
        | _ => none
      else none
    | _ => none

theorem resolveLeftScan_sound {sources : Schemas} {db : DB} (hdb : db.Conforms sources)
    (g : Graph) :
    ∀ (fuel lIdx kL : Nat) (leftName : String) (lw kLBase : Nat),
      resolveLeftScan sources g lIdx kL fuel = some (leftName, lw, kLBase) →
      let L := DAG.read (tables db g) lIdx
      L.length = (db leftName).length ∧
      (∀ l ∈ L, l.length = lw) ∧
      L.map (fun l => [Row.atCol l kL]) = (db leftName).map (fun l => [Row.atCol l kLBase]) ∧
      (∀ l₀ ∈ db leftName, ∃ l ∈ L, Row.atCol l kL = Row.atCol l₀ kLBase)
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, lIdx, kL, leftName, lw, kLBase, h => by
    unfold resolveLeftScan at h
    have hpr := (prior_exec db g lIdx).symm
    cases hp : prior g lIdx with
    | scan name =>
      rw [hp] at h hpr
      dsimp only at h
      cases hs : sources name with
      | none => simp [hs] at h
      | some sL =>
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rw [hpr]
        have hconf := hdb name sL hs
        refine ⟨rfl, ?_, rfl, fun l₀ hl₀ => ⟨l₀, hl₀, rfl⟩⟩
        intro l hl
        have hacc := List.all_eq_true.mp hconf l hl
        simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at hacc
        exact hacc.1.symm
    | tableSpool next =>
      rw [hp] at h hpr
      rw [hpr]
      exact resolveLeftScan_sound hdb g fuel next kL leftName lw kLBase h
    | exchange _ next =>
      rw [hp] at h hpr
      rw [hpr]
      exact resolveLeftScan_sound hdb g fuel next kL leftName lw kLBase h
    | project es next =>
      rw [hp] at h hpr
      dsimp only at h
      cases hk : es[kL]? with
      | none => simp [hk] at h
      | some ek =>
        cases ek with
        | col kL' =>
          simp only [hk, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨n0, lw0, kb0⟩, hrec, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl, rfl⟩
          obtain ⟨hlen, _, hmap, hex⟩ :=
            resolveLeftScan_sound hdb g fuel next kL' n0 lw0 kb0 hrec
          rw [hpr]
          dsimp only [Node.exec]
          refine ⟨by rw [List.length_map, hlen], ?_, ?_, ?_⟩
          · intro l hl
            rcases List.mem_map.mp hl with ⟨l', _, rfl⟩
            simp [project]
          · rw [List.map_map, ← hmap]
            apply List.map_congr_left
            intro l' _
            simp [Function.comp_def, row_atCol_project_col hk l']
          · intro l₀ hl₀
            obtain ⟨l', hl', heq⟩ := hex l₀ hl₀
            exact ⟨project es l', List.mem_map_of_mem hl', by rw [row_atCol_project_col hk l', heq]⟩
        | _ => simp [hk] at h
    | «calc» p es next =>
      rw [hp] at h hpr
      dsimp only at h
      split at h
      · next hpTrue =>
        have hfilt : (DAG.read (tables db g) next).filter (test p) = DAG.read (tables db g) next := by
          simp [beq_iff_eq.mp hpTrue, test, Pred.eval, Truth.accept]
        cases hk : es[kL]? with
        | none => simp [hk] at h
        | some ek =>
          cases ek with
          | col kL' =>
            simp only [hk, Option.map_eq_some_iff] at h
            rcases h with ⟨⟨n0, lw0, kb0⟩, hrec, hpair⟩
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl, rfl⟩
            obtain ⟨hlen, _, hmap, hex⟩ :=
              resolveLeftScan_sound hdb g fuel next kL' n0 lw0 kb0 hrec
            rw [hpr]
            dsimp only [Node.exec]
            rw [hfilt]
            refine ⟨by rw [List.length_map, hlen], ?_, ?_, ?_⟩
            · intro l hl
              rcases List.mem_map.mp hl with ⟨l', _, rfl⟩
              simp [project]
            · rw [List.map_map, ← hmap]
              apply List.map_congr_left
              intro l' _
              simp [Function.comp_def, row_atCol_project_col hk l']
            · intro l₀ hl₀
              obtain ⟨l', hl', heq⟩ := hex l₀ hl₀
              exact ⟨project es l', List.mem_map_of_mem hl', by rw [row_atCol_project_col hk l', heq]⟩
          | _ => simp [hk] at h
      · cases h
    | _ => simp [hp] at h

/-- Unwrap arbitrary chains of `.filter`, column-selecting `.project`, `.calc`,
`.tableSpool`, and `.exchange` nodes above `.scan rightName`, remapping `(kR, rCol)`
through every projection back to the underlying base table columns `(kRBase, rColBase)`. -/
def resolveRightScan (g : Graph) (idx kR rCol : Nat) : Nat → Option (String × Nat × Nat)
  | 0 => none
  | fuel + 1 =>
    match prior g idx with
    | .scan name => some (name, kR, rCol)
    | .filter _ next | .tableSpool next | .exchange _ next =>
      resolveRightScan g next kR rCol fuel
    | .project es next | .calc _ es next =>
      match es[kR]?, es[rCol]? with
      | some (.col kR'), some (.col rCol') => resolveRightScan g next kR' rCol' fuel
      | _, _ => none
    | _ => none

theorem resolveRightScan_sound (db : DB) (g : Graph) :
    ∀ (fuel idx kR rCol : Nat) (name : String) (kRBase rColBase : Nat),
      resolveRightScan g idx kR rCol fuel = some (name, kRBase, rColBase) →
      ∀ r ∈ DAG.read (tables db g) idx,
        ∃ r₀ ∈ db name,
          Row.atCol r kR = Row.atCol r₀ kRBase ∧
          Row.atCol r rCol = Row.atCol r₀ rColBase
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, idx, kR, rCol, name, kRBase, rColBase, h => by
    unfold resolveRightScan at h
    have hpr := (prior_exec db g idx).symm
    cases hp : prior g idx with
    | scan s =>
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rw [hp] at hpr; rw [hpr]
      intro r hr; exact ⟨r, hr, rfl, rfl⟩
    | filter p next =>
      simp only [hp] at h
      rw [hp] at hpr; rw [hpr]
      intro r hr
      exact resolveRightScan_sound db g fuel next kR rCol name kRBase rColBase h r
        (List.mem_filter.mp hr).1
    | tableSpool next =>
      simp only [hp] at h
      rw [hp] at hpr; rw [hpr]
      exact resolveRightScan_sound db g fuel next kR rCol name kRBase rColBase h
    | exchange _ next =>
      simp only [hp] at h
      rw [hp] at hpr; rw [hpr]
      exact resolveRightScan_sound db g fuel next kR rCol name kRBase rColBase h
    | project es next =>
      rw [hp] at h hpr
      dsimp only at h
      cases hk : es[kR]? with
      | none => simp [hk] at h
      | some ek =>
        cases ek with
        | col kR' =>
          cases hc : es[rCol]? with
          | none => simp [hk, hc] at h
          | some ec =>
            cases ec with
            | col rCol' =>
              simp only [hk, hc] at h
              rw [hpr]
              intro r hr
              rcases List.mem_map.mp hr with ⟨r', hr', rfl⟩
              obtain ⟨r₀, hr₀, heqK, heqC⟩ :=
                resolveRightScan_sound db g fuel next kR' rCol' name kRBase rColBase h r' hr'
              exact ⟨r₀, hr₀, by rw [row_atCol_project_col hk r', heqK],
                by rw [row_atCol_project_col hc r', heqC]⟩
            | _ => simp [hk, hc] at h
        | _ => simp [hk] at h
    | «calc» p es next =>
      rw [hp] at h hpr
      dsimp only at h
      cases hk : es[kR]? with
      | none => simp [hk] at h
      | some ek =>
        cases ek with
        | col kR' =>
          cases hc : es[rCol]? with
          | none => simp [hk, hc] at h
          | some ec =>
            cases ec with
            | col rCol' =>
              simp only [hk, hc] at h
              rw [hpr]
              intro r hr
              rcases List.mem_map.mp hr with ⟨r', hr', rfl⟩
              obtain ⟨r₀, hr₀, heqK, heqC⟩ :=
                resolveRightScan_sound db g fuel next kR' rCol' name kRBase rColBase h r'
                  (List.mem_filter.mp hr').1
              exact ⟨r₀, hr₀, by rw [row_atCol_project_col hk r', heqK],
                by rw [row_atCol_project_col hc r', heqC]⟩
            | _ => simp [hk, hc] at h
        | _ => simp [hk] at h
    | _ => simp [hp] at h

/-- Unwrap zero or more `.filter` nodes to recover the underlying base `.scan` table name. -/
def underlyingScan (g : Graph) (idx : Nat) : Nat → Option String
  | 0 => none
  | fuel + 1 =>
    match prior g idx with
    | .scan name => some name
    | .filter _ next => underlyingScan g next fuel
    | _ => none

theorem underlyingScan_sound (db : DB) (g : Graph) (idx fuel : Nat) (name : String)
    (h : underlyingScan g idx fuel = some name) :
    ∀ r ∈ DAG.read (tables db g) idx, r ∈ db name := by
  induction fuel generalizing idx with
  | zero => cases h
  | succ fuel ih =>
    unfold underlyingScan at h
    have hpr := (prior_exec db g idx).symm
    cases hp : prior g idx with
    | scan s =>
      simp only [hp, Option.some.injEq] at h; subst h
      rw [hp] at hpr; rw [hpr]
      intro r hr; exact hr
    | filter p next =>
      simp only [hp] at h
      rw [hp] at hpr; rw [hpr]
      intro r hr
      exact ih next h r (List.mem_filter.mp hr).1
    | _ => simp [hp] at h

/-- Match `{ keys := [.col keyCol], sets := none, calls := [{ fn := .count }] }`. -/
def matchOuterHistogramGrouping : Grouping → Option Nat
  | { keys := [.col keyCol], sets := none,
      calls := [{ fn := .count, distinct := false, filter := .const true, order := [] }] } =>
    some keyCol
  | _ => none

theorem matchOuterHistogramGrouping_sound {spec : Grouping} {keyCol : Nat}
    (h : matchOuterHistogramGrouping spec = some keyCol) :
    spec = { keys := [.col keyCol], calls := [{ fn := .count }] } := by
  rcases spec with ⟨keys, sets, calls⟩
  cases keys with
  | nil => simp [matchOuterHistogramGrouping] at h
  | cons ke kt =>
    cases ke <;> try (simp [matchOuterHistogramGrouping] at h)
    cases kt with
    | cons _ _ => simp [matchOuterHistogramGrouping] at h
    | nil =>
      cases sets with
      | some _ => simp [matchOuterHistogramGrouping] at h
      | none =>
        cases calls with
        | nil => simp [matchOuterHistogramGrouping] at h
        | cons c ct =>
          cases ct with
          | cons _ _ => simp [matchOuterHistogramGrouping] at h
          | nil =>
            rcases c with ⟨fn, dist, flt, ord⟩
            cases fn <;> try (simp [matchOuterHistogramGrouping] at h)
            cases dist <;> try (simp [matchOuterHistogramGrouping] at h)
            cases flt <;> try (simp [matchOuterHistogramGrouping] at h)
            rename_i b
            cases b <;> try (simp [matchOuterHistogramGrouping] at h)
            cases ord with
            | cons _ _ => simp [matchOuterHistogramGrouping] at h
            | nil =>
              simp only [matchOuterHistogramGrouping, Option.some.injEq] at h
              subst h
              rfl

private theorem outerHistogram_project_col_eq {es : List Expr} {outKey k' : Nat}
    (h : es[outKey]? = some (.col k')) (t : Table) :
    ({ keys := [.col outKey], calls := [{ fn := .count }] } : Grouping).run (t.map (project es)) =
      ({ keys := [.col k'], calls := [{ fn := .count }] } : Grouping).run t := by
  rw [singleKey_grouping_run, singleKey_grouping_run]
  have hkeys : (t.map (project es)).map (fun r => [Row.atCol r outKey]) =
      t.map (fun r => [Row.atCol r k']) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp [Function.comp_def, row_atCol_project_col h r]
  rw [hkeys]
  apply List.map_congr_left
  intro k _
  rw [count_agg_run, count_agg_run, List.filter_map, List.length_map]
  have hfilt : t.filter ((fun r => [Row.atCol r outKey] == k) ∘ project es) =
      t.filter (fun r => [Row.atCol r k'] == k) := by
    apply List.filter_congr
    intro r _
    simp [Function.comp_def, row_atCol_project_col h r]
  rw [hfilt]

private theorem innerCountGrouping_project_eq {es : List Expr} {kIdx cIdx kL rColShifted : Nat}
    (hk : es[kIdx]? = some (.col kL)) (hc : es[cIdx]? = some (.col rColShifted)) (t : Table) :
    (innerCountGrouping kIdx cIdx).run (t.map (project es)) =
      (innerCountGrouping kL rColShifted).run t := by
  rw [innerCountGrouping, singleKey_grouping_run, innerCountGrouping, singleKey_grouping_run]
  have hkeys : (t.map (project es)).map (fun r => [Row.atCol r kIdx]) =
      t.map (fun r => [Row.atCol r kL]) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp [Function.comp_def, row_atCol_project_col hk r]
  rw [hkeys]
  apply List.map_congr_left
  intro k _
  rw [countExpr_agg_run, countExpr_agg_run, List.filter_map, List.filter_map, List.length_map]
  have hfilt : (t.filter ((fun r => [Row.atCol r kIdx] == k) ∘ project es)).filter
      ((fun r => (Expr.col cIdx).eval r != .null) ∘ project es) =
      (t.filter (fun r => [Row.atCol r kL] == k)).filter
        (fun r => (Expr.col rColShifted).eval r != .null) := by
    have h1 : t.filter ((fun r => [Row.atCol r kIdx] == k) ∘ project es) =
        t.filter (fun r => [Row.atCol r kL] == k) := by
      apply List.filter_congr
      intro r _
      simp [Function.comp_def, row_atCol_project_col hk r]
    rw [h1]
    apply List.filter_congr
    intro r _
    simp [Function.comp_def, Expr.eval, row_atCol_project_col hc r]
  rw [hfilt]

/-- Resolve a chain of column-selecting `.project` / trivial `.calc` / `.tableSpool` / `.exchange`
nodes between the outer histogram aggregate and the inner aggregate, composing column indices. -/
private def resolveOuterInput (g : Graph) (outKey midIdx : Nat) : Nat → Option Nat
  | 0 => if outKey == 1 then some midIdx else none
  | fuel + 1 =>
    match prior g midIdx with
    | .project es next =>
      match es[outKey]? with
      | some (.col k') => resolveOuterInput g k' next fuel
      | _ => none
    | .calc p es next =>
      if p == .const true then
        match es[outKey]? with
        | some (.col k') => resolveOuterInput g k' next fuel
        | _ => none
      else if outKey == 1 then some midIdx else none
    | .tableSpool next | .exchange _ next =>
      resolveOuterInput g outKey next fuel
    | _ => if outKey == 1 then some midIdx else none

private theorem resolveOuterInput_sound (db : DB) (g : Graph) :
    ∀ (fuel outKey midIdx innerIdx : Nat),
      resolveOuterInput g outKey midIdx fuel = some innerIdx →
      ({ keys := [.col outKey], calls := [{ fn := .count }] } : Grouping).run
        (DAG.read (tables db g) midIdx) =
      outerHistogramGrouping.run (DAG.read (tables db g) innerIdx)
  | 0, outKey, midIdx, innerIdx, hres => by
    unfold resolveOuterInput at hres
    split at hres
    · next h1 =>
      have hk1 : outKey = 1 := beq_iff_eq.mp h1
      subst hk1
      simp only [Option.some.injEq] at hres
      subst hres
      rfl
    · cases hres
  | fuel + 1, outKey, midIdx, innerIdx, hres => by
    unfold resolveOuterInput at hres
    have hpriorMid : DAG.read (tables db g) midIdx =
        (prior g midIdx).exec db (DAG.read (tables db g)) := (prior_exec db g midIdx).symm
    cases hp : prior g midIdx with
    | project es next =>
      rw [hp] at hres hpriorMid
      dsimp only at hres
      cases he : es[outKey]? with
      | none => simp [he] at hres
      | some e =>
        cases e with
        | col k' =>
          simp only [he] at hres
          rw [hpriorMid]
          exact (outerHistogram_project_col_eq he (DAG.read (tables db g) next)).trans
            (resolveOuterInput_sound db g fuel k' next innerIdx hres)
        | _ => simp [he] at hres
    | «calc» p es next =>
      rw [hp] at hres hpriorMid
      dsimp only at hres
      split at hres
      · next hpTrue =>
        have hfilt : (DAG.read (tables db g) next).filter (test p) = DAG.read (tables db g) next := by
          simp [beq_iff_eq.mp hpTrue, test, Pred.eval, Truth.accept]
        cases he : es[outKey]? with
        | none => simp [he] at hres
        | some e =>
          cases e with
          | col k' =>
            simp only [he] at hres
            rw [hpriorMid]
            dsimp only [Node.exec]
            rw [hfilt]
            exact (outerHistogram_project_col_eq he (DAG.read (tables db g) next)).trans
              (resolveOuterInput_sound db g fuel k' next innerIdx hres)
          | _ => simp [he] at hres
      · split at hres
        · next h1 =>
          have hk1 : outKey = 1 := beq_iff_eq.mp h1
          subst hk1
          simp only [Option.some.injEq] at hres
          subst hres
          rfl
        · cases hres
    | tableSpool next =>
      rw [hp] at hres hpriorMid
      rw [hpriorMid]
      exact resolveOuterInput_sound db g fuel outKey next innerIdx hres
    | exchange _ next =>
      rw [hp] at hres hpriorMid
      rw [hpriorMid]
      exact resolveOuterInput_sound db g fuel outKey next innerIdx hres
    | _ =>
      rw [hp] at hres
      dsimp only at hres
      split at hres
      · next h1 =>
        have hk1 : outKey = 1 := beq_iff_eq.mp h1
        subst hk1
        simp only [Option.some.injEq] at hres
        subst hres
        rfl
      · cases hres

/-- Resolve a chain of column-selecting `.project` / trivial `.calc` / `.tableSpool` / `.exchange`
nodes between the inner count aggregate and the left join, composing column indices. -/
private def resolveInnerInput (g : Graph) (kIdx cIdx innerChildIdx : Nat) :
    Nat → Option (Nat × Nat × Nat)
  | 0 => some (kIdx, cIdx, innerChildIdx)
  | fuel + 1 =>
    match prior g innerChildIdx with
    | .project es next =>
      match es[kIdx]?, es[cIdx]? with
      | some (.col kL), some (.col rColShifted) => resolveInnerInput g kL rColShifted next fuel
      | _, _ => none
    | .calc p es next =>
      if p == .const true then
        match es[kIdx]?, es[cIdx]? with
        | some (.col kL), some (.col rColShifted) => resolveInnerInput g kL rColShifted next fuel
        | _, _ => none
      else some (kIdx, cIdx, innerChildIdx)
    | .tableSpool next | .exchange _ next =>
      resolveInnerInput g kIdx cIdx next fuel
    | _ => some (kIdx, cIdx, innerChildIdx)

private theorem resolveInnerInput_sound (db : DB) (g : Graph) :
    ∀ (fuel kIdx cIdx innerChildIdx kL rColShifted joinIdx : Nat),
      resolveInnerInput g kIdx cIdx innerChildIdx fuel = some (kL, rColShifted, joinIdx) →
      (innerCountGrouping kIdx cIdx).run (DAG.read (tables db g) innerChildIdx) =
        (innerCountGrouping kL rColShifted).run (DAG.read (tables db g) joinIdx)
  | 0, kIdx, cIdx, innerChildIdx, kL, rColShifted, joinIdx, hres => by
    simp only [resolveInnerInput, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl⟩
    rfl
  | fuel + 1, kIdx, cIdx, innerChildIdx, kL, rColShifted, joinIdx, hres => by
    unfold resolveInnerInput at hres
    have hprior : DAG.read (tables db g) innerChildIdx =
        (prior g innerChildIdx).exec db (DAG.read (tables db g)) :=
      (prior_exec db g innerChildIdx).symm
    cases hp : prior g innerChildIdx with
    | project es next =>
      rw [hp] at hres hprior
      dsimp only at hres
      cases hk : es[kIdx]? with
      | none => simp [hk] at hres
      | some ek =>
        cases ek with
        | col a =>
          cases hc : es[cIdx]? with
          | none => simp [hk, hc] at hres
          | some ec =>
            cases ec with
            | col b =>
              simp only [hk, hc] at hres
              rw [hprior]
              exact (innerCountGrouping_project_eq hk hc (DAG.read (tables db g) next)).trans
                (resolveInnerInput_sound db g fuel a b next kL rColShifted joinIdx hres)
            | _ => simp [hk, hc] at hres
        | _ => simp [hk] at hres
    | «calc» p es next =>
      rw [hp] at hres hprior
      dsimp only at hres
      split at hres
      · next hpTrue =>
        have hfilt : (DAG.read (tables db g) next).filter (test p) = DAG.read (tables db g) next := by
          simp [beq_iff_eq.mp hpTrue, test, Pred.eval, Truth.accept]
        cases hk : es[kIdx]? with
        | none => simp [hk] at hres
        | some ek =>
          cases ek with
          | col a =>
            cases hc : es[cIdx]? with
            | none => simp [hk, hc] at hres
            | some ec =>
              cases ec with
              | col b =>
                simp only [hk, hc] at hres
                rw [hprior]
                dsimp only [Node.exec]
                rw [hfilt]
                exact (innerCountGrouping_project_eq hk hc (DAG.read (tables db g) next)).trans
                  (resolveInnerInput_sound db g fuel a b next kL rColShifted joinIdx hres)
              | _ => simp [hk, hc] at hres
          | _ => simp [hk] at hres
      · simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl, rfl⟩
        rfl
    | tableSpool next =>
      rw [hp] at hres hprior
      rw [hprior]
      exact resolveInnerInput_sound db g fuel kIdx cIdx next kL rColShifted joinIdx hres
    | exchange _ next =>
      rw [hp] at hres hprior
      rw [hprior]
      exact resolveInnerInput_sound db g fuel kIdx cIdx next kL rColShifted joinIdx hres
    | _ =>
      rw [hp] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl, rfl⟩
      rfl

/-- Match `{ keys := [.col kL], sets := none, calls := [{ fn := .countExpr (.col rColShifted) }] }`. -/
def matchInnerCountGrouping : Grouping → Option (Nat × Nat)
  | { keys := [.col kL], sets := none,
      calls := [{ fn := .countExpr (.col rColShifted),
                  distinct := false, filter := .const true, order := [] }] } =>
    some (kL, rColShifted)
  | _ => none

theorem matchInnerCountGrouping_sound {spec : Grouping} {kL rColShifted : Nat}
    (h : matchInnerCountGrouping spec = some (kL, rColShifted)) :
    spec = innerCountGrouping kL rColShifted := by
  rcases spec with ⟨keys, sets, calls⟩
  cases keys with
  | nil => simp [matchInnerCountGrouping] at h
  | cons ke kt =>
    cases ke <;> try (simp [matchInnerCountGrouping] at h)
    cases kt with
    | cons _ _ => simp [matchInnerCountGrouping] at h
    | nil =>
      cases sets with
      | some _ => simp [matchInnerCountGrouping] at h
      | none =>
        cases calls with
        | nil => simp [matchInnerCountGrouping] at h
        | cons c ct =>
          cases ct with
          | cons _ _ => simp [matchInnerCountGrouping] at h
          | nil =>
            rcases c with ⟨fn, dist, flt, ord⟩
            cases fn <;> try (simp [matchInnerCountGrouping] at h)
            rename_i e
            cases e <;> try (simp [matchInnerCountGrouping] at h)
            cases dist <;> try (simp [matchInnerCountGrouping] at h)
            cases flt <;> try (simp [matchInnerCountGrouping] at h)
            rename_i b
            cases b <;> try (simp [matchInnerCountGrouping] at h)
            cases ord with
            | cons _ _ => simp [matchInnerCountGrouping] at h
            | nil =>
              simp only [matchInnerCountGrouping, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              rfl

/-- Match an equijoin predicate `.eq (.col kL) (.col (lw + kR))` or its symmetric orientation,
returning `(kR, swapped)` where `kL < lw` and `lw ≤ kRShifted`. -/
def matchLeftJoinEq (lw kL : Nat) : Pred → Option (Nat × Bool)
  | .eq (.col a) (.col b) =>
    if a == kL && decide (kL < lw) && decide (lw ≤ b) then some (b - lw, false)
    else if b == kL && decide (kL < lw) && decide (lw ≤ a) then some (a - lw, true)
    else none
  | _ => none

theorem matchLeftJoinEq_sound {lw kL kR : Nat} {swapped : Bool} {pred : Pred}
    (h : matchLeftJoinEq lw kL pred = some (kR, swapped)) :
    kL < lw ∧
      (pred = .eq (.col kL) (.col (lw + kR)) ∨ pred = .eq (.col (lw + kR)) (.col kL)) := by
  unfold matchLeftJoinEq at h
  cases pred with
  | eq e1 e2 =>
    cases e1 with
    | col a =>
      cases e2 with
      | col b =>
        dsimp only at h
        split at h
        · next hc1 =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
          injection h with hp; injection hp with hkR _
          refine ⟨hc1.1.2, Or.inl ?_⟩
          rw [hc1.1.1, ← hkR, Nat.add_sub_of_le hc1.2]
        · split at h
          · next hc2 =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
            injection h with hp; injection hp with hkR _
            refine ⟨hc2.1.2, Or.inr ?_⟩
            rw [hc2.1.1, ← hkR, Nat.add_sub_of_le hc2.2]
          · cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- Construct the factorized histogram DAG nodes for right input `rIdx` and left input `lIdx`.
When `staticLeftCount = some n`, `L` is never scanned at all (using `.values [.number] [[n]]`).
When `staticLeftCount = none`, uses a key-free `.aggregate (globalGroup [.count])` on `L`. -/
def buildHistogramNodes (kR rCol lIdx rIdx : Nat) (needNotNullFilter : Bool)
    (staticLeftCount : Option Nat) : Graph :=
  let tail : Graph :=
    if needNotNullFilter then
      [.aggregate (matchedCountGrouping kR rCol) 0,
       .filter (.neg (.isNull (.col kR))) rIdx]
    else
      [.aggregate (matchedCountGrouping kR rCol) rIdx]
  let lShift := if needNotNullFilter then 4 else 3
  let leftCountNode : Node :=
    match staticLeftCount with
    | some n => .values [.number] [[Cell.num (n : ℚ)]]
    | none => .aggregate (DAG.globalGroup [.count]) (lIdx + lShift)
  [.union true 5 0,
   .filter (.gt (.col 1) (.lit (.num 0))) 0,
   .project [.lit (.num 0), .call .subtract (.col 0) (.col 1)] 0,
   .join .inner (.const true) 0 1,
   leftCountNode,
   .aggregate (DAG.globalGroup [.count]) 1,
   .aggregate outerHistogramGrouping 0] ++ tail

private theorem globalCount_run (t : Table) :
    (DAG.globalGroup [.count]).run t = [[Cell.num (t.length : ℚ)]] := by
  simp [DAG.globalGroup, Grouping.run, project, AggCall.run, orderRows, test, Pred.eval,
    Truth.accept, Aggregate.eval, SummonDB.count]

private theorem test_not_isNull_col (k : Nat) (r : Row) :
    test (.neg (.isNull (.col k))) r = (Row.atCol r k != .null) := by
  by_cases h : Row.atCol r k = .null <;>
    simp [test, Pred.eval, Expr.eval, Truth.neg, Truth.accept, h]

private theorem subtract_nat_eval (a b : Nat) (hle : b ≤ a) :
    Builtin.subtract.eval (Cell.num (a : ℚ)) (Cell.num (b : ℚ)) =
      Cell.num (((a - b : Nat) : ℚ)) := by
  have hsub : (a : ℚ) - (b : ℚ) = ((a - b : Nat) : ℚ) := (Nat.cast_sub hle).symm
  simp [Builtin.eval, Builtin.raw, Builtin.result, DataType.checked, DataType.number,
    DataType.accepts, ScalarType.accepts, Atom.kind, Cell.arith, Cell.num, Cell.number?, hsub]

private theorem test_gt_zero_nat (u : Nat) :
    test (.gt (.col 1) (.lit (.num 0))) [Cell.num 0, Cell.num (u : ℚ)] = !(u == 0) := by
  cases u with
  | zero =>
    simp [test, Pred.eval, Expr.eval, Row.atCol, Cell.sqlGt, Cell.compare?, Cell.num,
      Truth.accept]
  | succ n =>
    have hpos : (0 : ℚ) < (n : ℚ) + 1 := by
      have : (0 : ℚ) < ((n + 1 : Nat) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      simpa [Nat.cast_succ] using this
    have hnotlt : ¬ ((n : ℚ) + 1 < 0) := not_lt.mpr (le_of_lt hpos)
    have hne : (n : ℚ) + 1 ≠ 0 := ne_of_gt hpos
    simp [test, Pred.eval, Expr.eval, Row.atCol, Cell.sqlGt, Cell.compare?, Cell.num,
      Truth.accept, hnotlt, hne]

private def leftCountNodeOf (lIdx lShift : Nat) : Option Nat → Node
  | some n => .values [.number] [[Cell.num (n : ℚ)]]
  | none => .aggregate (DAG.globalGroup [.count]) (lIdx + lShift)

private theorem buildHistogramNodes_eval (db : DB) (g : Graph)
    (kR rCol lIdx rIdx : Nat) (needNotNullFilter : Bool) (staticLeftCount : Option Nat)
    (hstat : ∀ n, staticLeftCount = some n → n = (DAG.read (tables db g) lIdx).length)
    (hle :
      let R := DAG.read (tables db g) rIdx
      let R_eff := if needNotNullFilter then R.filter fun r => Row.atCol r kR != .null else R
      ((matchedCountGrouping kR rCol).run R_eff).length ≤ (DAG.read (tables db g) lIdx).length) :
    let L := DAG.read (tables db g) lIdx
    let R := DAG.read (tables db g) rIdx
    let R_eff := if needNotNullFilter then R.filter fun r => Row.atCol r kR != .null else R
    let matchedGroups := (matchedCountGrouping kR rCol).run R_eff
    let matchedHist := outerHistogramGrouping.run matchedGroups
    let unmatchedCount := L.length - matchedGroups.length
    (Replacement.mk (buildHistogramNodes kR rCol lIdx rIdx needNotNullFilter staticLeftCount) 0).result db g =
      if unmatchedCount == 0 then matchedHist
      else matchedHist ++ [[Cell.num 0, Cell.num (unmatchedCount : ℚ)]] := by
  dsimp only
  set L := DAG.read (tables db g) lIdx
  set R := DAG.read (tables db g) rIdx
  set R_eff := if needNotNullFilter then R.filter fun r => Row.atCol r kR != .null else R
  set matchedGroups := (matchedCountGrouping kR rCol).run R_eff
  set matchedHist := outerHistogramGrouping.run matchedGroups
  set unmatchedCount := L.length - matchedGroups.length
  let tail : Graph :=
    if needNotNullFilter then
      [.aggregate (matchedCountGrouping kR rCol) 0,
       .filter (.neg (.isNull (.col kR))) rIdx]
    else
      [.aggregate (matchedCountGrouping kR rCol) rIdx]
  let lShift := if needNotNullFilter then 4 else 3
  let leftCountNode : Node := leftCountNodeOf lIdx lShift staticLeftCount
  have htail_mg : DAG.read (tables db (tail ++ g)) 0 = matchedGroups := by
    cases needNotNullFilter with
    | false =>
      simp only [tail, matchedGroups, R_eff, R, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append, tables_cons, Node.exec]
      rfl
    | true =>
      have hf : R.filter (test (.neg (.isNull (.col kR)))) =
          R.filter (fun r => Row.atCol r kR != .null) := by
        apply List.filter_congr; intro r _; exact test_not_isNull_col kR r
      simp only [tail, matchedGroups, R_eff, ↓reduceIte, List.cons_append,
        List.nil_append, tables_cons, Node.exec]
      change (matchedCountGrouping kR rCol).run (R.filter (test (.neg (.isNull (.col kR))))) =
        (matchedCountGrouping kR rCol).run (R.filter fun r => Row.atCol r kR != .null)
      rw [hf]
  have hleft_count :
      leftCountNode.exec db (DAG.read (tables db
        (.aggregate (DAG.globalGroup [.count]) 1 ::
         .aggregate outerHistogramGrouping 0 :: (tail ++ g)))) =
      [[Cell.num (L.length : ℚ)]] := by
    cases hs : staticLeftCount with
    | none =>
      have hread_l :
          DAG.read (tables db
            (.aggregate (DAG.globalGroup [.count]) 1 ::
             .aggregate outerHistogramGrouping 0 :: (tail ++ g))) (lIdx + lShift) = L := by
        cases needNotNullFilter with
        | false =>
          have h3 : lIdx + 3 = lIdx + (([Node.aggregate (DAG.globalGroup [.count]) 1,
              Node.aggregate outerHistogramGrouping 0] ++ tail).length) := by
            simp [tail]
          simpa [lShift, h3, List.cons_append] using
            read_append db ([Node.aggregate (DAG.globalGroup [.count]) 1,
              Node.aggregate outerHistogramGrouping 0] ++ tail) g lIdx
        | true =>
          have h4 : lIdx + 4 = lIdx + (([Node.aggregate (DAG.globalGroup [.count]) 1,
              Node.aggregate outerHistogramGrouping 0] ++ tail).length) := by
            simp [tail]
          simpa [lShift, h4, List.cons_append] using
            read_append db ([Node.aggregate (DAG.globalGroup [.count]) 1,
              Node.aggregate outerHistogramGrouping 0] ++ tail) g lIdx
      simp only [leftCountNode, leftCountNodeOf, hs, Node.exec, hread_l, globalCount_run]
    | some n =>
      have hn : n = L.length := hstat n hs
      simp only [leftCountNode, leftCountNodeOf, hs, Node.exec, hn]
  have hts_eq :
      buildHistogramNodes kR rCol lIdx rIdx needNotNullFilter staticLeftCount ++ g =
      .union true 5 0 ::
       .filter (.gt (.col 1) (.lit (.num 0))) 0 ::
       .project [.lit (.num 0), .call .subtract (.col 0) (.col 1)] 0 ::
       .join .inner (.const true) 0 1 ::
       leftCountNode ::
       .aggregate (DAG.globalGroup [.count]) 1 ::
       .aggregate outerHistogramGrouping 0 :: (tail ++ g) := by
    cases staticLeftCount <;>
      simp [buildHistogramNodes, tail, leftCountNode, leftCountNodeOf, lShift, List.append_assoc]
  unfold Replacement.result
  rw [hts_eq]
  set ts0 := tables db (tail ++ g)
  set ts1 := tables db (.aggregate outerHistogramGrouping 0 :: (tail ++ g))
  set ts2 := tables db (.aggregate (DAG.globalGroup [.count]) 1 ::
    .aggregate outerHistogramGrouping 0 :: (tail ++ g))
  set ts3 := tables db (leftCountNode ::
    .aggregate (DAG.globalGroup [.count]) 1 ::
    .aggregate outerHistogramGrouping 0 :: (tail ++ g))
  set ts4 := tables db (.join .inner (.const true) 0 1 :: leftCountNode ::
    .aggregate (DAG.globalGroup [.count]) 1 ::
    .aggregate outerHistogramGrouping 0 :: (tail ++ g))
  set ts5 := tables db (.project [.lit (.num 0), .call .subtract (.col 0) (.col 1)] 0 ::
    .join .inner (.const true) 0 1 :: leftCountNode ::
    .aggregate (DAG.globalGroup [.count]) 1 ::
    .aggregate outerHistogramGrouping 0 :: (tail ++ g))
  set ts6 := tables db (.filter (.gt (.col 1) (.lit (.num 0))) 0 ::
    .project [.lit (.num 0), .call .subtract (.col 0) (.col 1)] 0 ::
    .join .inner (.const true) 0 1 :: leftCountNode ::
    .aggregate (DAG.globalGroup [.count]) 1 ::
    .aggregate outerHistogramGrouping 0 :: (tail ++ g))
  have h1 : ts1 = matchedHist :: ts0 := by
    simp [ts1, ts0, tables_cons, Node.exec, htail_mg, matchedHist]
  have h2 : ts2 = [[Cell.num (matchedGroups.length : ℚ)]] :: ts1 := by
    change (Node.aggregate (DAG.globalGroup [.count]) 1).exec db (DAG.read ts1) :: ts1 = _
    congr 1
    rw [h1]
    change (DAG.globalGroup [.count]).run (DAG.read ts0 0) = _
    rw [htail_mg, globalCount_run]
  have h3 : ts3 = [[Cell.num (L.length : ℚ)]] :: ts2 := by
    simp only [ts3, tables_cons]
    exact congrArg (· :: ts2) hleft_count
  have h4 : ts4 = [[Cell.num (L.length : ℚ), Cell.num (matchedGroups.length : ℚ)]] :: ts3 := by
    change (Node.join .inner (.const true) 0 1).exec db (DAG.read ts3) :: ts3 = _
    congr 1
    rw [h3, h2]
    simp [Node.exec, DAG.read, joinRows, test, Pred.eval, Truth.accept]
  have h5 : ts5 = [[Cell.num 0, Cell.num (unmatchedCount : ℚ)]] :: ts4 := by
    change (Node.project [.lit (.num 0), .call .subtract (.col 0) (.col 1)] 0).exec db (DAG.read ts4) :: ts4 = _
    congr 1
    rw [h4]
    simp [Node.exec, DAG.read, project, Expr.eval, Row.atCol,
      subtract_nat_eval L.length matchedGroups.length hle, unmatchedCount]
  have h6 : ts6 =
      ([[Cell.num 0, Cell.num (unmatchedCount : ℚ)]] : Table).filter
        (test (.gt (.col 1) (.lit (.num 0)))) :: ts5 := by
    change (Node.filter (.gt (.col 1) (.lit (.num 0))) 0).exec db (DAG.read ts5) :: ts5 = _
    congr 1
    rw [h5]
    rfl
  rw [tables_cons]
  change (Node.union true 5 0).exec db (DAG.read ts6) = _
  simp only [Node.exec, setRows, ↓reduceIte]
  have hread5 : DAG.read ts6 5 = matchedHist := by
    rw [h6, h5, h4, h3, h2, h1]; rfl
  have hread0 : DAG.read ts6 0 =
      ([[Cell.num 0, Cell.num (unmatchedCount : ℚ)]] : Table).filter
        (test (.gt (.col 1) (.lit (.num 0)))) := by
    rw [h6]; rfl
  rw [hread5, hread0]
  simp only [List.filter_cons, List.filter_nil, test_gt_zero_nat]
  cases hu : (unmatchedCount == 0) with
  | true => simp
  | false => simp

/-- Node-level pattern matcher and rewriter for `factorLeftJoinHistogram`.
Supports chains of column-selecting `.project` (and transparent `.tableSpool`/`.exchange`/
trivial `.calc`) nodes between the outer/inner aggregates, between the inner aggregate and
the left join, above the left scan, and above the right scan/filter chain. -/
def matchAndRewrite (cfg : LeftJoinHistogramConfig) (g : Graph) (n : Node) : Replacement :=
  if !cfg.useExactCounts then .keep n
  else
    let fuel := g.length + 1
    match n with
    | .aggregate outerSpec midIdx =>
      match matchOuterHistogramGrouping outerSpec with
      | some outKey =>
        match resolveOuterInput g outKey midIdx fuel with
        | some innerIdx =>
          match prior g innerIdx with
          | .aggregate innerSpec innerChildIdx =>
            match matchInnerCountGrouping innerSpec with
            | some (kIdx, cIdx) =>
              match resolveInnerInput g kIdx cIdx innerChildIdx fuel with
              | some (kL, rColShifted, joinIdx) =>
                match prior g joinIdx with
                | .join (.left _) pred lIdx rIdx =>
                  match resolveLeftScan cfg.sources g lIdx kL fuel with
                  | some (leftName, lw, kLBase) =>
                    match matchLeftJoinEq lw kL pred with
                    | some (kR, _) =>
                      if decide (lw ≤ rColShifted) then
                        let rCol := rColShifted - lw
                        match resolveRightScan g rIdx kR rCol fuel with
                        | some (rightName, kRBase, rColBase) =>
                          if hasStrictPK cfg.constraints leftName kLBase &&
                             cfg.foreignKeys.hasFK rightName kRBase leftName kLBase &&
                             (cfg.constraints.nonNull rightName).contains rColBase then
                            let needNotNullFilter :=
                              !(cfg.constraints.nonNull rightName).contains kRBase
                            match cfg.certifiedExactCount leftName with
                            | some cnt =>
                              ⟨buildHistogramNodes kR rCol lIdx rIdx needNotNullFilter (some cnt), 0⟩
                            | none =>
                              if cfg.allowDynamicLeftCount then
                                ⟨buildHistogramNodes kR rCol lIdx rIdx needNotNullFilter none, 0⟩
                              else .keep n
                          else .keep n
                        | none => .keep n
                      else .keep n
                    | none => .keep n
                  | none => .keep n
                | _ => .keep n
              | none => .keep n
            | none => .keep n
          | _ => .keep n
        | none => .keep n
      | none => .keep n
    | _ => .keep n

private theorem keep_result_bagEq (db : DB) (g : Graph) (n : Node) :
    BagEq ((Replacement.keep n).result db g) (n.exec db (DAG.read (tables db g))) := by
  simp [Replacement.result, Replacement.keep, tables_cons, DAG.read, BagEq.refl]

/-- Certified conditional bag-preserving `DAG` expansion for left-join count histograms. -/
def leftJoinHistogramExpansion (cfg : LeftJoinHistogramConfig) :
    ConditionalBagExpansion cfg.holds where
  apply := matchAndRewrite cfg
  sound := by
    intro db hcfg g n
    unfold matchAndRewrite
    by_cases huse : cfg.useExactCounts = false
    · simp only [huse, Bool.not_false, ↓reduceIte]
      exact keep_result_bagEq db g n
    · have huse' : cfg.useExactCounts = true := by cases h : cfg.useExactCounts <;> simp_all
      simp only [huse', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases n with
      | aggregate outerSpec midIdx =>
        dsimp only
        cases hmOuter : matchOuterHistogramGrouping outerSpec with
        | none => exact keep_result_bagEq db g _
        | some outKey =>
          dsimp only
          have houterEq := matchOuterHistogramGrouping_sound hmOuter
          cases hresOuter : resolveOuterInput g outKey midIdx (g.length + 1) with
          | none => exact keep_result_bagEq db g _
          | some innerIdx =>
            dsimp only
            have houterRun :
                outerSpec.run (DAG.read (tables db g) midIdx) =
                  outerHistogramGrouping.run (DAG.read (tables db g) innerIdx) := by
              rw [houterEq]
              exact resolveOuterInput_sound db g (g.length + 1) outKey midIdx innerIdx hresOuter
            have hpriorInner : DAG.read (tables db g) innerIdx =
                (prior g innerIdx).exec db (DAG.read (tables db g)) := (prior_exec db g innerIdx).symm
            cases hpInner : prior g innerIdx with
            | aggregate innerSpec innerChildIdx =>
              rw [hpInner] at hpriorInner
              dsimp only
              cases hmInner : matchInnerCountGrouping innerSpec with
              | none => exact keep_result_bagEq db g _
              | some kc =>
                rcases kc with ⟨kIdx, cIdx⟩
                have hinnerEq : innerSpec = innerCountGrouping kIdx cIdx :=
                  matchInnerCountGrouping_sound hmInner
                dsimp only
                cases hresInner : resolveInnerInput g kIdx cIdx innerChildIdx (g.length + 1) with
                | none => exact keep_result_bagEq db g _
                | some resolved =>
                  rcases resolved with ⟨kL, rColShifted, joinIdx⟩
                  have hinnerRun :
                      (innerCountGrouping kIdx cIdx).run (DAG.read (tables db g) innerChildIdx) =
                        (innerCountGrouping kL rColShifted).run (DAG.read (tables db g) joinIdx) :=
                    resolveInnerInput_sound db g (g.length + 1) kIdx cIdx innerChildIdx
                      kL rColShifted joinIdx hresInner
                  dsimp only
                  have hpriorJoin : DAG.read (tables db g) joinIdx =
                      (prior g joinIdx).exec db (DAG.read (tables db g)) := (prior_exec db g joinIdx).symm
                  cases hpJoin : prior g joinIdx with
                  | join kind pred lIdx rIdx =>
                    rw [hpJoin] at hpriorJoin
                    cases kind with
                    | left rw =>
                      dsimp only
                      cases hlScan : resolveLeftScan cfg.sources g lIdx kL (g.length + 1) with
                      | none => exact keep_result_bagEq db g _
                      | some lInfo =>
                        rcases lInfo with ⟨leftName, lw, kLBase⟩
                        dsimp only
                        obtain ⟨hL_len_eq, hLlen, hL_kmap, hL_surj⟩ :=
                          resolveLeftScan_sound hcfg.1 g (g.length + 1) lIdx kL
                            leftName lw kLBase hlScan
                        cases hmEq : matchLeftJoinEq lw kL pred with
                        | none => exact keep_result_bagEq db g _
                        | some krPair =>
                          rcases krPair with ⟨kR, swapped⟩
                          dsimp only
                          split
                          · next hrShiftB =>
                            have hrShift : lw ≤ rColShifted := decide_eq_true_eq.mp hrShiftB
                            set rCol := rColShifted - lw
                            have hrCol_eq : lw + rCol = rColShifted := Nat.add_sub_of_le hrShift
                            cases hrScan : resolveRightScan g rIdx kR rCol (g.length + 1) with
                            | none => exact keep_result_bagEq db g _
                            | some rInfo =>
                              rcases rInfo with ⟨rightName, kRBase, rColBase⟩
                              dsimp only
                              split
                              · next hcond =>
                                simp only [Bool.and_eq_true] at hcond
                                rcases hcond with ⟨⟨hpkB, hfkB⟩, hrColB⟩
                                obtain ⟨hkL, hpred_eq⟩ := matchLeftJoinEq_sound hmEq
                                set L := DAG.read (tables db g) lIdx
                                set R := DAG.read (tables db g) rIdx
                                have hPK_base : StrictKey (db leftName) [kLBase] :=
                                  hasStrictPK_sound hcfg.2.1 hpkB
                                have hPK : StrictKey L [kL] := by
                                  unfold StrictKey
                                  simpa [L, hL_kmap] using hPK_base
                                have hR_rel := resolveRightScan_sound db g (g.length + 1)
                                  rIdx kR rCol rightName kRBase rColBase hrScan
                                have hFK_base : ForeignKeyOn (db rightName) kRBase (db leftName) kLBase :=
                                  ForeignKeys.hasFK_sound hcfg.2.2.1 hfkB
                                have hFK : ForeignKeyOn R kR L kL := by
                                  intro r hr hrnn
                                  obtain ⟨r₀, hr₀, heqK, _⟩ := hR_rel r hr
                                  have hr₀nn : Row.atCol r₀ kRBase ≠ .null := heqK ▸ hrnn
                                  obtain ⟨l₀, hl₀, hl₀eq⟩ := hFK_base r₀ hr₀ hr₀nn
                                  obtain ⟨l, hl, hleq⟩ := hL_surj l₀ hl₀
                                  exact ⟨l, hl, by rw [hleq, hl₀eq, ← heqK]⟩
                                have hRCol : NonNullOn R rCol := by
                                  intro r hr
                                  obtain ⟨r₀, hr₀, _, heqC⟩ := hR_rel r hr
                                  rw [heqC]
                                  exact hcfg.2.1.2.1 rightName rColBase
                                    (List.contains_iff_mem.mp hrColB) r₀ hr₀
                                have hjoin_norm :
                                    joinRows (.left rw) pred L R =
                                    joinRows (.left rw) (.eq (.col kL) (.col (lw + kR))) L R := by
                                  rcases hpred_eq with rfl | rfl
                                  · rfl
                                  · exact joinRows_left_eq_comm rw _ _ L R
                                have htarget_eq :
                                    (Node.aggregate outerSpec midIdx).exec db (DAG.read (tables db g)) =
                                    outerHistogramGrouping.run
                                      ((innerCountGrouping kL (lw + rCol)).run
                                        (joinRows (.left rw) (.eq (.col kL) (.col (lw + kR))) L R)) := by
                                  change outerSpec.run (DAG.read (tables db g) midIdx) = _
                                  rw [houterRun, hpriorInner]
                                  change outerHistogramGrouping.run
                                    (innerSpec.run (DAG.read (tables db g) innerChildIdx)) = _
                                  rw [hinnerEq, hinnerRun, hpriorJoin, hrCol_eq]
                                  exact congrArg (fun t => outerHistogramGrouping.run
                                    ((innerCountGrouping kL rColShifted).run t)) hjoin_norm
                                set needNotNullFilter :=
                                  !(cfg.constraints.nonNull rightName).contains kRBase
                                have hReff_eq :
                                    (if needNotNullFilter then R.filter fun r => Row.atCol r kR != .null else R) =
                                    R.filter fun r => Row.atCol r kR != .null := by
                                  cases hnn : needNotNullFilter with
                                  | true => rfl
                                  | false =>
                                    have hKR : NonNullOn R kR := by
                                      intro r hr
                                      obtain ⟨r₀, hr₀, heqK, _⟩ := hR_rel r hr
                                      rw [heqK]
                                      exact hcfg.2.1.2.1 rightName kRBase
                                        (by simpa [needNotNullFilter] using hnn) r₀ hr₀
                                    exact (List.filter_eq_self.mpr fun r hr =>
                                      by simp [bne_iff_ne, hKR r hr]).symm
                                have hle :
                                    ((matchedCountGrouping kR rCol).run
                                      (if needNotNullFilter then R.filter fun r => Row.atCol r kR != .null else R)).length ≤
                                    L.length := by
                                  rw [hReff_eq]
                                  exact matchedGroups_nullableFK_length_le hLlen hkL hPK hFK hRCol
                                have hmain := leftJoinHistogram_nullableFK_bagEq
                                  (rw := rw) hLlen hkL hPK hFK hRCol
                                dsimp only at hmain
                                cases hcnt : cfg.certifiedExactCount leftName with
                                | some cnt =>
                                  dsimp only
                                  have hstat : ∀ m, some cnt = some m → m = L.length := by
                                    intro m hm; injection hm with hcm; subst hcm
                                    rw [hL_len_eq]
                                    exact (LeftJoinHistogramConfig.certifiedExactCount_sound hcfg hcnt).symm
                                  have heval := buildHistogramNodes_eval db g kR rCol lIdx rIdx
                                    needNotNullFilter (some cnt) hstat hle
                                  dsimp only at heval
                                  rw [hReff_eq] at heval
                                  rw [heval, htarget_eq]
                                  exact hmain.symm
                                | none =>
                                  dsimp only
                                  split
                                  · have heval := buildHistogramNodes_eval db g kR rCol lIdx rIdx
                                      needNotNullFilter none (fun _ h => by cases h) hle
                                    dsimp only at heval
                                    rw [hReff_eq] at heval
                                    rw [heval, htarget_eq]
                                    exact hmain.symm
                                  · exact keep_result_bagEq db g _
                              · exact keep_result_bagEq db g _
                          · exact keep_result_bagEq db g _
                    | _ => exact keep_result_bagEq db g _
                  | _ => exact keep_result_bagEq db g _
            | _ => exact keep_result_bagEq db g _
      | _ => exact keep_result_bagEq db g _

/-- Multi-root conditional bag pass wrapping `leftJoinHistogramExpansion`. -/
def leftJoinHistogramPass (cfg : LeftJoinHistogramConfig) (atId : Option Nat := none) :
    ConditionalBagPass cfg.holds :=
  (leftJoinHistogramExpansion cfg).toConditionalBagPass "factor.left-join-histogram" atId

/-- Clean `DAG` rewrite helper applying left-join count-histogram factorization across a
`MultiRoot` plan (gated on `cfg.useExactCounts = true` and certified exact row counts). -/
def factorLeftJoinHistogram (cfg : LeftJoinHistogramConfig) (m : MultiRoot)
    (atId : Option Nat := none) : MultiRoot :=
  (leftJoinHistogramExpansion cfg).rebuild atId m

/-- End-to-end multi-root bag-refinement soundness for `factorLeftJoinHistogram`. -/
theorem factorLeftJoinHistogram_refines (cfg : LeftJoinHistogramConfig) (m : MultiRoot)
    (atId : Option Nat := none) :
    Refines cfg.holds .bag (factorLeftJoinHistogram cfg m atId) m :=
  (leftJoinHistogramExpansion cfg).rebuild_refines atId m

/-- Single-graph convenience helper for `factorLeftJoinHistogram`. -/
def factorLeftJoinHistogramGraph (cfg : LeftJoinHistogramConfig) (g : Graph) : Graph :=
  (factorLeftJoinHistogram cfg (.single g)).first

/-- Soundness of `factorLeftJoinHistogramGraph` as bag equivalence under `cfg.holds`. -/
theorem factorLeftJoinHistogramGraph_bagEq (cfg : LeftJoinHistogramConfig) (g : Graph) :
    RelUnder cfg.holds .bag
      (fun db => DAG.eval db (factorLeftJoinHistogramGraph cfg g))
      (fun db => DAG.eval db g) := by
  intro db hcfg
  have href := factorLeftJoinHistogram_refines cfg (.single g) none
  have hlen : (factorLeftJoinHistogram cfg (.single g) none).roots.length = 1 := by
    simpa [MultiRoot.single] using href.roots_length_eq
  have h0 := href.2 0 (by omega) db hcfg
  dsimp only
  rw [factorLeftJoinHistogramGraph, MultiRoot.eval_first]
  have heq : ((factorLeftJoinHistogram cfg (.single g) none).eval db).headD [] =
      (factorLeftJoinHistogram cfg (.single g) none).output 0 db := by
    cases he : (factorLeftJoinHistogram cfg (.single g) none).eval db with
    | nil =>
      have hl := MultiRoot.eval_length db (factorLeftJoinHistogram cfg (.single g) none)
      rw [he, hlen] at hl; simp at hl
    | cons x xs =>
      simp [MultiRoot.output, DAG.read, he]
  rw [heq]
  exact h0

/-- Opt-in gate guarantee: when `cfg.useExactCounts = false`, `matchAndRewrite` is a no-op. -/
theorem matchAndRewrite_disabled (cfg : LeftJoinHistogramConfig)
    (hdis : cfg.useExactCounts = false) (g : Graph) (n : Node) :
    matchAndRewrite cfg g n = .keep n := by
  simp [matchAndRewrite, hdis]

/-- Count before a left join. Unlike histogram elimination this keeps the
    parent lookup, so neither exact cardinality nor a foreign key is needed. -/
private def countProjection (kL lw : Nat) : List Expr :=
  [.col kL, .call (.coalesce .number) (.col (lw + 1)) (.lit (.num 0))]

private theorem groupedHits {R : Table} {l : Row} {lw kL kR rCol : Nat}
    (hl : l.length = lw) (hk : kL < lw) (hn : NonNullOn R rCol) :
    hitsOf lw kL 0 ((matchedCountGrouping kR rCol).run R) l =
      if (hitsOf lw kL kR R l).isEmpty then []
      else [[Row.atCol l kL, Cell.num ((hitsOf lw kL kR R l).length : ℚ)]] := by
  rw [matchedCountGrouping_run_eq hn]
  let keys := (R.map fun r => [Row.atCol r kR]).eraseDups
  let val := Row.atCol l kL
  let pack := fun k : Row => k ++ [Cell.num ((R.filter fun r => [Row.atCol r kR] == k).length : ℚ)]
  let keep := fun k : Row => test (.eq (.col kL) (.col (lw + 0))) (l ++ pack k)
  change (keys.map pack).filter _ = _
  rw [List.filter_map]
  have hmem (k : Row) : k ∈ keys ↔ ∃ r ∈ R, [Row.atCol r kR] = k := by
    unfold keys
    rw [SetEq.mem_eraseDups, List.mem_map]
  have hkeep (k : Row) (h : k ∈ keys) : keep k = true ↔ val ≠ .null ∧ [val] = k := by
    obtain ⟨r, _, rfl⟩ := (hmem k).mp h
    unfold keep
    rw [test_join_eq_iff hl hk]
    simp [val, pack, Row.atCol]
  split
  · next hempty =>
    have hnil : keys.filter keep = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro k h ht
      obtain ⟨r,hr,he⟩ := (hmem k).mp h
      obtain ⟨hnn,hv⟩ := (hkeep k h).mp ht
      have hm : r ∈ hitsOf lw kL kR R l :=
        List.mem_filter.mpr ⟨hr,(test_join_eq_iff hl hk).mpr ⟨hnn, by simpa using hv.trans he.symm⟩⟩
      rw [List.isEmpty_iff.mp hempty] at hm
      contradiction
    exact (congrArg (List.map pack) hnil).trans rfl
  · next hne =>
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (show hitsOf lw kL kR R l ≠ [] by
      intro he; simp [he] at hne)
    obtain ⟨hr, ht⟩ := List.mem_filter.mp hr
    obtain ⟨hnn,hv⟩ := (test_join_eq_iff hl hk).mp ht
    have hkval : [val] ∈ keys := (hmem _).mpr ⟨r,hr,by simp [val,hv]⟩
    have hsingle : keys.filter keep = [[val]] := by
      have hperm : (keys.filter keep).Perm [[val]] := by
        apply (List.perm_ext_iff_of_nodup ((SetEq.nodup_eraseDups _).filter _) (by simp)).mpr
        intro k
        rw [List.mem_filter, List.mem_singleton]
        constructor
        · exact fun ⟨h,hk⟩ => ((hkeep _ h).mp hk).2.symm
        · rintro rfl
          exact ⟨hkval,(hkeep _ hkval).mpr ⟨hnn,rfl⟩⟩
      simpa using hperm
    have hfilter : R.filter (fun r => [Row.atCol r kR] == [val]) = hitsOf lw kL kR R l := by
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      rw [test_join_eq_iff hl hk]
      simp [val, hnn]
      exact eq_comm
    change (keys.filter keep).map pack = _
    rw [hsingle]
    simp only [List.map_cons, List.map_nil, pack, hfilter]
    rfl

private theorem countBeforeJoin {L R : Table} {lw rw kL kR rCol : Nat}
    (hL : ∀ l ∈ L, l.length = lw) (hk : kL < lw) (hpk : StrictKey L [kL])
    (hn : NonNullOn R rCol) :
    BagEq ((joinRows (.left 2) (.eq (.col kL) (.col (lw + 0))) L
        ((matchedCountGrouping kR rCol).run R)).map (project (countProjection kL lw)))
      ((innerCountGrouping kL (lw + rCol)).run
        (joinRows (.left rw) (.eq (.col kL) (.col (lw + kR))) L R)) := by
  apply BagEq.symm
  apply BagEq.trans (innerCountGrouping_run_bagEq hL hk hpk hn)
  suffices (joinRows (.left 2) (.eq (.col kL) (.col (lw + 0))) L
        ((matchedCountGrouping kR rCol).run R)).map (project (countProjection kL lw)) =
      L.map fun l => [Row.atCol l kL, Cell.num ((hitsOf lw kL kR R l).length : ℚ)] by
    rw [this]; exact BagEq.refl _
  simp only [joinRows, limitRows, List.map_flatMap]
  have hmap (xs : Table) (f : Row → Row) : xs.map f = xs.flatMap (fun x => [f x]) := by
    induction xs <;> simp_all only [List.map_nil, List.flatMap_nil, List.map_cons, List.flatMap_cons,
      List.cons_append, List.nil_append]
  rw [hmap L]
  apply List.flatMap_congr
  intro l hl
  have hll := hL l hl
  have hkey : ∀ r, Row.atCol (l ++ r) kL = Row.atCol l kL :=
    fun _ => row_atCol_append_left (hll.symm ▸ hk)
  change (extend l (some 2) (hitsOf lw kL 0 ((matchedCountGrouping kR rCol).run R) l)).map _ = _
  rw [groupedHits hll hk hn]
  cases hitsOf lw kL kR R l with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, extend, List.map_cons, List.map_nil,
      countProjection, project, Expr.eval, hkey, row_atCol_append_right hll]
    rfl
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, extend, List.map_cons,
      List.map_nil, countProjection, project, Expr.eval, hkey, row_atCol_append_right hll]
    rfl

private def preCount (cfg : LeftJoinHistogramConfig) (g : Graph) (n : Node) : Replacement :=
  match n with
  | .aggregate spec i =>
    match matchInnerCountGrouping spec with
    | some (k,c) =>
      match resolveInnerInput g k c i (g.length + 1) with
      | some (kL,rc,j) =>
        match prior g j with
        | .join (.left _) pred l r =>
          match resolveLeftScan cfg.sources g l kL (g.length + 1) with
          | some (src,lw,base) =>
            match matchLeftJoinEq lw kL pred with
            | some (kR,_) =>
              match resolveRightScan g r kR (rc-lw) (g.length + 1) with
              | some (rhs,_,col) =>
                if decide (lw ≤ rc) && hasStrictPK cfg.constraints src base &&
                   (cfg.constraints.nonNull rhs).contains col then
                  ⟨[.project (countProjection kL lw) 0,
                    .join (.left 2) (.eq (.col kL) (.col (lw + 0))) (l+1) 0,
                    .aggregate (matchedCountGrouping kR (rc-lw)) r], 0⟩
                else .keep n
              | none => .keep n
            | none => .keep n
          | none => .keep n
        | _ => .keep n
      | none => .keep n
    | none => .keep n
  | _ => .keep n

/-- Fallback after histogram elimination for a unique left key and non-null counted column. -/
def preCountExpansion (cfg : LeftJoinHistogramConfig) : ConditionalBagExpansion cfg.holds where
  apply := preCount cfg
  sound := by
    intro db hcfg g n
    unfold preCount
    cases n with
    | aggregate spec i =>
      dsimp only
      cases hm : matchInnerCountGrouping spec with
      | none => exact keep_result_bagEq db g _
      | some kc =>
        obtain ⟨k,c⟩ := kc
        dsimp only
        cases hi : resolveInnerInput g k c i (g.length + 1) with
        | none => exact keep_result_bagEq db g _
        | some triple =>
          obtain ⟨kL,rc,j⟩ := triple
          dsimp only
          cases hj : prior g j with
          | join kind pred l r =>
            cases kind with
            | left rw =>
              dsimp only
              cases hl : resolveLeftScan cfg.sources g l kL (g.length + 1) with
              | none => exact keep_result_bagEq db g _
              | some leftInfo =>
                obtain ⟨src,lw,base⟩ := leftInfo
                dsimp only
                cases he : matchLeftJoinEq lw kL pred with
                | none => exact keep_result_bagEq db g _
                | some keyInfo =>
                  obtain ⟨kR,sw⟩ := keyInfo
                  dsimp only
                  cases hr : resolveRightScan g r kR (rc-lw) (g.length + 1) with
                  | none => exact keep_result_bagEq db g _
                  | some rightInfo =>
                    obtain ⟨rhs,kb,col⟩ := rightInfo
                    dsimp only
                    split
                    · next h =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                      obtain ⟨⟨hshift,hpk⟩,hn⟩ := h
                      obtain ⟨_,hlen,hmap,_⟩ := resolveLeftScan_sound hcfg.1 g _ _ _ _ _ _ hl
                      have hkey : StrictKey (DAG.read (tables db g) l) [kL] := by
                        unfold StrictKey
                        simpa [hmap] using hasStrictPK_sound hcfg.2.1 hpk
                      have hnn : NonNullOn (DAG.read (tables db g) r) (rc-lw) := by
                        intro x hx
                        obtain ⟨y,hy,_,hcol⟩ := resolveRightScan_sound db g _ _ _ _ _ _ _ hr x hx
                        rw [hcol]
                        exact hcfg.2.1.2.1 rhs col (List.contains_iff_mem.mp hn) y hy
                      obtain ⟨hk,hpred⟩ := matchLeftJoinEq_sound he
                      have hj' := (prior_exec db g j).symm
                      rw [hj] at hj'
                      have hproof := countBeforeJoin (rw := rw) (kR := kR) hlen hk hkey hnn
                      rw [Nat.add_sub_of_le hshift] at hproof
                      change BagEq _ (spec.run (DAG.read (tables db g) i))
                      rw [matchInnerCountGrouping_sound hm, resolveInnerInput_sound db g _ _ _ _ _ _ _ hi, hj']
                      simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
                        Node.exec, DAG.read]
                      rcases hpred with rfl | rfl
                      · exact hproof
                      · rw [joinRows_left_eq_comm rw (.col (lw + kR)) (.col kL)]; exact hproof
                    · exact keep_result_bagEq db g _
            | _ => exact keep_result_bagEq db g _
          | _ => exact keep_result_bagEq db g _
    | _ => exact keep_result_bagEq db g _

/-- With no key constraint, preserve duplicate left rows by retaining their
    multiplicity. The right input counts only non-null measure rows. -/
private def parentMultiplicity (k : Nat) : Grouping :=
  { keys := [.col k], calls := [{ fn := .count }] }

private def weightedCount : List Expr :=
  [.col 0, .mul (.col 1) (.call (.coalesce .number) (.col 3) (.lit (.num 0)))]

private def counted (R : Table) (c : Nat) := R.filter (test (.neg (.isNull (.col c))))

private theorem countedNN (R : Table) (c : Nat) : NonNullOn (counted R c) c := by
  intro x hx
  have h := (List.mem_filter.mp hx).2
  rw [test_not_isNull_col] at h
  exact bne_iff_ne.mp h

private theorem presentHits {l : Row} (R : Table) (rw k r c : Nat) :
    ((extend l (some rw) (hitsOf l.length k r R l)).filter
      (fun row => Row.atCol row (l.length + c) != .null)).length =
      (hitsOf l.length k r (counted R c) l).length := by
  have he : hitsOf l.length k r (counted R c) l =
      (hitsOf l.length k r R l).filter (fun y => Row.atCol y c != .null) := by
    simp only [hitsOf, counted, List.filter_filter]
    apply List.filter_congr
    intro y _
    rw [test_not_isNull_col, Bool.and_comm]
  rw [he]
  cases hitsOf l.length k r R l with
  | nil => simp [extend, row_atCol_append_replicate_null (show l.length = l.length from rfl)]
  | cons r rs =>
    simp only [extend,List.filter_map,Function.comp_def,
      row_atCol_append_right (show l.length = l.length from rfl),List.length_map]

private theorem weightedLength {L R : Table} {lw k : Nat} (rw r c : Nat) (v : Cell)
    (hk : k < lw) (hL : ∀ l ∈ L, l.length = lw) :
    (((joinRows (.left rw) (.eq (.col k) (.col (lw + r))) L R).filter
        (fun x => [Row.atCol x k] == [v])).filter
        (fun x => Row.atCol x (lw + c) != .null)).length =
      (L.filter fun l => [Row.atCol l k] == [v]).length *
        (hitsOf 2 0 r (counted R c) [v,.num 0]).length := by
  induction L with
  | nil => simp [joinRows]
  | cons l ls ih =>
    have hl := hL l (by simp)
    have hi := ih (fun x hx => hL x (by simp [hx]))
    let rows := extend l (some rw) (hitsOf lw k r R l)
    have hf : rows.filter (fun x => [Row.atCol x k] == [v]) =
        rows.filter (fun _ => [Row.atCol l k] == [v]) := by
      apply List.filter_congr
      intro y hy
      rw [extend_left_atCol_left hl hk hy]
    change (((rows ++ joinRows (.left rw) (.eq (.col k) (.col (lw + r))) ls R).filter
        (fun x => [Row.atCol x k] == [v])).filter _).length = _
    rw [List.filter_append, List.filter_append, List.length_append, hi, hf, List.filter_cons]
    by_cases he : Row.atCol l k = v
    · have hh : hitsOf lw k r (counted R c) l = hitsOf 2 0 r (counted R c) [v,.num 0] := by
        apply List.filter_congr
        intro x _
        apply Bool.eq_iff_iff.mpr
        rw [test_join_eq_iff hl hk, test_join_eq_iff (by rfl) (by decide), he]
        rfl
      have hc : (rows.filter (fun x => Row.atCol x (lw+c) != .null)).length =
          (hitsOf 2 0 r (counted R c) [v,.num 0]).length := by
        rw [← hh]
        unfold rows
        subst lw
        exact presentHits R rw k r c
      simp [he, hc, Nat.succ_mul, Nat.add_comm, Nat.add_mul]
    · simp [he]

private theorem weightedPreCount {L R : Table} {lw k : Nat} (rw r c : Nat)
    (hk : k < lw) (hL : ∀ l ∈ L, l.length = lw) :
    BagEq ((joinRows (.left 2) (.eq (.col 0) (.col 2)) ((parentMultiplicity k).run L)
      ((matchedCountGrouping r c).run (counted R c))).map (project weightedCount))
      ((innerCountGrouping k (lw + c)).run
        (joinRows (.left rw) (.eq (.col k) (.col (lw+r))) L R)) := by
  let joined := joinRows (.left rw) (.eq (.col k) (.col (lw+r))) L R
  let ks := (L.map fun l => [Row.atCol l k]).eraseDups
  have hperm : ks.Perm ((joined.map fun x => [Row.atCol x k]).eraseDups) := by
    apply (List.perm_ext_iff_of_nodup (SetEq.nodup_eraseDups _) (SetEq.nodup_eraseDups _)).mpr
    intro key
    simp only [ks, SetEq.mem_eraseDups, List.mem_map, joined, joinRows, limitRows, List.mem_flatMap]
    constructor
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨y,hy⟩ := extend_left_nonempty l rw (hitsOf lw k r R l)
      exact ⟨y,⟨l,hl,hy⟩, by rw [extend_left_atCol_left (hL l hl) hk hy]⟩
    · rintro ⟨y,⟨l,hl,hy⟩,rfl⟩
      exact ⟨l,hl,by rw [extend_left_atCol_left (hL l hl) hk hy]⟩
  rw [innerCountGrouping, singleKey_grouping_run]
  apply BagEq.symm
  apply BagEq.trans (hperm.symm.map _)
  simp only [parentMultiplicity, singleKey_grouping_run, joinRows, limitRows, List.map_flatMap,
    List.flatMap_map]
  have hmap (xs : Table) (f : Row → Row) : xs.map f = xs.flatMap (fun x => [f x]) := by
    induction xs <;> simp_all only [List.map_nil, List.flatMap_nil, List.map_cons, List.flatMap_cons,
      List.cons_append, List.nil_append]
  rw [hmap ks]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (SetEq.mem_eraseDups.mp ha)
  let v := Row.atCol l k
  let n := (L.filter fun x => [Row.atCol x k] == [v]).length
  rw [countExpr_agg_run, count_agg_run]
  simp only [Expr.eval]
  have hw := weightedLength (R := R) rw r c v hk hL
  simp only [joinRows, limitRows, v] at hw
  rw [hw]
  let z : Row := [v,.num (n : ℚ)]
  have hs := groupedHits (l := z) (lw := 2) (kL := 0) (kR := r) rfl (by decide) (countedNN R c)
  have hh : hitsOf 2 0 r (counted R c) z = hitsOf 2 0 r (counted R c) [v,.num 0] := by
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    rw [test_join_eq_iff (l := z) (lw := 2) (kL := 0) rfl (by decide),
      test_join_eq_iff (l := [v,.num 0]) (lw := 2) (kL := 0) rfl (by decide)]
    rfl
  rw [hh] at hs
  change [[v,.num ((n * (hitsOf 2 0 r (counted R c) [v,.num 0]).length : Nat) : ℚ)]] =
    (extend z (some 2) (hitsOf 2 0 0 ((matchedCountGrouping r c).run (counted R c)) z)).map _
  rw [hs, Nat.cast_mul]
  cases hitsOf 2 0 r (counted R c) [v,.num 0] <;> rfl


/-- A costed alternative for ordinary tables with no uniqueness or not-null
    evidence. Group each input once and multiply counts of matching keys. -/
def weightedCountExpansion : BagExpansion where
  apply g n := match n with
    | .aggregate spec i =>
      match matchInnerCountGrouping spec with
      | some (k,c) =>
        match resolveInnerInput g k c i (g.length + 1) with
        | some (kL,rc,j) =>
          match prior g j with
          | .join (.left _) pred l r =>
            match DAG.read (tabulate rowWidthProperty.derive g) l with
            | some lw =>
              match matchLeftJoinEq lw kL pred with
              | some (kR,_) =>
                if lw ≤ rc then
                  ⟨[.project weightedCount 0,
                    .join (.left 2) (.eq (.col 0) (.col 2)) 0 1,
                    .aggregate (parentMultiplicity kL) (l+2),
                    .aggregate (matchedCountGrouping kR (rc-lw)) 0,
                    .filter (.neg (.isNull (.col (rc-lw)))) r], 0⟩
                else .keep n
              | none => .keep n
            | none => .keep n
          | _ => .keep n
        | none => .keep n
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    cases n <;> try exact keep_result_bagEq db g _
    case aggregate spec i =>
      dsimp only
      split
      · next k c hm =>
        split
        · next kL rc j hi =>
          split
          · next rw pred l r hj =>
            split
            · next lw hw =>
              split
              · next kR _ he =>
                split
                · next hshift =>
                  obtain ⟨hk,hpred⟩ := matchLeftJoinEq_sound he
                  have hlen := rowWidthProperty.correct db trivial g l lw hw
                  have hj' := (prior_exec db g j).symm
                  rw [hj] at hj'
                  have hproof := weightedPreCount (R := DAG.read (tables db g) r)
                    rw kR (rc-lw) hk hlen
                  rw [Nat.add_sub_of_le hshift] at hproof
                  change BagEq _ (spec.run (DAG.read (tables db g) i))
                  rw [matchInnerCountGrouping_sound hm, resolveInnerInput_sound db g _ _ _ _ _ _ _ hi, hj']
                  simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
                    Node.exec, DAG.read]
                  rcases hpred with rfl | rfl
                  · exact hproof
                  · rw [joinRows_left_eq_comm rw (.col (lw + kR)) (.col kL)]; exact hproof
                · exact keep_result_bagEq db g _
              · exact keep_result_bagEq db g _
            · exact keep_result_bagEq db g _
          · exact keep_result_bagEq db g _
        · exact keep_result_bagEq db g _
      · exact keep_result_bagEq db g _

end SummonDB.Factorization.LeftJoinHistogram
