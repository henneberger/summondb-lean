import SummonDB.Statistics.Frequency.Ranges

namespace SummonDB.Statistics

/-!
### Exact Equi-Join Fan-Out and Self-Join Skew Laws
-/

private theorem atCol_append_left {a b : Row} {i : Nat} (hi : i < a.length) :
    Row.atCol (a ++ b) i = Row.atCol a i := by
  simp [Row.atCol, List.getElem?_append_left hi]

private theorem atCol_append_right {a b : Row} {i : Nat} :
    Row.atCol (a ++ b) (a.length + i) = Row.atCol b i := by
  simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right a.length i)]

private theorem test_equijoin_row {a b : Row} {w1 c1 c2 : Nat}
    (hlen : a.length = w1) (hc1 : c1 < w1) :
    test (.eq (.col c1) (.col (w1 + c2))) (a ++ b) =
      test (.eq (.col c2) (.lit (Row.atCol a c1))) b := by
  have h1 : Row.atCol (a ++ b) c1 = Row.atCol a c1 := atCol_append_left (hlen ▸ hc1)
  have h2 : Row.atCol (a ++ b) (w1 + c2) = Row.atCol b c2 := by
    rw [← hlen]; exact atCol_append_right
  simp only [test, Pred.eval, Expr.eval, h1, h2, Cell.sqlEq, Truth.accept]
  by_cases ha : Row.atCol a c1 = .null <;> by_cases hb : Row.atCol b c2 = .null
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, or_self, ↓reduceIte, Option.getD_some]
    by_cases heq : Row.atCol a c1 = Row.atCol b c2
    · simp [heq]
    · have hne : Row.atCol b c2 ≠ Row.atCol a c1 := Ne.symm heq
      simp [heq, hne]

/-- Exact inner equi-join cardinality equals the inner product of the two exact non-NULL
frequency maps. -/
theorem inner_equijoin_length (l r : Table) (w1 c1 c2 : Nat)
    (hw1 : ∀ a ∈ l, a.length = w1) (hc1 : c1 < w1) :
    (joinRows .inner (.eq (.col c1) (.col (w1 + c2))) l r).length =
      freqInnerProduct (collectFreqs l c1) (collectFreqs r c2) := by
  unfold joinRows
  simp only
  have hstep :
      (((l.flatMap fun a => r.map (a ++ ·)).filter (test (.eq (.col c1) (.col (w1 + c2)))))).length =
      (l.map fun a => freqLookup (collectFreqs r c2) (Row.atCol a c1)).sum := by
    induction l with
    | nil => simp
    | cons a ls ih =>
      have ha : a.length = w1 := hw1 a (List.mem_cons_self ..)
      have hls : ∀ x ∈ ls, x.length = w1 := fun x hx => hw1 x (List.mem_cons_of_mem _ hx)
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons]
      rw [ih hls]
      congr 1
      rw [List.filter_map, List.length_map]
      have hcongr :
          r.filter (test (.eq (.col c1) (.col (w1 + c2))) ∘ (a ++ ·)) =
          r.filter (test (.eq (.col c2) (.lit (Row.atCol a c1)))) := by
        apply List.filter_congr
        intro b _
        exact test_equijoin_row ha hc1
      rw [hcongr]
      exact filter_eq_length r c2 (Row.atCol a c1)
  rw [hstep]
  have hnull_zero : freqLookup (collectFreqs r c2) .null = 0 := by
    rw [collectFreqs_lookup]; simp
  have hfilter_nonnull :
      ∀ l' : Table,
        (l'.map fun a => freqLookup (collectFreqs r c2) (Row.atCol a c1)).sum =
        ((nonNullCells l' c1).map (freqLookup (collectFreqs r c2))).sum := by
    intro l'
    unfold nonNullCells columnCells
    induction l' with
    | nil => simp
    | cons a ls ih =>
      simp only [List.map_cons, List.filter_cons, List.sum_cons]
      by_cases h : Row.atCol a c1 = .null
      · simp [h, hnull_zero, ih]
      · have hne : (Row.atCol a c1 != .null) = true := by simp [h]
        simp [hne, ih]
  rw [hfilter_nonnull l]
  exact sum_map_eq_sum_buildFreqTable (nonNullCells l c1) (freqLookup (collectFreqs r c2))

/-- Exact self-join inner equi-join cardinality equals `∑ fᵢ²`. -/
theorem self_equijoin_length (t : Table) (w c : Nat)
    (hw : ∀ a ∈ t, a.length = w) (hc : c < w) :
    (joinRows .inner (.eq (.col c) (.col (w + c))) t t).length =
      sumSqFreq (collectFreqs t c) := by
  rw [inner_equijoin_length t t w c c hw hc]
  exact freqInnerProduct_self (collectFreqs_nodup t c)

/-- Fundamental skew lower bound on self-join cardinality:
`nonNullCount² ≤ nonNullNDV * selfJoinRows`. -/
theorem self_equijoin_skew_lower_bound (t : Table) (w c : Nat)
    (hw : ∀ a ∈ t, a.length = w) (hc : c < w) :
    nonNullCount t c * nonNullCount t c ≤
      nonNullNDV t c * (joinRows .inner (.eq (.col c) (.col (w + c))) t t).length := by
  rw [self_equijoin_length t w c hw hc, ← collectFreqs_sum t c]
  exact sq_freqSum_le_length_mul_sumSqFreq (collectFreqs t c)

/-- Exact semijoin equi-join cardinality equals `freqSemiCount`. -/
theorem semi_equijoin_length (l r : Table) (w1 c1 c2 : Nat)
    (hw1 : ∀ a ∈ l, a.length = w1) (hc1 : c1 < w1) :
    (joinRows .semi (.eq (.col c1) (.col (w1 + c2))) l r).length =
      freqSemiCount (collectFreqs l c1) (collectFreqs r c2) := by
  unfold joinRows
  simp only [limitRows]
  have hstep :
      (l.filter fun a => !(r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty).length =
      ((nonNullCells l c1).map fun v => if 0 < freqLookup (collectFreqs r c2) v then 1 else 0).sum := by
    unfold nonNullCells columnCells
    induction l with
    | nil => simp
    | cons a ls ih =>
      have ha : a.length = w1 := hw1 a (List.mem_cons_self ..)
      have hls : ∀ x ∈ ls, x.length = w1 := fun x hx => hw1 x (List.mem_cons_of_mem _ hx)
      have hcongr :
          (r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)) =
          r.filter (test (.eq (.col c2) (.lit (Row.atCol a c1)))) := by
        apply List.filter_congr
        intro b _
        exact test_equijoin_row ha hc1
      have hnonempty :
          (!(r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty) =
          decide (0 < freqLookup (collectFreqs r c2) (Row.atCol a c1)) := by
        rw [hcongr]
        have hlen := filter_eq_length r c2 (Row.atCol a c1)
        cases hf : r.filter (test (.eq (.col c2) (.lit (Row.atCol a c1)))) with
        | nil =>
          rw [hf] at hlen
          simp [← hlen]
        | cons x xs =>
          rw [hf] at hlen
          simp [← hlen]
      simp only [List.filter_cons, List.map_cons, hnonempty]
      by_cases hnull : Row.atCol a c1 = .null
      · have hzero : freqLookup (collectFreqs r c2) .null = 0 := by
          rw [collectFreqs_lookup]; simp
        simp [hnull, hzero, ih hls]
      · have hne : (Row.atCol a c1 != .null) = true := by simp [hnull]
        by_cases hpos : 0 < freqLookup (collectFreqs r c2) (Row.atCol a c1)
        · simp [hne, hpos, ih hls]
          omega
        · simp [hne, hpos, ih hls]
  rw [hstep, sum_map_eq_sum_buildFreqTable]
  change ((collectFreqs l c1).map fun p => p.2 * if 0 < freqLookup (collectFreqs r c2) p.1 then 1 else 0).sum =
    freqSemiCount (collectFreqs l c1) (collectFreqs r c2)
  unfold freqSemiCount
  induction (collectFreqs l c1) with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih]
    by_cases h : 0 < freqLookup (collectFreqs r c2) p.1
    · simp [h]
    · simp [h]

/-- Exact antijoin equi-join cardinality is `l.length - freqSemiCount`. -/
theorem anti_equijoin_length (l r : Table) (w1 c1 c2 : Nat)
    (hw1 : ∀ a ∈ l, a.length = w1) (hc1 : c1 < w1) :
    (joinRows .anti (.eq (.col c1) (.col (w1 + c2))) l r).length =
      l.length - freqSemiCount (collectFreqs l c1) (collectFreqs r c2) := by
  rw [← semi_equijoin_length l r w1 c1 c2 hw1 hc1]
  unfold joinRows
  simp only [limitRows]
  have hsum :
      ∀ l' : Table,
        (l'.filter fun a => (r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty).length +
        (l'.filter fun a => !(r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty).length =
        l'.length := by
    intro l'
    induction l' with
    | nil => simp
    | cons a ls ih =>
      simp only [List.filter_cons, List.length_cons]
      cases (r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty <;>
        simp <;> omega
  have := hsum l
  omega

end SummonDB.Statistics
