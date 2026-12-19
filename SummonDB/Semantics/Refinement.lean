import SummonDB.Semantics.NullLaws
import SummonDB.Semantics.Observation
import SummonDB.Semantics.Evaluation

namespace SummonDB

/-!
# Compositional Operator Observation and Refinement Laws

Provides:
1. Exact-sequence, bag, and set laws for `filter`, `project`, `matchBag`, `setRows`,
   `joinRows`, `Aggregate.eval`, `AggCall.run`, `Grouping.run`, `updateRows`,
   `Modification.run`, `orderRows`, `unnest`, and `Iteration.run`.
2. Executable classifiers `DAG.Node.preservesBag`, `DAG.Node.preservesSet`, and
   `DAG.Node.orderSensitive` with full soundness proofs for `DAG.Node.exec`.
3. Compositional `RelUnder` lifting lemmas for assumption-conditioned passes.
4. Machine-checked counterexample theorems showing why a bag proof alone cannot
   discharge order-sensitive consumers (and why a set proof cannot discharge bag-sensitive ones).
-/

/-! ## 1. Filter compositional laws -/

namespace FilterLaws

@[simp] theorem filter_const_true (t : Table) :
    t.filter (test (.const true)) = t := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [test, Pred.eval, ih]

@[simp] theorem filter_const_false (t : Table) :
    t.filter (test (.const false)) = [] := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [test, Pred.eval, ih]

@[simp] theorem filter_unknown (t : Table) :
    t.filter (test .unknown) = [] := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [test, Pred.eval, ih]

@[simp] theorem filter_neg_unknown (t : Table) :
    t.filter (test (.neg .unknown)) = [] := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [test, Pred.eval, ih]

theorem filter_and (a b : Pred) (t : Table) :
    (t.filter (test a)).filter (test b) = t.filter (test (.and a b)) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, test_and]
    cases ha : test a x <;> cases hb : test b x <;> simp [ih, ha, hb]

theorem filter_comm (a b : Pred) (t : Table) :
    (t.filter (test a)).filter (test b) = (t.filter (test b)).filter (test a) := by
  rw [filter_and, filter_and]
  congr 1
  funext r
  simp only [test, Pred.eval_and_comm]

theorem filter_idem (p : Pred) (t : Table) :
    (t.filter (test p)).filter (test p) = t.filter (test p) := by
  rw [filter_and]
  congr 1
  funext r
  simp [test, Pred.eval]

theorem filter_congr {p q : Pred} {t : Table} (h : ∀ r ∈ t, test p r = test q r) :
    t.filter (test p) = t.filter (test q) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, h x (by simp)]
    rw [ih fun r hr => h r (by simp [hr])]

theorem filter_append (p : Pred) (t₁ t₂ : Table) :
    (t₁ ++ t₂).filter (test p) = t₁.filter (test p) ++ t₂.filter (test p) :=
  List.filter_append t₁ t₂

/-- Exact-sequence filter pushdown through projection via column substitution. -/
theorem filter_project (p : Pred) (es : List Expr) (t : Table) :
    (t.map (project es)).filter (test p) =
      (t.filter (test (p.mapExpr (Expr.substCols es)))).map (project es) := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, Pred.test_substCols]
    cases test p (project es r) <;> simp [ih]

private theorem filter_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α]
    (p : α → Bool) (xs acc : List α) :
    (List.eraseDups.loop xs acc).filter p =
      List.eraseDups.loop (xs.filter p) (acc.filter p) := by
  induction xs generalizing acc with
  | nil =>
    simp [List.eraseDups.loop, List.filter_reverse]
  | cons a as ih =>
    rw [List.eraseDups.loop]
    simp only [List.filter_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte]
      rw [List.eraseDups.loop]
      have helem : (acc.filter p).elem a = acc.elem a := by
        apply Bool.eq_iff_iff.mpr
        simp [List.elem_iff, List.mem_filter, hpa]
      rw [helem]
      cases acc.elem a
      · simp only [ih (a :: acc), List.filter_cons, hpa, ↓reduceIte]
      · exact ih acc
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpa', Bool.false_eq_true, ↓reduceIte]
      cases acc.elem a
      · simp only [ih (a :: acc), List.filter_cons, hpa', Bool.false_eq_true, ↓reduceIte]
      · exact ih acc

/-- Exact-sequence commutation of `filter` and `eraseDups`. -/
theorem filter_eraseDups (p : Row → Bool) (t : Table) :
    t.eraseDups.filter p = (t.filter p).eraseDups := by
  simpa [List.eraseDups] using filter_eraseDups_loop p t []

theorem filter_bag_congr (p : Pred) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (t₁.filter (test p)) (t₂.filter (test p)) :=
  BagEq.filter (test p) h

theorem filter_set_congr (p : Pred) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (t₁.filter (test p)) (t₂.filter (test p)) :=
  SetEq.filter (test p) h

end FilterLaws

/-! ## 2. Set-operation (`matchBag`, `setRows`) count and equivalence laws -/

private theorem count_erase_row (r : Table) (a x : Row) :
    (r.erase a).count x = if x = a then r.count x - 1 else r.count x := by
  induction r with
  | nil =>
    by_cases h : x = a <;> simp [h]
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hya : y = a
    · subst hya
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        simp [List.count_cons]
      · simp [hxy, List.count_cons, beq_false_of_ne (Ne.symm hxy)]
    · have hbeq : (y == a) = false := beq_false_of_ne hya
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.count_cons, ih]
      by_cases hxy : x = y
      · subst hxy
        have hxa : x ≠ a := hya
        simp [hxa]
      · have hbeq2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
        simp [hbeq2]

/-- Exact multiset multiplicity of `matchBag true` (bag intersection): `min (l.count x) (r.count x)`. -/
theorem count_matchBag_true (l r : Table) (x : Row) :
    (matchBag true l r).count x = min (l.count x) (r.count x) := by
  induction l generalizing r with
  | nil => simp [matchBag]
  | cons a as ih =>
    unfold matchBag
    by_cases hxa : x = a
    · subst hxa
      by_cases hmem : x ∈ r
      · have hcont : r.contains x = true := List.contains_iff_mem.mpr hmem
        have hpos : 0 < r.count x := List.count_pos_iff.mpr hmem
        simp only [hcont, beq_self_eq_true, ↓reduceIte, List.count_cons, ih, count_erase_row]
        omega
      · have hcont : r.contains x = false := by
          cases hc : r.contains x
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hmem
        have hzero : r.count x = 0 := List.count_eq_zero.mpr hmem
        simp [hmem, hcont, List.count_cons, ih, count_erase_row, hzero]
    · have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
      have herase : (r.erase a).count x = r.count x := by
        rw [count_erase_row]; simp [hxa]
      cases hcont : r.contains a
      · simp [List.count_cons, hbeq, ih, herase]
      · simp [List.count_cons, hbeq, ih, herase]

/-- Exact multiset multiplicity of `matchBag false` (bag difference): `l.count x - r.count x`. -/
theorem count_matchBag_false (l r : Table) (x : Row) :
    (matchBag false l r).count x = l.count x - r.count x := by
  induction l generalizing r with
  | nil => simp [matchBag]
  | cons a as ih =>
    unfold matchBag
    by_cases hxa : x = a
    · subst hxa
      by_cases hmem : x ∈ r
      · have hcont : r.contains x = true := List.contains_iff_mem.mpr hmem
        have hpos : 0 < r.count x := List.count_pos_iff.mpr hmem
        simp only [hcont, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, List.count_cons,
          beq_self_eq_true, ih, count_erase_row]
        omega
      · have hcont : r.contains x = false := by
          cases hc : r.contains x
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hmem
        have hzero : r.count x = 0 := List.count_eq_zero.mpr hmem
        simp only [hcont, beq_self_eq_true, ↓reduceIte, List.count_cons, ih, count_erase_row,
          hzero]
        omega
    · have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
      have herase : (r.erase a).count x = r.count x := by
        rw [count_erase_row]; simp [hxa]
      cases hcont : r.contains a
      · simp [List.count_cons, hbeq, ih, herase]
      · simp [List.count_cons, hbeq, ih, herase]

theorem matchBag_bag_congr (keep : Bool) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : BagEq r₁ r₂) :
    BagEq (matchBag keep l₁ r₁) (matchBag keep l₂ r₂) := by
  rw [BagEq.iff_count]
  intro x
  have hlc := BagEq.iff_count.mp hl x
  have hrc := BagEq.iff_count.mp hr x
  cases keep
  · rw [count_matchBag_false, count_matchBag_false, hlc, hrc]
  · rw [count_matchBag_true, count_matchBag_true, hlc, hrc]

theorem mem_matchBag_true (l r : Table) (x : Row) :
    x ∈ matchBag true l r ↔ x ∈ l ∧ x ∈ r := by
  rw [← List.count_pos_iff, count_matchBag_true, Nat.lt_min, List.count_pos_iff, List.count_pos_iff]

theorem intersect_set_congr {l₁ l₂ r₁ r₂ : Table}
    (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    SetEq (matchBag true l₁ r₁) (matchBag true l₂ r₂) := by
  intro x
  rw [mem_matchBag_true, mem_matchBag_true, hl x, hr x]

theorem count_nodup_eq_ite {t : Table} (hnd : t.Nodup) (x : Row) :
    t.count x = if x ∈ t then 1 else 0 := by
  induction t with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    by_cases hxa : x = a
    · subst hxa
      have hzero : as.count x = 0 := List.count_eq_zero.mpr ha
      simp [List.count_cons, hzero]
    · have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
      simp [List.count_cons, hbeq, ih has, hxa]

theorem intersect_distinct_set_to_bag {l₁ l₂ r₁ r₂ : Table}
    (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (matchBag true (setRows false l₁) r₁) (matchBag true (setRows false l₂) r₂) := by
  rw [BagEq.iff_count]
  intro x
  rw [count_matchBag_true, count_matchBag_true]
  simp only [setRows, Bool.false_eq_true, ↓reduceIte]
  rw [count_nodup_eq_ite (SetEq.nodup_eraseDups l₁),
      count_nodup_eq_ite (SetEq.nodup_eraseDups l₂)]
  simp only [SetEq.mem_eraseDups, hl x]
  by_cases hxl : x ∈ l₂
  · simp only [hxl, ↓reduceIte]
    by_cases hxr : x ∈ r₂
    · have h1 : 0 < r₁.count x := List.count_pos_iff.mpr ((hr x).mpr hxr)
      have h2 : 0 < r₂.count x := List.count_pos_iff.mpr hxr
      omega
    · have h1 : r₁.count x = 0 := List.count_eq_zero.mpr (fun h => hxr ((hr x).mp h))
      have h2 : r₂.count x = 0 := List.count_eq_zero.mpr hxr
      omega
  · simp [hxl]

theorem minus_distinct_set_to_bag {l₁ l₂ r₁ r₂ : Table}
    (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (matchBag false (setRows false l₁) r₁) (matchBag false (setRows false l₂) r₂) := by
  rw [BagEq.iff_count]
  intro x
  rw [count_matchBag_false, count_matchBag_false]
  simp only [setRows, Bool.false_eq_true, ↓reduceIte]
  rw [count_nodup_eq_ite (SetEq.nodup_eraseDups l₁),
      count_nodup_eq_ite (SetEq.nodup_eraseDups l₂)]
  simp only [SetEq.mem_eraseDups, hl x]
  by_cases hxl : x ∈ l₂
  · simp only [hxl, ↓reduceIte]
    by_cases hxr : x ∈ r₂
    · have h1 : 0 < r₁.count x := List.count_pos_iff.mpr ((hr x).mpr hxr)
      have h2 : 0 < r₂.count x := List.count_pos_iff.mpr hxr
      omega
    · have h1 : r₁.count x = 0 := List.count_eq_zero.mpr (fun h => hxr ((hr x).mp h))
      have h2 : r₂.count x = 0 := List.count_eq_zero.mpr hxr
      omega
  · simp [hxl]

theorem setRows_bag_congr (all : Bool) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (setRows all t₁) (setRows all t₂) := by
  cases all
  · exact h.eraseDups
  · exact h

theorem setRows_set_congr (all : Bool) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (setRows all t₁) (setRows all t₂) := by
  cases all
  · exact SetEq.eraseDups_congr h
  · exact h

theorem setRows_false_set_to_bag {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    BagEq (setRows false t₁) (setRows false t₂) :=
  SetEq.toBagEq_eraseDups h

/-! ## 3. Join BagEq and SetEq congruence laws -/

theorem extend_bag_congr (a : Row) (w : Option Nat) {h₁ h₂ : Table} (h : BagEq h₁ h₂) :
    BagEq (extend a w h₁) (extend a w h₂) := by
  cases w with
  | none =>
    simp only [extend]
    exact BagEq.map (a ++ ·) h
  | some n =>
    cases h₁ with
    | nil =>
      have h₂_nil : h₂ = [] := (BagEq.nil_iff h).mp rfl
      subst h₂_nil
      exact BagEq.refl _
    | cons x xs =>
      cases h₂ with
      | nil =>
        have h₁_nil : x :: xs = [] := (BagEq.nil_iff h).mpr rfl
        cases h₁_nil
      | cons y ys =>
        simp only [extend]
        exact BagEq.map (a ++ ·) h

theorem extend_set_congr (a : Row) (w : Option Nat) {h₁ h₂ : Table} (h : SetEq h₁ h₂) :
    SetEq (extend a w h₁) (extend a w h₂) := by
  cases w with
  | none =>
    simp only [extend]
    exact SetEq.map (a ++ ·) h
  | some n =>
    cases h₁ with
    | nil =>
      have h₂_nil : h₂ = [] := (SetEq.nil_iff h).mp rfl
      subst h₂_nil
      exact SetEq.refl _
    | cons x xs =>
      cases h₂ with
      | nil =>
        have h₁_nil : x :: xs = [] := (SetEq.nil_iff h).mpr rfl
        cases h₁_nil
      | cons y ys =>
        simp only [extend]
        exact SetEq.map (a ++ ·) h

theorem joinRows_bag_congr (k : JoinKind) (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : BagEq r₁ r₂) :
    BagEq (joinRows k p l₁ r₁ none) (joinRows k p l₂ r₂ none) := by
  cases k with
  | inner =>
    simp only [joinRows]
    apply BagEq.filter (test p)
    exact BagEq.flatMap_congr hl (fun a _ => BagEq.map (a ++ ·) hr)
  | semi =>
    simp only [joinRows, limitRows]
    have hpred : ∀ a,
        (!(r₁.filter (fun b => test p (a ++ b))).isEmpty) =
        (!(r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
      intro a
      rw [(BagEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq]
    have hfun : (fun a => !(r₁.filter (fun b => test p (a ++ b))).isEmpty) =
                (fun a => !(r₂.filter (fun b => test p (a ++ b))).isEmpty) :=
      funext hpred
    rw [hfun]
    exact BagEq.filter _ hl
  | anti =>
    simp only [joinRows, limitRows]
    have hpred : ∀ a,
        (r₁.filter (fun b => test p (a ++ b))).isEmpty =
        (r₂.filter (fun b => test p (a ++ b))).isEmpty := by
      intro a
      exact (BagEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq
    have hfun : (fun a => (r₁.filter (fun b => test p (a ++ b))).isEmpty) =
                (fun a => (r₂.filter (fun b => test p (a ++ b))).isEmpty) :=
      funext hpred
    rw [hfun]
    exact BagEq.filter _ hl
  | left w =>
    simp only [joinRows, limitRows]
    exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a (some w) (BagEq.filter _ hr))
  | right w =>
    simp only [joinRows, limitRows]
    apply BagEq.append
    · exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a none (BagEq.filter _ hr))
    · apply BagEq.map
      have hpred : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                   (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl.toSetEq]
      rw [hpred]
      exact BagEq.filter _ hr
  | full u v =>
    simp only [joinRows, limitRows]
    apply BagEq.append
    · exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a (some v) (BagEq.filter _ hr))
    · apply BagEq.map
      have hpred : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                   (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl.toSetEq]
      rw [hpred]
      exact BagEq.filter _ hr

theorem joinRows_set_congr (k : JoinKind) (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    SetEq (joinRows k p l₁ r₁ none) (joinRows k p l₂ r₂ none) := by
  cases k with
  | inner =>
    simp only [joinRows]
    apply SetEq.filter (test p)
    exact SetEq.flatMap_congr hl (fun a _ => SetEq.map (a ++ ·) hr)
  | semi =>
    simp only [joinRows, limitRows]
    have hfun : (fun a => !(r₁.filter (fun b => test p (a ++ b))).isEmpty) =
                (fun a => !(r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
      funext a
      rw [(SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq]
    rw [hfun]
    exact SetEq.filter _ hl
  | anti =>
    simp only [joinRows, limitRows]
    have hfun : (fun a => (r₁.filter (fun b => test p (a ++ b))).isEmpty) =
                (fun a => (r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
      funext a
      exact (SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq
    rw [hfun]
    exact SetEq.filter _ hl
  | left w =>
    simp only [joinRows, limitRows]
    exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a (some w) (SetEq.filter _ hr))
  | right w =>
    simp only [joinRows, limitRows]
    apply SetEq.append
    · exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a none (SetEq.filter _ hr))
    · apply SetEq.map
      have hfun : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                  (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl]
      rw [hfun]
      exact SetEq.filter _ hr
  | full u v =>
    simp only [joinRows, limitRows]
    apply SetEq.append
    · exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a (some v) (SetEq.filter _ hr))
    · apply SetEq.map
      have hfun : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                  (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl]
      rw [hfun]
      exact SetEq.filter _ hr

/-- Semijoin preserves `BagEq` on the left even when the right side only satisfies `SetEq`. -/
theorem joinRows_semi_right_set (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (joinRows .semi p l₁ r₁ none) (joinRows .semi p l₂ r₂ none) := by
  simp only [joinRows, limitRows]
  have hfun : (fun a => !(r₁.filter (fun b => test p (a ++ b))).isEmpty) =
              (fun a => !(r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
    funext a
    rw [(SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq]
  rw [hfun]
  exact BagEq.filter _ hl

/-- Antijoin preserves `BagEq` on the left even when the right side only satisfies `SetEq`. -/
theorem joinRows_anti_right_set (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (joinRows .anti p l₁ r₁ none) (joinRows .anti p l₂ r₂ none) := by
  simp only [joinRows, limitRows]
  have hfun : (fun a => (r₁.filter (fun b => test p (a ++ b))).isEmpty) =
              (fun a => (r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
    funext a
    exact (SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq
  rw [hfun]
  exact BagEq.filter _ hl

/-- Correlate preserves `BagEq` on the outer (left) input even when `fetch` is bounded. -/
theorem correlate_left_bag_congr (k : JoinKind) (p : Pred) (fetch : Option Nat)
    {l₁ l₂ : Table} (r : Table) (hl : BagEq l₁ l₂) :
    BagEq (joinRows k p l₁ r fetch) (joinRows k p l₂ r fetch) := by
  cases k with
  | inner =>
    cases fetch with
    | none => exact joinRows_bag_congr .inner p hl (BagEq.refl r)
    | some n =>
      simp only [joinRows]
      exact BagEq.flatMap_left _ hl
  | semi =>
    simp only [joinRows]
    exact BagEq.filter _ hl
  | anti =>
    simp only [joinRows]
    exact BagEq.filter _ hl
  | left w =>
    simp only [joinRows]
    exact BagEq.flatMap_left _ hl
  | right w =>
    simp only [joinRows]
    apply BagEq.append
    · exact BagEq.flatMap_left _ hl
    · apply BagEq.map
      have hfun : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                  (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl.toSetEq]
      rw [hfun]
      exact BagEq.refl _
  | full u v =>
    simp only [joinRows]
    apply BagEq.append
    · exact BagEq.flatMap_left _ hl
    · apply BagEq.map
      have hfun : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                  (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl.toSetEq]
      rw [hfun]
      exact BagEq.refl _

/-! ## 4. Aggregate BagEq and distinct-SetEq laws -/

private theorem foldl_min_perm {l₁ l₂ : List ℚ} (h : l₁.Perm l₂) (acc : ℚ) :
    l₁.foldl min acc = l₂.foldl min acc := by
  induction h generalizing acc with
  | nil => rfl
  | cons x _ ih => exact ih (min acc x)
  | swap x y l =>
    simp only [List.foldl_cons]
    have hcomm : min (min acc y) x = min (min acc x) y := by
      rw [min_assoc, min_comm y x, ← min_assoc]
    rw [hcomm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ acc).trans (ih₂ acc)

private theorem foldl_max_perm {l₁ l₂ : List ℚ} (h : l₁.Perm l₂) (acc : ℚ) :
    l₁.foldl max acc = l₂.foldl max acc := by
  induction h generalizing acc with
  | nil => rfl
  | cons x _ ih => exact ih (max acc x)
  | swap x y l =>
    simp only [List.foldl_cons]
    have hcomm : max (max acc y) x = max (max acc x) y := by
      rw [max_assoc, max_comm y x, ← max_assoc]
    rw [hcomm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ acc).trans (ih₂ acc)

private theorem min?_perm_eq {l₁ l₂ : List ℚ} (h : l₁.Perm l₂) : l₁.min? = l₂.min? := by
  induction h with
  | nil => rfl
  | cons x h' _ =>
    simp only [List.min?_cons']
    exact congrArg some (foldl_min_perm h' x)
  | swap x y l =>
    simp only [List.min?_cons', List.foldl_cons, min_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem max?_perm_eq {l₁ l₂ : List ℚ} (h : l₁.Perm l₂) : l₁.max? = l₂.max? := by
  induction h with
  | nil => rfl
  | cons x h' _ =>
    simp only [List.max?_cons']
    exact congrArg some (foldl_max_perm h' x)
  | swap x y l =>
    simp only [List.max?_cons', List.foldl_cons, max_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem numbers_perm (e : Expr) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    (numbers e t₁).Perm (numbers e t₂) :=
  BagEq.filterMap (fun r => (e.eval r).number?) h

theorem numbers_eq_map_filterMap (e : Expr) (t : Table) :
    numbers e t = (t.map e.eval).filterMap Cell.number? := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [numbers, List.filterMap_cons, List.map_cons]
    cases (e.eval r).number? <;> simp [← ih, numbers]

theorem present_length_eq_map_filter (e : Expr) (t : Table) :
    (present e t).length = ((t.map e.eval).filter (· != .null)).length := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [present, List.filter_cons, List.map_cons]
    cases (e.eval r != .null) <;> simp [← ih, present]

theorem Aggregate.eval_bag_congr (fn : Aggregate) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    fn.eval t₁ = fn.eval t₂ := by
  cases fn with
  | count =>
    simp [Aggregate.eval, SummonDB.count, h.length_eq]
  | countExpr e =>
    simp [Aggregate.eval, SummonDB.count, present, (BagEq.filter _ h).length_eq]
  | sum e =>
    have hp := numbers_perm e h
    simp [Aggregate.eval, hp.length_eq, hp.sum_eq]
  | avg e =>
    have hp := numbers_perm e h
    simp [Aggregate.eval, SummonDB.avg, hp.length_eq, hp.sum_eq]
  | min e =>
    exact min?_perm_eq (numbers_perm e h)
  | max e =>
    exact max?_perm_eq (numbers_perm e h)

private theorem nodup_append_singleton {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (hnot : a ∉ xs) : (xs ++ [a]).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    simp only [List.cons_append]
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hxs (fun h => hnot (List.mem_cons_of_mem x h))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact hnot (by simp)

private theorem distinctBy_foldl_mem_and_nodup {α : Type} [BEq α] [LawfulBEq α]
    (key : Row → α) (rows acc : Table) :
    (∀ x, x ∈ (rows.foldl (fun seen r => if seen.any (fun s => key r == key s) then seen else seen ++ [r]) acc).map key ↔
          x ∈ rows.map key ∨ x ∈ acc.map key) ∧
    ((acc.map key).Nodup →
      ((rows.foldl (fun seen r => if seen.any (fun s => key r == key s) then seen else seen ++ [r]) acc).map key).Nodup) := by
  induction rows generalizing acc with
  | nil =>
    exact ⟨fun x => by simp, fun h => h⟩
  | cons r rs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hany
      have hkr : key r ∈ acc.map key := by
        rw [List.any_eq_true] at hany
        rcases hany with ⟨s, hs, heq⟩
        have hkeq : key r = key s := by simpa using heq
        exact List.mem_map.mpr ⟨s, hs, hkeq.symm⟩
      rcases ih acc with ⟨hmem, hnd⟩
      refine ⟨fun x => ?_, hnd⟩
      rw [hmem x]
      simp only [List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hkr
        · exact Or.inl h
        · exact Or.inr h
    · rename_i hnot
      have hkr_not : key r ∉ acc.map key := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨s, hs, hkeq⟩
        apply hnot
        rw [List.any_eq_true]
        exact ⟨s, hs, by simp [hkeq]⟩
      rcases ih (acc ++ [r]) with ⟨hmem, hnd⟩
      refine ⟨fun x => ?_, fun hacc => hnd ?_⟩
      · rw [hmem x]
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        tauto
      · rw [List.map_append, List.map_cons, List.map_nil]
        exact nodup_append_singleton hacc hkr_not

private theorem distinctBy_map_perm {α : Type} [BEq α] [LawfulBEq α]
    (key : Row → α) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    ((distinctBy (fun a b => key a == key b) t₁).map key).Perm
      ((distinctBy (fun a b => key a == key b) t₂).map key) := by
  unfold distinctBy
  rcases distinctBy_foldl_mem_and_nodup key t₁ [] with ⟨hm₁, hnd₁⟩
  rcases distinctBy_foldl_mem_and_nodup key t₂ [] with ⟨hm₂, hnd₂⟩
  apply (List.perm_ext_iff_of_nodup (hnd₁ List.nodup_nil) (hnd₂ List.nodup_nil)).mpr
  intro x
  rw [hm₁ x, hm₂ x]
  simp only [List.map_nil, List.not_mem_nil, or_false, List.mem_map]
  exact ⟨fun ⟨r, hr, hkr⟩ => ⟨r, (h r).mp hr, hkr⟩,
         fun ⟨r, hr, hkr⟩ => ⟨r, (h r).mpr hr, hkr⟩⟩

private theorem eval_of_map_eval_perm (fn : Aggregate) (e : Expr)
    (harg : fn.argument = some e) {u₁ u₂ : Table}
    (hp : (u₁.map e.eval).Perm (u₂.map e.eval)) :
    fn.eval u₁ = fn.eval u₂ := by
  cases fn with
  | count => simp [Aggregate.argument] at harg
  | countExpr e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    simp only [Aggregate.eval, SummonDB.count, present_length_eq_map_filter]
    exact congrArg (fun n : Nat => some (n : ℚ)) (List.Perm.filter (· != .null) hp).length_eq
  | sum e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    have hnum : (numbers e' u₁).Perm (numbers e' u₂) := by
      rw [numbers_eq_map_filterMap, numbers_eq_map_filterMap]
      exact List.Perm.filterMap Cell.number? hp
    simp [Aggregate.eval, hnum.length_eq, hnum.sum_eq]
  | avg e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    have hnum : (numbers e' u₁).Perm (numbers e' u₂) := by
      rw [numbers_eq_map_filterMap, numbers_eq_map_filterMap]
      exact List.Perm.filterMap Cell.number? hp
    simp [Aggregate.eval, SummonDB.avg, hnum.length_eq, hnum.sum_eq]
  | min e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    have hnum : (numbers e' u₁).Perm (numbers e' u₂) := by
      rw [numbers_eq_map_filterMap, numbers_eq_map_filterMap]
      exact List.Perm.filterMap Cell.number? hp
    exact min?_perm_eq hnum
  | max e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    have hnum : (numbers e' u₁).Perm (numbers e' u₂) := by
      rw [numbers_eq_map_filterMap, numbers_eq_map_filterMap]
      exact List.Perm.filterMap Cell.number? hp
    exact max?_perm_eq hnum

/-- Distinct aggregate calls depend only on the SET of input rows. -/
theorem AggCall.run_distinct_set_congr (call : AggCall) (hd : call.distinct = true)
    {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    call.run t₁ = call.run t₂ := by
  unfold AggCall.run
  simp only [hd, ↓reduceIte]
  have hrows : SetEq (orderRows call.order (t₁.filter (test call.filter)))
                     (orderRows call.order (t₂.filter (test call.filter))) := by
    have h1 := BagEq.toSetEq (orderRows_perm call.order (t₁.filter (test call.filter)))
    have h2 := BagEq.toSetEq (orderRows_perm call.order (t₂.filter (test call.filter)))
    exact h1.trans ((SetEq.filter (test call.filter) h).trans h2.symm)
  cases harg : call.fn.argument with
  | none =>
    have hp : BagEq (distinctBy (fun a b => a == b) (orderRows call.order (t₁.filter (test call.filter))))
                    (distinctBy (fun a b => a == b) (orderRows call.order (t₂.filter (test call.filter)))) := by
      have := distinctBy_map_perm (id : Row → Row) hrows
      simpa [List.map_id] using this
    rw [Aggregate.eval_bag_congr call.fn hp]
  | some e =>
    have hp := distinctBy_map_perm e.eval hrows
    rw [eval_of_map_eval_perm call.fn e harg hp]

/-- Every `AggCall.run` (filtered, ordered, distinct or not) is invariant under `BagEq`. -/
theorem AggCall.run_bag_congr (call : AggCall) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    call.run t₁ = call.run t₂ := by
  cases hd : call.distinct with
  | true => exact AggCall.run_distinct_set_congr call hd h.toSetEq
  | false =>
    unfold AggCall.run
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hrows : BagEq (orderRows call.order (t₁.filter (test call.filter)))
                       (orderRows call.order (t₂.filter (test call.filter))) :=
      (orderRows_perm _ _).trans ((BagEq.filter _ h).trans (orderRows_perm _ _).symm)
    rw [Aggregate.eval_bag_congr call.fn hrows]

private theorem perm_flatMap_right {α β : Type} (xs : List α) {f g : α → List β}
    (hfg : ∀ a ∈ xs, (f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append (hfg x (by simp)) (ih fun a ha => hfg a (by simp [ha]))

/-- `Grouping.run` (including grouping sets and empty global aggregates) preserves `BagEq`. -/
theorem Grouping.run_bag_congr (spec : Grouping) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (spec.run t₁) (spec.run t₂) := by
  unfold Grouping.run
  dsimp only
  apply perm_flatMap_right
  intro indices _
  let key : Row → Row := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
    if indices.contains i then x else Cell.null
  have hgroups : BagEq
      (if indices.isEmpty then [List.replicate spec.keys.length Cell.null] else (t₁.map key).eraseDups)
      (if indices.isEmpty then [List.replicate spec.keys.length Cell.null] else (t₂.map key).eraseDups) := by
    split
    · exact BagEq.refl _
    · exact (BagEq.map key h).eraseDups
  have hcalls : ∀ k,
      spec.calls.map (fun a => a.run (t₁.filter fun r => key r == k)) =
      spec.calls.map (fun a => a.run (t₂.filter fun r => key r == k)) := by
    intro k
    apply List.map_congr_left
    intro a _
    exact AggCall.run_bag_congr a (BagEq.filter _ h)
  have hfn :
      (fun k => k ++ spec.calls.map (fun a => a.run (t₁.filter fun r => key r == k))) =
      (fun k => k ++ spec.calls.map (fun a => a.run (t₂.filter fun r => key r == k))) := by
    funext k
    rw [hcalls k]
  rw [hfn]
  exact BagEq.map _ hgroups

/-! ## 5. TableModify, Sort, Uncollect, and Bounded Recursion laws -/

/-- `updateRows` depends only on the multiset of `input`, yielding exact output equality! -/
theorem updateRows_bag_right_exact (p : Row → Bool) (f : Row → Row) (old : Table)
    {in₁ in₂ : Table} (h : BagEq in₁ in₂) :
    updateRows p f old in₁ = updateRows p f old in₂ := by
  induction old generalizing in₁ in₂ with
  | nil => rfl
  | cons r rs ih =>
    simp only [updateRows, h.contains_eq r]
    cases in₂.contains r
    · simp [ih h]
    · simp [ih (h.erase r)]

theorem Modification.run_bag_congr (op : Modification) (old : Table)
    {in₁ in₂ : Table} (h : BagEq in₁ in₂) :
    BagEq (op.run old in₁) (op.run old in₂) := by
  cases op with
  | insert => exact BagEq.append (BagEq.refl old) h
  | delete => exact matchBag_bag_congr false (BagEq.refl old) h
  | update p es =>
    rw [Modification.run, Modification.run, updateRows_bag_right_exact (test p) (project es) old h]
    exact BagEq.refl _

theorem orderRows_bag_congr (keys : List SortKey) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (orderRows keys t₁) (orderRows keys t₂) :=
  (orderRows_perm keys t₁).trans (h.trans (orderRows_perm keys t₂).symm)

theorem orderRows_set_congr (keys : List SortKey) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (orderRows keys t₁) (orderRows keys t₂) :=
  (BagEq.toSetEq (orderRows_perm keys t₁)).trans (h.trans (BagEq.toSetEq (orderRows_perm keys t₂)).symm)

theorem uncollect_bag_congr (c : Nat) (b : Bool) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (t₁.flatMap (unnest c b)) (t₂.flatMap (unnest c b)) :=
  BagEq.flatMap_left (unnest c b) h

theorem uncollect_set_congr (c : Nat) (b : Bool) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (t₁.flatMap (unnest c b)) (t₂.flatMap (unnest c b)) :=
  SetEq.flatMap_congr h (fun _ _ => SetEq.refl _)

theorem iterateRows_bag_congr (all : Bool) (limit : Nat)
    {seed₁ seed₂ : Table} (hseed : BagEq seed₁ seed₂)
    {adv₁ adv₂ : Table → Table}
    (hadv : ∀ {d₁ d₂ : Table}, BagEq d₁ d₂ → BagEq (adv₁ d₁) (adv₂ d₂)) :
    BagEq (iterateRows all limit seed₁ adv₁) (iterateRows all limit seed₂ adv₂) := by
  unfold iterateRows
  have hgo : ∀ (n : Nat) {a₁ a₂ d₁ d₂ : Table},
      BagEq a₁ a₂ → BagEq d₁ d₂ →
      BagEq (iterateRows.go all adv₁ a₁ d₁ n) (iterateRows.go all adv₂ a₂ d₂ n) := by
    intro n
    induction n with
    | zero =>
      intro a₁ a₂ _ _ ha _
      exact ha
    | succ n ih =>
      intro a₁ a₂ d₁ d₂ ha hd
      unfold iterateRows.go
      rw [hd.isEmpty_eq]
      split
      · exact ha
      · have hnext : BagEq (adv₁ d₁) (adv₂ d₂) := hadv hd
        have hfresh : BagEq
            (if all then adv₁ d₁ else (adv₁ d₁).eraseDups.filter (!a₁.contains ·))
            (if all then adv₂ d₂ else (adv₂ d₂).eraseDups.filter (!a₂.contains ·)) := by
          cases all
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hpred : (fun x => !a₁.contains x) = (fun x => !a₂.contains x) := by
              funext x; rw [ha.contains_eq x]
            rw [hpred]
            exact BagEq.filter _ hnext.eraseDups
          · exact hnext
        exact ih (BagEq.append ha hfresh) hfresh
  have hinit : BagEq (if all then seed₁ else seed₁.eraseDups)
                     (if all then seed₂ else seed₂.eraseDups) := by
    cases all
    · exact hseed.eraseDups
    · exact hseed
  exact hgo limit hinit hinit

theorem Iteration.run_bag_congr (spec : Iteration) {s₁ s₂ l₁ l₂ : Table}
    (hs : BagEq s₁ s₂) (hl : BagEq l₁ l₂) :
    BagEq (spec.run s₁ l₁) (spec.run s₂ l₂) := by
  unfold Iteration.run
  apply iterateRows_bag_congr spec.all spec.limit hs
  intro d₁ d₂ hd
  exact BagEq.map (SummonDB.project spec.project) (joinRows_bag_congr .inner spec.condition hd hl)

/-! ## 6. Unified `DAG.Node` observation classifiers and compositional soundness -/

namespace DAG

/-- Executable conservative classifier for nodes whose `Node.exec` preserves `BagEq` on all inputs. -/
def Node.preservesBag : Node → Bool
  | .scan _ => true
  | .values _ _ => true
  | .tableFunctionScan _ => true
  | .filter _ _ => true
  | .project _ _ => true
  | .calc _ _ _ => true
  | .join _ _ _ _ => true
  | .aggregate _ _ => true
  | .sort _ offset fetch _ => offset == 0 && fetch.isNone
  | .window _ _ => false
  | .union _ _ _ => true
  | .intersect _ _ _ => true
  | .minus _ _ _ => true
  | .correlate _ _ fetch _ _ => fetch.isNone
  | .exchange _ _ => true
  | .sortExchange _ _ _ => true
  | .uncollect _ _ _ => true
  | .snapshot _ _ _ _ => true
  | .repeatUnion _ _ _ => true
  | .tableSpool _ => true
  | .matchRows _ _ => false
  | .asofJoin _ _ _ => false
  | .tableModify _ _ _ => true

/-- Executable conservative classifier for order-sensitive consumers (cannot be discharged by a bag proof alone). -/
def Node.orderSensitive (n : Node) : Bool := !n.preservesBag

/-- Executable conservative classifier for nodes whose `Node.exec` preserves `SetEq` on all inputs. -/
def Node.preservesSet : Node → Bool
  | .scan _ => true
  | .values _ _ => true
  | .tableFunctionScan _ => true
  | .filter _ _ => true
  | .project _ _ => true
  | .calc _ _ _ => true
  | .join _ _ _ _ => true
  | .aggregate _ _ => false
  | .sort _ offset fetch _ => offset == 0 && fetch.isNone
  | .window _ _ => false
  | .union _ _ _ => true
  | .intersect _ _ _ => true
  | .minus all _ _ => !all
  | .correlate _ _ fetch _ _ => fetch.isNone
  | .exchange _ _ => true
  | .sortExchange _ _ _ => true
  | .uncollect _ _ _ => true
  | .snapshot _ _ _ _ => true
  | .repeatUnion _ _ _ => false
  | .tableSpool _ => true
  | .matchRows _ _ => false
  | .asofJoin _ _ _ => false
  | .tableModify _ _ _ => false

theorem Node.exec_exact_congr (db : DB) (n : Node) (a b : Nat → Table)
    (h : ∀ i ∈ n.refs, ExactEq (a i) (b i)) :
    ExactEq (n.exec db a) (n.exec db b) :=
  exec_congr db n a b h

theorem Node.exec_bag_congr (db : DB) (n : Node) (hpres : n.preservesBag = true)
    (a b : Nat → Table) (hab : ∀ i ∈ n.refs, BagEq (a i) (b i)) :
    BagEq (n.exec db a) (n.exec db b) := by
  cases n with
  | scan _ | values _ _ | tableFunctionScan _ => exact BagEq.refl _
  | filter p i =>
    exact BagEq.filter (test p) (hab i (by simp [Node.refs]))
  | project es i =>
    exact BagEq.map (SummonDB.project es) (hab i (by simp [Node.refs]))
  | «calc» p es i =>
    exact BagEq.map (SummonDB.project es) (BagEq.filter (test p) (hab i (by simp [Node.refs])))
  | join k p i j =>
    exact joinRows_bag_congr k p (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | aggregate spec i =>
    exact Grouping.run_bag_congr spec (hab i (by simp [Node.refs]))
  | sort keys offset fetch i =>
    simp only [Node.preservesBag, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hpres
    rcases hpres with ⟨rfl, rfl⟩
    simp only [Node.exec, limitRows, List.drop_zero]
    exact orderRows_bag_congr keys (hab i (by simp [Node.refs]))
  | window _ _ => simp [Node.preservesBag] at hpres
  | union all i j =>
    exact setRows_bag_congr all (BagEq.append (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs])))
  | intersect all i j =>
    exact matchBag_bag_congr true
      (setRows_bag_congr all (hab i (by simp [Node.refs])))
      (hab j (by simp [Node.refs]))
  | minus all i j =>
    exact matchBag_bag_congr false
      (setRows_bag_congr all (hab i (by simp [Node.refs])))
      (hab j (by simp [Node.refs]))
  | correlate k p fetch i j =>
    simp only [Node.preservesBag, Option.isNone_iff_eq_none] at hpres
    subst hpres
    exact joinRows_bag_congr k p (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | exchange _ i | tableSpool i =>
    exact hab i (by simp [Node.refs])
  | sortExchange _ keys i =>
    exact orderRows_bag_congr keys (hab i (by simp [Node.refs]))
  | uncollect c ord i =>
    exact uncollect_bag_congr c ord (hab i (by simp [Node.refs]))
  | snapshot _ _ _ i =>
    exact BagEq.filter _ (hab i (by simp [Node.refs]))
  | repeatUnion spec i j =>
    exact Iteration.run_bag_congr spec (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | matchRows _ _ | asofJoin _ _ _ => simp [Node.preservesBag] at hpres
  | tableModify s op i =>
    exact Modification.run_bag_congr op (db s) (hab i (by simp [Node.refs]))

theorem Node.exec_set_congr (db : DB) (n : Node) (hpres : n.preservesSet = true)
    (a b : Nat → Table) (hab : ∀ i ∈ n.refs, SetEq (a i) (b i)) :
    SetEq (n.exec db a) (n.exec db b) := by
  cases n with
  | scan _ | values _ _ | tableFunctionScan _ => exact SetEq.refl _
  | filter p i =>
    exact SetEq.filter (test p) (hab i (by simp [Node.refs]))
  | project es i =>
    exact SetEq.map (SummonDB.project es) (hab i (by simp [Node.refs]))
  | «calc» p es i =>
    exact SetEq.map (SummonDB.project es) (SetEq.filter (test p) (hab i (by simp [Node.refs])))
  | join k p i j =>
    exact joinRows_set_congr k p (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | aggregate _ _ | window _ _ | repeatUnion _ _ _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
    simp [Node.preservesSet] at hpres
  | sort keys offset fetch i =>
    simp only [Node.preservesSet, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hpres
    rcases hpres with ⟨rfl, rfl⟩
    simp only [Node.exec, limitRows, List.drop_zero]
    exact orderRows_set_congr keys (hab i (by simp [Node.refs]))
  | union all i j =>
    exact setRows_set_congr all (SetEq.append (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs])))
  | intersect all i j =>
    exact intersect_set_congr
      (setRows_set_congr all (hab i (by simp [Node.refs])))
      (hab j (by simp [Node.refs]))
  | minus all i j =>
    cases all
    · exact (minus_distinct_set_to_bag (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))).toSetEq
    · simp [Node.preservesSet] at hpres
  | correlate k p fetch i j =>
    simp only [Node.preservesSet, Option.isNone_iff_eq_none] at hpres
    subst hpres
    exact joinRows_set_congr k p (hab i (by simp [Node.refs])) (hab j (by simp [Node.refs]))
  | exchange _ i | tableSpool i =>
    exact hab i (by simp [Node.refs])
  | sortExchange _ keys i =>
    exact orderRows_set_congr keys (hab i (by simp [Node.refs]))
  | uncollect c ord i =>
    exact uncollect_set_congr c ord (hab i (by simp [Node.refs]))
  | snapshot _ _ _ i =>
    exact SetEq.filter _ (hab i (by simp [Node.refs]))

/-- Compositional lifting of `RelUnder P .exact` across any `Node.exec`. -/
theorem Node.exec_relUnder_exact (P : DB → Prop) (n : Node) (a b : Nat → DB → Table)
    (h : ∀ i ∈ n.refs, RelUnder P .exact (a i) (b i)) :
    RelUnder P .exact (fun db => n.exec db (fun i => a i db))
                      (fun db => n.exec db (fun i => b i db)) :=
  fun db hp => Node.exec_exact_congr db n _ _ (fun i hi => h i hi db hp)

/-- Compositional lifting of `RelUnder P .bag` across any bag-preserving `Node.exec`. -/
theorem Node.exec_relUnder_bag (P : DB → Prop) (n : Node) (hpres : n.preservesBag = true)
    (a b : Nat → DB → Table)
    (h : ∀ i ∈ n.refs, RelUnder P .bag (a i) (b i)) :
    RelUnder P .bag (fun db => n.exec db (fun i => a i db))
                    (fun db => n.exec db (fun i => b i db)) :=
  fun db hp => Node.exec_bag_congr db n hpres _ _ (fun i hi => h i hi db hp)

/-- Compositional lifting of `RelUnder P .set` across any set-preserving `Node.exec`. -/
theorem Node.exec_relUnder_set (P : DB → Prop) (n : Node) (hpres : n.preservesSet = true)
    (a b : Nat → DB → Table)
    (h : ∀ i ∈ n.refs, RelUnder P .set (a i) (b i)) :
    RelUnder P .set (fun db => n.exec db (fun i => a i db))
                    (fun db => n.exec db (fun i => b i db)) :=
  fun db hp => Node.exec_set_congr db n hpres _ _ (fun i hi => h i hi db hp)

/-! ## 7. Counterexamples: why bag/set proofs cannot discharge order-sensitive/bag-sensitive consumers -/

private def emptyDB : DB := fun _ => []

/-- `LIMIT 1` (`sort [] 0 (some 1)`) breaks even `SetEq` on `BagEq` inputs. -/
theorem sort_limit_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.sort [] 0 (some 1) 0).exec emptyDB (fun _ => t₁))
              ((Node.sort [] 0 (some 1) 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have hmem : ([1] : Row) ∈ ([[2]] : Table) :=
    (hset [1]).mp (by simp [Node.exec, orderRows, limitRows])
  revert hmem; decide

/-- Even sorted inputs equal under `OrderModuloTies` break `SetEq` under `SORT ... LIMIT`
    when the limit cuts across a tie boundary. -/
theorem sort_tied_limit_not_orderModuloTies_congr :
    ∃ (keys : List SortKey) (t₁ t₂ : Table),
      OrderModuloTies keys t₁ t₂ ∧
      ¬ SetEq ((Node.sort keys 0 (some 1) 0).exec emptyDB (fun _ => t₁))
              ((Node.sort keys 0 (some 1) 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[{col := 0}], [[1, 10], [1, 20]], [[1, 20], [1, 10]],
    ⟨List.Perm.swap [1, 20] [1, 10] [], by decide⟩, ?_⟩
  intro hset
  have h1 : (Node.sort [{col := 0}] 0 (some 1) 0).exec emptyDB (fun _ => [[1, 10], [1, 20]]) =
      [[1, 10]] := by
    simp [Node.exec, orderRows, limitRows, List.mergeSort, compareRows, SortKey.compareRows,
      Row.atCol]
  have h2 : (Node.sort [{col := 0}] 0 (some 1) 0).exec emptyDB (fun _ => [[1, 20], [1, 10]]) =
      [[1, 20]] := by
    simp [Node.exec, orderRows, limitRows, List.mergeSort, compareRows, SortKey.compareRows,
      Row.atCol]
  rw [h1, h2] at hset
  have hmem : ([1, 10] : Row) ∈ ([[1, 20]] : Table) := (hset [1, 10]).mp (by simp)
  revert hmem; decide

/-- `OFFSET 1` (`sort [] 1 none`) breaks even `SetEq` on `BagEq` inputs. -/
theorem sort_offset_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.sort [] 1 none 0).exec emptyDB (fun _ => t₁))
              ((Node.sort [] 1 none 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have hmem : ([2] : Row) ∈ ([[1]] : Table) := (hset [2]).mp (by simp [Node.exec, orderRows, limitRows])
  revert hmem; decide

/-- `Window` with `rowNumber` breaks even `SetEq` on `BagEq` inputs. -/
theorem window_rowNumber_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => t₁))
              ((Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have h1 : (Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => [[1], [2]]) =
      [[1, 1], [2, 2]] := by
    simp [Node.exec, Window.run, WindowFn.run, orderRows, List.eraseDups, List.eraseDups.loop]
    exact ⟨rfl, congrArg Cell.num (by rw [← Nat.cast_one, ← Nat.cast_add])⟩
  have h2 : (Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => [[2], [1]]) =
      [[2, 1], [1, 2]] := by
    simp [Node.exec, Window.run, WindowFn.run, orderRows, List.eraseDups, List.eraseDups.loop]
    exact ⟨rfl, congrArg Cell.num (by rw [← Nat.cast_one, ← Nat.cast_add])⟩
  rw [h1, h2] at hset
  have hmem : ([1, 1] : Row) ∈ ([[2, 1], [1, 2]] : Table) := (hset [1, 1]).mp (by simp)
  revert hmem; decide

/-- `Window` with `lag` breaks even `SetEq` on `BagEq` inputs. -/
theorem window_lag_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.window {functions := [.lag 0 1 .null]} 0).exec emptyDB (fun _ => t₁))
              ((Node.window {functions := [.lag 0 1 .null]} 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have h1 : (Node.window {functions := [.lag 0 1 .null]} 0).exec emptyDB (fun _ => [[1], [2]]) =
      [[1, .null], [2, 1]] := by decide
  have h2 : (Node.window {functions := [.lag 0 1 .null]} 0).exec emptyDB (fun _ => [[2], [1]]) =
      [[2, .null], [1, 2]] := by decide
  rw [h1, h2] at hset
  have hmem : ([1, .null] : Row) ∈ ([[2, .null], [1, 2]] : Table) := (hset [1, .null]).mp (by simp)
  revert hmem; decide

/-- `matchRows` observes contiguous input order and breaks `SetEq` on `BagEq` inputs. -/
theorem matchRows_not_bag_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ SetEq ((Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => t₁))
              ((Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have h1 : (Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => [[1], [2]]) =
      [[1, 2]] := by decide
  have h2 : (Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => [[2], [1]]) =
      [] := by decide
  rw [h1, h2] at hset
  have hmem : ([1, 2] : Row) ∈ ([] : Table) := (hset [1, 2]).mp (by simp)
  cases hmem

/-- `asofJoin` breaks ties on `rightTime` using right-input order, violating `SetEq` on `BagEq` inputs. -/
theorem asofJoin_not_bag_congr :
    ∃ (r₁ r₂ : Table),
      BagEq r₁ r₂ ∧
      ¬ SetEq ((Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).exec
                emptyDB (fun i => if i == 0 then [[5]] else r₁))
              ((Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).exec
                emptyDB (fun i => if i == 0 then [[5]] else r₂)) := by
  refine ⟨[[3, 10], [3, 20]], [[3, 20], [3, 10]], List.Perm.swap [3, 20] [3, 10] [], ?_⟩
  intro hset
  have h1 : (Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).exec
      emptyDB (fun i => if i == 0 then [[5]] else [[3, 10], [3, 20]]) = [[5, 3, 10]] := by
    simp [Node.exec, AsOf.run, orderRows, List.mergeSort, compareRows, SortKey.compareRows,
      Row.atCol, Cell.compare?, extend, test, Pred.eval]
    rfl
  have h2 : (Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).exec
      emptyDB (fun i => if i == 0 then [[5]] else [[3, 20], [3, 10]]) = [[5, 3, 20]] := by
    simp [Node.exec, AsOf.run, orderRows, List.mergeSort, compareRows, SortKey.compareRows,
      Row.atCol, Cell.compare?, extend, test, Pred.eval]
    rfl
  rw [h1, h2] at hset
  have hmem : ([5, 3, 10] : Row) ∈ ([[5, 3, 20]] : Table) := (hset [5, 3, 10]).mp (by simp)
  revert hmem; decide

/-- Bounded `correlate` (`fetch = some 1`) breaks `SetEq` on `BagEq` right inputs. -/
theorem correlate_fetch_not_bag_congr :
    ∃ (r₁ r₂ : Table),
      BagEq r₁ r₂ ∧
      ¬ SetEq ((Node.correlate .inner (.const true) (some 1) 0 1).exec
                emptyDB (fun i => if i == 0 then [[0]] else r₁))
              ((Node.correlate .inner (.const true) (some 1) 0 1).exec
                emptyDB (fun i => if i == 0 then [[0]] else r₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro hset
  have h1 : (Node.correlate .inner (.const true) (some 1) 0 1).exec
      emptyDB (fun i => if i == 0 then [[0]] else [[1], [2]]) = [[0, 1]] := by decide
  have h2 : (Node.correlate .inner (.const true) (some 1) 0 1).exec
      emptyDB (fun i => if i == 0 then [[0]] else [[2], [1]]) = [[0, 2]] := by decide
  rw [h1, h2] at hset
  have hmem : ([0, 1] : Row) ∈ ([[0, 2]] : Table) := (hset [0, 1]).mp (by simp)
  revert hmem; decide

/-- `MINUS ALL` (`minus true`) breaks `SetEq` on `SetEq` inputs, showing why a set proof
    cannot discharge a bag-sensitive consumer. -/
theorem minus_all_not_set_congr :
    ∃ (l₁ l₂ : Table),
      SetEq l₁ l₂ ∧
      ¬ SetEq ((Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then l₁ else [[1]]))
              ((Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then l₂ else [[1]])) := by
  refine ⟨[[1], [1]], [[1]], fun r => by simp, ?_⟩
  intro hset
  have h1 : (Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then [[1], [1]] else [[1]]) =
      [[1]] := by decide
  have h2 : (Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then [[1]] else [[1]]) =
      [] := by decide
  rw [h1, h2] at hset
  have hmem : ([1] : Row) ∈ ([] : Table) := (hset [1]).mp (by simp)
  cases hmem

/-- Even a bag-preserving operator like `filter` does NOT upgrade `BagEq` to `ExactEq`,
    so an outer exact-sequence consumer still requires an `ExactEq` proof. -/
theorem filter_bag_not_exact_congr :
    ∃ (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧
      ¬ ExactEq ((Node.filter (.const true) 0).exec emptyDB (fun _ => t₁))
                ((Node.filter (.const true) 0).exec emptyDB (fun _ => t₂)) := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  unfold ExactEq
  decide

end DAG
end SummonDB
