import SummonDB.Metadata.Width
import SummonDB.Rules.Predicate.Remap
import SummonDB.Semantics.Refinement.Joins
import SummonDB.DAG.Equivalence.Consumers

namespace SummonDB.DAG

/-!
# Join-Order Algebra: Exact Associativity, Semi/Anti Reordering, and Bag-vs-Exact Commutativity

Distinguishes strictly between:
1. **Exact order-preserving laws** (safe under `LIMIT`, windows, and arbitrary multi-root outputs):
   - Inner join associativity `(A ⋈_p B) ⋈_q C = A ⋈_{p ∧ q} (B ⋈_{true} C)` (exact order & layout!)
   - Semi/anti commutativity `(A ⋉ B) ⋉ C = (A ⋉ C) ⋉ B`, `(A ▷ B) ▷ C = (A ▷ C) ▷ B`,
     `(A ⋉ B) ▷ C = (A ▷ C) ⋉ B` (unconditional exact order!)
   - Consumer-gated inner commutativity on the right-hand side of `semi` or `anti` joins
     (`joinRows_semi_right_bag_exact`, `joinRows_anti_right_bag_exact`).
2. **Bag-only laws** (`BagEq`, kept out of exact outputs unless discharged by a consumer context):
   - Inner join commutativity `A ⋈_p B ≈_bag project swap (B ⋈_{p'} A)` with column restoration,
     accompanied by an explicit counterexample (`joinRows_inner_comm_not_exact`) showing exact
     order divergence visible to `LIMIT`.
-/

/-! ## 1. Exact Inner-Join Associativity (`order.bushy`) -/

private theorem joinRows_inner_flatMap (p : Pred) (l r : Table) :
    joinRows .inner p l r none =
      l.flatMap fun a => (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
  simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl

/-- Exact order- and layout-preserving inner join associativity:
`(l ⋈_p m) ⋈_q r = l ⋈_{p ∧ q} (m ⋈_{true} r)` whenever `p` only references columns `< wl + wm`
and rows in `l`, `m` have uniform widths `wl`, `wm`. -/
theorem joinRows_inner_assoc_exact (wl wm : Nat) (p q : Pred) (l m r : Table)
    (hl : ∀ a ∈ l, a.length = wl)
    (hm : ∀ b ∈ m, b.length = wm)
    (hp : predColsBelow (wl + wm) p = true) :
    joinRows .inner q (joinRows .inner p l m none) r none =
      joinRows .inner (.and p q) l (joinRows .inner (.const true) m r none) none := by
  rw [joinRows_inner_flatMap, joinRows_inner_flatMap, joinRows_inner_flatMap, joinRows_inner_flatMap]
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro a ha
  have halen := hl a ha
  simp only [List.flatMap_map, List.filter_flatMap, List.filter_map, List.map_flatMap, List.map_map]
  -- Simplify `(r.filter (fun c => test (.const true) (b ++ c)))` to `r`
  have htr : ∀ b : Row, r.filter (fun c => test (.const true) (b ++ c)) = r := fun _ => by
    simp [test, Pred.eval, Truth.accept]
  simp only [htr]
  -- Now both sides flatMap over `m`, emitting `a ++ b ++ c` for `b ∈ m, c ∈ r` with `test p (a ++ b) && test q (a ++ b ++ c)`
  clear htr
  induction m with
  | nil => simp
  | cons b tl ih =>
    have hblen : b.length = wm := hm b (List.mem_cons_self ..)
    have hih := ih (fun x hx => hm x (List.mem_cons_of_mem b hx))
    simp only [List.filter_cons, List.flatMap_cons]
    cases hpb : test p (a ++ b) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
      have hnil : List.filter ((fun x => test (.and p q) (a ++ x)) ∘ fun x => b ++ x) r = [] := by
        rw [List.filter_eq_nil_iff]
        intro c _
        have hlen_ab : (a ++ b).length = wl + wm := by simp [halen, hblen]
        have hpeq : test p (a ++ (b ++ c)) = test p (a ++ b) := by
          rw [← List.append_assoc]
          exact congrArg Truth.accept (pred_eval_append_left (a ++ b) c p (hlen_ab ▸ hp))
        simp [Function.comp_def, test_and, hpeq, hpb]
      rw [hnil, List.map_nil, List.nil_append]
      exact hih
    | true =>
      simp only [↓reduceIte, List.flatMap_cons]
      rw [← hih]
      congr 1
      have hfilt : (r.filter fun c => test q ((a ++ b) ++ c)) =
          (r.filter ((fun x => test (.and p q) (a ++ x)) ∘ fun x => b ++ x)) := by
        apply List.filter_congr
        intro c _
        have hlen_ab : (a ++ b).length = wl + wm := by simp [halen, hblen]
        have hpeq : test p (a ++ (b ++ c)) = test p (a ++ b) := by
          rw [← List.append_assoc]
          exact congrArg Truth.accept (pred_eval_append_left (a ++ b) c p (hlen_ab ▸ hp))
        simp [Function.comp_def, test_and, hpeq, hpb, List.append_assoc]
      rw [hfilt]
      simp [Function.comp_def, List.append_assoc]

/-- Exact order-preserving associativity with a pushed `B-C` predicate `q_bc`:
`(l ⋈_p m) ⋈_{shift wl q_bc ∧ q_rest} r = l ⋈_{p ∧ q_rest} (m ⋈_{q_bc} r)`. -/
theorem joinRows_inner_assoc_push_bc (wl wm : Nat) (p q_bc q_rest : Pred) (l m r : Table)
    (hl : ∀ a ∈ l, a.length = wl)
    (hm : ∀ b ∈ m, b.length = wm)
    (hp : predColsBelow (wl + wm) p = true) :
    joinRows .inner (.and (predShiftCols wl q_bc) q_rest) (joinRows .inner p l m none) r none =
      joinRows .inner (.and p q_rest) l (joinRows .inner q_bc m r none) none := by
  rw [joinRows_inner_assoc_exact wl wm p (.and (predShiftCols wl q_bc) q_rest) l m r hl hm hp]
  rw [joinRows_inner_flatMap, joinRows_inner_flatMap, joinRows_inner_flatMap, joinRows_inner_flatMap]
  apply List.flatMap_congr
  intro a ha
  have halen := hl a ha
  congr 1
  simp only [List.filter_flatMap, List.filter_map]
  apply List.flatMap_congr
  intro b _
  simp only [List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro c _
  have hshift : test (predShiftCols wl q_bc) (a ++ (b ++ c)) = test q_bc (b ++ c) := by
    rw [← halen]; exact pred_test_shiftCols_append a (b ++ c) q_bc
  have htr : test (.const true) (b ++ c) = true := rfl
  simp only [Function.comp_def, test_and, hshift, htr, Bool.and_true]
  cases test p (a ++ (b ++ c)) <;> cases test q_bc (b ++ c) <;> cases test q_rest (a ++ (b ++ c)) <;> rfl

/-! ## 2. Exact Semi/Anti Reordering (`order.outer-reorder`) -/

/-- Exact order-preserving semijoin commutativity: `(A ⋉_p B) ⋉_q C = (A ⋉_q C) ⋉_p B`. -/
theorem joinRows_semi_comm (p q : Pred) (l r₁ r₂ : Table) :
    joinRows .semi q (joinRows .semi p l r₁ none) r₂ none =
      joinRows .semi p (joinRows .semi q l r₂ none) r₁ none := by
  simp only [joinRows, limitRows, List.filter_filter]
  apply List.filter_congr
  intro a _
  exact Bool.and_comm _ _

/-- Exact order-preserving antijoin commutativity: `(A ▷_p B) ▷_q C = (A ▷_q C) ▷_p B`. -/
theorem joinRows_anti_comm (p q : Pred) (l r₁ r₂ : Table) :
    joinRows .anti q (joinRows .anti p l r₁ none) r₂ none =
      joinRows .anti p (joinRows .anti q l r₂ none) r₁ none := by
  simp only [joinRows, limitRows, List.filter_filter]
  apply List.filter_congr
  intro a _
  exact Bool.and_comm _ _

/-- Exact order-preserving semi/anti commutativity: `(A ⋉_p B) ▷_q C = (A ▷_q C) ⋉_p B`. -/
theorem joinRows_semi_anti_comm (p q : Pred) (l r₁ r₂ : Table) :
    joinRows .anti q (joinRows .semi p l r₁ none) r₂ none =
      joinRows .semi p (joinRows .anti q l r₂ none) r₁ none := by
  simp only [joinRows, limitRows, List.filter_filter]
  apply List.filter_congr
  intro a _
  exact Bool.and_comm _ _

/-! ## 3. Inner-Join Commutativity (`BagEq`, with Column Restoration & Exact Counterexample) -/

/-- Projection restoring `(b ++ a)` of widths `(wr, wl)` back to `(a ++ b)`. -/
def swapColsExprs (wr wl : Nat) : List Expr :=
  (List.range wl).map (fun k => .col (wr + k)) ++ (List.range wr).map .col

/-- Remap a predicate over `(a ++ b)` of widths `(wl, wr)` to operate on `(b ++ a)`. -/
def exprSwapSides (wl wr : Nat) : Expr → Expr
  | .lit v => .lit v
  | .col c => if c < wl then .col (wr + c) else if c < wl + wr then .col (c - wl) else .col c
  | .abs x => .abs (exprSwapSides wl wr x)
  | .add a b => .add (exprSwapSides wl wr a) (exprSwapSides wl wr b)
  | .call builtin a b => .call builtin (exprSwapSides wl wr a) (exprSwapSides wl wr b)
  | .mul a b => .mul (exprSwapSides wl wr a) (exprSwapSides wl wr b)

def predSwapSides (wl wr : Nat) (p : Pred) : Pred :=
  p.mapExpr (exprSwapSides wl wr)

theorem project_swapColsExprs (a b : Row) :
    SummonDB.project (swapColsExprs b.length a.length) (b ++ a) = a ++ b := by
  unfold SummonDB.project swapColsExprs
  rw [List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp [Expr.eval, Row.atCol, List.getElem?_append_right (Nat.le_add_right b.length i),
        List.getElem?_eq_getElem hi1]
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp [Expr.eval, Row.atCol, List.getElem?_append_left hi1,
        List.getElem?_eq_getElem hi1]

theorem exprSwapSides_eval (a b : Row) :
    ∀ e : Expr, exprColsBelow (a.length + b.length) e = true →
      (exprSwapSides a.length b.length e).eval (b ++ a) = e.eval (a ++ b)
  | .lit _, _ => rfl
  | .col c, h => by
    simp only [exprColsBelow, decide_eq_true_eq] at h
    unfold exprSwapSides
    by_cases hc : c < a.length
    · simp only [hc, ↓reduceIte, Expr.eval, Row.atCol]
      rw [List.getElem?_append_right (Nat.le_add_right b.length c), Nat.add_sub_cancel_left,
        List.getElem?_append_left hc]
    · simp only [hc, h, ↓reduceIte, Expr.eval, Row.atCol]
      have hge : a.length ≤ c := Nat.le_of_not_lt hc
      have hlt : c - a.length < b.length := by omega
      rw [List.getElem?_append_left hlt, List.getElem?_append_right hge]
  | .abs x, h => by simp [exprSwapSides, Expr.eval, exprSwapSides_eval a b x h]
  | .add x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [exprSwapSides, Expr.eval, exprSwapSides_eval a b x h.1, exprSwapSides_eval a b y h.2]
  | .call builtin x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [exprSwapSides, Expr.eval, exprSwapSides_eval a b x h.1, exprSwapSides_eval a b y h.2]
  | .mul x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [exprSwapSides, Expr.eval, exprSwapSides_eval a b x h.1, exprSwapSides_eval a b y h.2]

theorem predSwapSides_eval (a b : Row) :
    ∀ p : Pred, predColsBelow (a.length + b.length) p = true →
      (predSwapSides a.length b.length p).eval (b ++ a) = p.eval (a ++ b)
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .isNull x, h => by simp [predSwapSides, Pred.mapExpr, Pred.eval, exprSwapSides_eval a b x h]
  | .notDistinct x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [predSwapSides, Pred.mapExpr, Pred.eval,
      exprSwapSides_eval a b x h.1, exprSwapSides_eval a b y h.2]
  | .gt x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [predSwapSides, Pred.mapExpr, Pred.eval,
      exprSwapSides_eval a b x h.1, exprSwapSides_eval a b y h.2]
  | .eq x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [predSwapSides, Pred.mapExpr, Pred.eval,
      exprSwapSides_eval a b x h.1, exprSwapSides_eval a b y h.2]
  | .and p q, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    unfold predSwapSides; simp only [Pred.mapExpr, Pred.eval]
    rw [← predSwapSides_eval a b p h.1, ← predSwapSides_eval a b q h.2]; rfl
  | .or p q, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    unfold predSwapSides; simp only [Pred.mapExpr, Pred.eval]
    rw [← predSwapSides_eval a b p h.1, ← predSwapSides_eval a b q h.2]; rfl
  | .neg p, h => by
    unfold predSwapSides; simp only [Pred.mapExpr, Pred.eval]
    rw [← predSwapSides_eval a b p h]; rfl

theorem predSwapSides_test (a b : Row) (p : Pred)
    (hp : predColsBelow (a.length + b.length) p = true) :
    test (predSwapSides a.length b.length p) (b ++ a) = test p (a ++ b) :=
  congrArg Truth.accept (predSwapSides_eval a b p hp)

private theorem flatMap_comm_perm {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) :
    List.Perm (ys.flatMap fun b => xs.map (f · b)) (xs.flatMap fun a => ys.map (f a ·)) := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    have hsplit : List.Perm (ys.flatMap fun b => f a b :: tl.map (f · b))
        (ys.map (f a ·) ++ (ys.flatMap fun b => tl.map (f · b))) := by
      clear ih
      induction ys with
      | nil => simp
      | cons b bs ihy =>
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        exact List.Perm.cons (f a b) (List.Perm.trans (List.Perm.append_left _ ihy)
          (List.perm_append_comm_assoc _ _ _))
    exact hsplit.trans (List.Perm.append_left _ ih)

/-- Inner join commutativity with column restoration preserves `BagEq`. -/
theorem joinRows_inner_comm_bag (wl wr : Nat) (p : Pred) (l r : Table)
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr)
    (hp : predColsBelow (wl + wr) p = true) :
    BagEq ((joinRows .inner (predSwapSides wl wr p) r l none).map
            (SummonDB.project (swapColsExprs wr wl)))
          (joinRows .inner p l r none) := by
  simp only [joinRows]
  -- Pull `map (project swap)` inside `filter`
  have hmap_filt :
      ((r.flatMap fun b => l.map (b ++ ·)).filter (test (predSwapSides wl wr p))).map
        (SummonDB.project (swapColsExprs wr wl)) =
      ((r.flatMap fun b => l.map (fun a => a ++ b)).filter (test p)) := by
    have hgo : ∀ (xs : Table), (∀ b ∈ xs, b.length = wr) →
        ((xs.flatMap fun b => l.map (b ++ ·)).filter (test (predSwapSides wl wr p))).map
          (SummonDB.project (swapColsExprs wr wl)) =
        (xs.flatMap fun b => l.map (fun a => a ++ b)).filter (test p) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons b rest ih =>
        have hblen := hxs b (List.mem_cons_self ..)
        simp only [List.flatMap_cons, List.filter_append, List.map_append]
        rw [ih (fun y hy => hxs y (List.mem_cons_of_mem b hy))]
        congr 1
        clear ih
        induction l with
        | nil => simp
        | cons a tl ihl =>
          have halen := hl a (List.mem_cons_self ..)
          have hrest := ihl (fun x hx => hl x (List.mem_cons_of_mem a hx))
          simp only [List.map_cons, List.filter_cons]
          have htest : test (predSwapSides wl wr p) (b ++ a) = test p (a ++ b) := by
            rw [← halen, ← hblen]
            exact predSwapSides_test a b p (halen ▸ hblen ▸ hp)
          rw [htest]
          cases test p (a ++ b)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrest
          · simp only [↓reduceIte, List.map_cons]
            rw [hrest]
            congr 1
            rw [← halen, ← hblen]
            exact project_swapColsExprs a b
    exact hgo r hr
  rw [hmap_filt]
  exact (flatMap_comm_perm (· ++ ·) l r).filter (test p)

/-- Counterexample: inner join commutativity is NOT `ExactEq` and is observable under `LIMIT 2`. -/
theorem joinRows_inner_comm_not_exact :
    let l : Table := [[1], [2]]
    let r : Table := [[10], [20]]
    let orig := joinRows .inner (.const true) l r none
    let swapped := (joinRows .inner (predSwapSides 1 1 (.const true)) r l none).map
      (SummonDB.project (swapColsExprs 1 1))
    swapped ≠ orig ∧ swapped.take 2 ≠ orig.take 2 := by
  decide

/-! ## 4. Consumer-Context Bridges (Upgrading `BagEq` / `SetEq` to `ExactEq`) -/

/-- Changing the right-hand input of a `semi` join up to `SetEq` (or `BagEq`) preserves
**exact** row order and multiplicities of the semijoin output! -/
theorem joinRows_semi_right_set_exact (p : Pred) (l : Table) {r₁ r₂ : Table}
    (hr : SetEq r₁ r₂) :
    joinRows .semi p l r₁ none = joinRows .semi p l r₂ none := by
  simp only [joinRows, limitRows]
  apply List.filter_congr
  intro a _
  congr 1
  exact (SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq

/-- Changing the right-hand input of an `anti` join up to `SetEq` (or `BagEq`) preserves
**exact** row order and multiplicities of the antijoin output! -/
theorem joinRows_anti_right_set_exact (p : Pred) (l : Table) {r₁ r₂ : Table}
    (hr : SetEq r₁ r₂) :
    joinRows .anti p l r₁ none = joinRows .anti p l r₂ none := by
  simp only [joinRows, limitRows]
  apply List.filter_congr
  intro a _
  exact (SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq

theorem joinRows_semi_right_bag_exact (p : Pred) (l : Table) {r₁ r₂ : Table}
    (hr : BagEq r₁ r₂) :
    joinRows .semi p l r₁ none = joinRows .semi p l r₂ none :=
  joinRows_semi_right_set_exact p l hr.toSetEq

theorem joinRows_anti_right_bag_exact (p : Pred) (l : Table) {r₁ r₂ : Table}
    (hr : BagEq r₁ r₂) :
    joinRows .anti p l r₁ none = joinRows .anti p l r₂ none :=
  joinRows_anti_right_set_exact p l hr.toSetEq

end SummonDB.DAG
