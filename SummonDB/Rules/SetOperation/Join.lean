import SummonDB.Rules.SetOperation.Simplify
import SummonDB.Rules.Aggregate.Distinct

namespace SummonDB.DAG

private def tupleEq (w : Nat) (cols : List Nat) : Pred :=
  cols.foldr (fun i p => .and (.notDistinct (.col i) (.col (w+i))) p) (.const true)

private theorem tupleEq_test (w : Nat) (x y : Row) (hx : x.length = w) (hy : y.length = w) :
    test (tupleEq w (List.range w)) (x ++ y) = true ↔ x = y := by
  have hs (cols : List Nat) (h : ∀ i ∈ cols, i < w) :
      test (tupleEq w cols) (x ++ y) = true ↔ ∀ i ∈ cols, x[i]? = y[i]? := by
    induction cols with
    | nil => simp [tupleEq, test, Pred.eval, Truth.accept]
    | cons i cols ih =>
      have hi := h i (by simp)
      have hx' : i < x.length := by omega
      have hy' : i < y.length := by omega
      have hj : x.length ≤ w+i := by omega
      change test (.and _ (tupleEq w cols)) _ = true ↔ _
      rw [test_and, Bool.and_eq_true, ih (fun j hj => h j (by simp [hj]))]
      simp [test, Pred.eval, Truth.accept, Expr.eval, Row.atCol, List.getElem?_append_left hx',
        List.getElem?_append_right hj, hx, hi, List.getElem?_eq_getElem hx', List.getElem?_eq_getElem hy']
  rw [hs _ (fun _ h => List.mem_range.mp h)]
  constructor
  · intro h
    apply List.ext_getElem (hx.trans hy.symm)
    intro i hi hj
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
      h i (List.mem_range.mpr (by omega))
  · rintro rfl i _; rfl

theorem setJoin_sound (keep : Bool) (w : Nat) (l r : Table) (hn : w ≠ 0)
    (hl : ∀ x ∈ l, List.length x = w) (hr : ∀ x ∈ r, List.length x = w) :
    joinRows (if keep then .semi else .anti) (tupleEq w (List.range w))
      ((distinctGroup w).run l) r = matchBag keep l.eraseDups r := by
  rw [distinctGroup_sound w _ hn hl, matchBag_nodup_eq_filter keep (SetEq.nodup_eraseDups l)]
  have hm (x : Row) (hx : x ∈ l.eraseDups) :
      (r.filter fun y => test (tupleEq w (List.range w)) (x ++ y)).isEmpty = !r.contains x := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
    constructor
    · intro h hx'
      exact h x hx' ((tupleEq_test w x x (hl x (SetEq.mem_eraseDups.mp hx)) (hr x hx')).mpr rfl)
    · intro h y hy he
      exact h (((tupleEq_test w x y (hl x (SetEq.mem_eraseDups.mp hx)) (hr y hy)).mp he).symm ▸ hy)
  cases keep <;> simp only [joinRows, limitRows, Bool.false_eq_true, ↓reduceIte] <;>
    apply List.filter_congr <;> intro x hx <;> simp [hm x hx]

private def setJoin (g : Graph) (keep : Bool) (i j : Nat) (n : Node) : Replacement :=
  let widths := tabulate rowWidthProperty.derive g
  match read widths i with
  | some w =>
    if w ≠ 0 ∧ read widths j = some w then
      ⟨[.join (if keep then .semi else .anti) (tupleEq w (List.range w)) 0 (j+1),
        .aggregate (distinctGroup w) i], 0⟩
    else .keep n
  | none => .keep n

def setJoinRule : Expansion where
  apply g n := match n with
    | .intersect false i j => setJoin g true i j n
    | .minus false i j => setJoin g false i j n
    | _ => .keep n
  sound db g n := by
    split
    all_goals try rfl
    all_goals
      unfold setJoin
      dsimp only
      split
      · next w hw =>
        split
        · next h =>
          first
          | exact setJoin_sound true w _ _ h.1 (rowWidthProperty.correct db trivial g _ w hw)
              (rowWidthProperty.correct db trivial g _ w h.2)
          | exact setJoin_sound false w _ _ h.1 (rowWidthProperty.correct db trivial g _ w hw)
              (rowWidthProperty.correct db trivial g _ w h.2)
        · rfl
      · rfl

end SummonDB.DAG
