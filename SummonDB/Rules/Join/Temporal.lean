import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Width
import SummonDB.Semantics.NullLaws

namespace SummonDB.DAG

private theorem first_hit (p : Row → Bool) (rs : Table) :
    (rs.find? p).toList = (rs.filter p).take 1 := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.filter_cons]
    cases p x <;> simp [ih]

private def temporalKind : Option Nat → JoinKind
  | some w => .left w
  | none => .inner

theorem temporal_sound (s : AsOf) (w : Nat) (l r : Table)
    (h : ∀ a ∈ l, a.length = w) (ht : s.leftTime < w) :
    s.run l r = joinRows (temporalKind s.rightWidth)
      (.and (.neg (.gt (.col (w + s.rightTime)) (.col s.leftTime))) s.condition)
      l (orderRows [{col := s.rightTime, descending := true}] r) (some 1) := by
  let sorted := orderRows [{col := s.rightTime, descending := true}] r
  let q : Pred := .and (.neg (.gt (.col (w+s.rightTime)) (.col s.leftTime))) s.condition
  have align : s.run l r = l.flatMap (fun a =>
      SummonDB.extend a s.rightWidth ((sorted.filter fun b => test q (a ++ b)).take 1)) := by
    unfold AsOf.run
    apply List.flatMap_congr
    intro a ha
    dsimp only
    rw [first_hit]
    congr 3
    funext b
    have hw := h a ha
    subst w
    unfold q
    rw [test_and]
    simp only [test, Pred.eval, Expr.eval, Cell.sqlGt, Row.atCol,
      List.getElem?_append_left ht, List.getElem?_append_right (Nat.le_add_right a.length _),
      Nat.add_sub_cancel_left]
    cases (b[s.rightTime]?.getD Cell.null).compare? (a[s.leftTime]?.getD Cell.null) with
    | none => rfl
    | some o => cases o <;> rfl
  rw [align]
  cases s.rightWidth <;> rfl

private def asOfCandidate (g : Graph) (pad : Option Nat) (rcol lcol : Nat) (p : Pred)
    (i j : Nat) : Replacement :=
  let original := Replacement.keep (.correlate (temporalKind pad)
    (.and (.neg (.gt (.col rcol) (.col lcol))) p) (some 1) i j)
  match read (tabulate rowWidthProperty.derive g) i, prior g j with
  | some w, .sort [⟨t,true,false⟩] 0 none k =>
    if lcol < w ∧ rcol = w + t then
      .keep (.asofJoin ⟨p,lcol,t,pad⟩ i k)
    else original
  | _, _ => original

private theorem candidate_sound (db : DB) (g : Graph) (pad : Option Nat) (rcol lcol : Nat)
    (p : Pred) (i j : Nat) :
    (asOfCandidate g pad rcol lcol p i j).result db g =
      joinRows (temporalKind pad) (.and (.neg (.gt (.col rcol) (.col lcol))) p)
        (read (tables db g) i) (read (tables db g) j) (some 1) := by
  unfold asOfCandidate
  dsimp only
  split
  · next w t k hw hj =>
    split
    · next h =>
      obtain ⟨ht, rfl⟩ := h
      rw [← prior_exec db g j, hj]
      exact temporal_sound ⟨p,lcol,t,pad⟩ w _ _ (rowWidthProperty.correct db trivial g i w hw) ht
    · rfl
  · rfl

def temporalRule : Rule :=
  .ofExpansion ⟨"phys.asof-join", "physical", [.explore], 39,
    fun | .correlate _ _ (some 1) .. => true | _ => false⟩ {
    apply := fun g n => match n with
      | .correlate .inner (.and (.neg (.gt (.col b) (.col a))) p) (some 1) i j =>
        asOfCandidate g none b a p i j
      | .correlate (.left w) (.and (.neg (.gt (.col b) (.col a))) p) (some 1) i j =>
        asOfCandidate g (some w) b a p i j
      | _ => .keep n
    sound := by
      intro db g n
      split
      · exact candidate_sound db g none _ _ _ _ _
      · exact candidate_sound db g (some _) _ _ _ _ _
      · rfl }

end SummonDB.DAG
