import SummonDB.Rules.Predicate.Facts
import SummonDB.Metadata.Width
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rewrite.Expansion

namespace SummonDB.Rules.Stream
open DAG

private theorem left_test (p : Pred) (a b : Row) (h : predColsBelow a.length p) :
    test p (a ++ b) = test p a := by
  simp only [test, pred_eval_append_left a b p h]

theorem innerPush (p q : Pred) (l r : Table)
    (h : ∀ a ∈ l, predColsBelow a.length p = true) :
    joinRows .inner q (l.filter (test p)) r = joinRows .inner (.and p q) l r := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a (by simp)
    simp only [joinRows] at ht ⊢
    simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
    cases e : test p a <;>
      simp [List.filter_map, Function.comp_def, test_and, left_test p a _ ha, e, ht]

theorem leftRedundant (p q : Pred) (w : Nat) (l r : Table)
    (h : ∀ a ∈ l, predColsBelow a.length p = true) :
    (joinRows (.left w) q l r).filter (test p) =
      (joinRows (.left w) (.and p q) l r).filter (test p) := by
  simp only [joinRows, limitRows, List.filter_flatMap]
  apply List.flatMap_congr
  intro a ha
  have hp := h a ha
  cases e : test p a
  · have drop (xs : Table) : (extend a (some w) xs).filter (test p) = [] := by
      cases xs <;> simp [extend, List.filter_map, Function.comp_def, left_test p a _ hp, e]
    rw [drop, drop]
  · simp only [test_and, left_test p a _ hp, e, Bool.true_and]

private def onLeft (g : Graph) (i : Nat) (p : Pred) : Bool :=
  (read (tabulate rowWidthProperty.derive g) i).any fun w => predColsBelow w p

private theorem onLeft_ok (db : DB) (g : Graph) (i : Nat) (p : Pred) (h : onLeft g i p) :
    ∀ a ∈ read (tables db g) i, predColsBelow a.length p = true := by
  unfold onLeft at h
  cases hw : read (tabulate rowWidthProperty.derive g) i with
  | none => simp [hw] at h
  | some w =>
    intro a ha
    rw [rowWidthProperty.correct db trivial g i w hw a ha]
    simpa [hw] using h

private def parts (g : Graph) (i : Nat) (p : Pred) : Pred × Pred :=
  (Pred.ofConjuncts (p.conjuncts.filter (onLeft g i)),
   Pred.ofConjuncts (p.conjuncts.filter fun a => !onLeft g i a))

private theorem parts_test (g : Graph) (i : Nat) (p : Pred) (r : Row) :
    test (.and (parts g i p).1 (parts g i p).2) r = test p r := by
  simp only [parts, test_and, Pred.test_ofConjuncts]
  rw [← Pred.test_conjuncts p r]
  generalize p.conjuncts = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : onLeft g i a <;> simp [h, ← ih, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

private theorem pushParts (db : DB) (g : Graph) (i j : Nat) (p : Pred)
    (h : onLeft g i (parts g i p).1) :
    joinRows .inner (parts g i p).2
      ((read (tables db g) i).filter (test (parts g i p).1)) (read (tables db g) j) =
    joinRows .inner p (read (tables db g) i) (read (tables db g) j) := by
  rw [innerPush _ _ _ _ (onLeft_ok db g i _ h)]
  simp only [joinRows, show test (.and (parts g i p).1 (parts g i p).2) = test p from
    funext (parts_test g i p)]

private def pushInner (g : Graph) (i j : Nat) (p : Pred) : Replacement :=
  let (a,b) := parts g i p
  if a != .const true && onLeft g i a then
    match prior g i with
    | .join .inner (.const true) l r => ⟨[.join .inner b 0 (j+1), .join .inner a l r],0⟩
    | _ => ⟨[.join .inner b 0 (j+1), .filter a i],0⟩
  else .keep (.join .inner p i j)

def onPushRule : Expansion where
  apply g n := match n with
    | .join .inner (.and p q) i j => pushInner g i j (.and p q)
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k c i j =>
      cases k <;> try rfl
      cases c <;> try rfl
      next p q =>
        simp only [pushInner]
        split
        · next h =>
          have hp := pushParts db g i j (.and p q) (Bool.and_eq_true_iff.mp h).2
          split
          · next l r hi =>
            rw [← prior_exec db g i, hi] at hp
            simp only [Node.exec, joinRows, List.filter_filter,
              show ∀ r, test (.const true) r = true from fun _ => rfl, Bool.and_true] at hp
            simp only [Replacement.result, List.cons_append, List.nil_append,
              tables_cons, read_cons, Node.exec]
            rw [← prior_exec db g i, hi]
            exact hp
          · exact hp
        · rfl
    | _ => rfl

-- A predicate can travel down at most one join per bottom-up rebuild.
private def pushChain (m : MultiRoot) : Nat → MultiRoot
  | 0 => m
  | n+1 =>
    let next := m.step (onPushRule.toPass "stream.streamjoin-on-pushdown")
    if next == m then m else pushChain next n

private theorem pushChain_sound (db : DB) (m : MultiRoot) (n : Nat) :
    (pushChain m n).eval db = m.eval db := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [pushChain]
    split
    · rfl
    · rw [ih, MultiRoot.step_sound]

def onPushPass : Pass where
  name := "stream.streamjoin-on-pushdown"
  run m := pushChain m (m.graph.countP fun | .join .inner .. => true | _ => false)
  preserves db m := pushChain_sound db m _

def leftRedundantRule : Expansion where
  apply g n := match n with
    | .filter p k =>
      match prior g k with
      | .join (.left w) (.and t q) i j =>
        if p == t && onLeft g i p then
          ⟨[.filter p 0, .join (.left w) q i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p k =>
      simp only []
      cases hp : prior g k with
      | join kind c i j =>
        cases kind <;> try rfl
        cases c <;> try rfl
        dsimp only
        split
        · next h =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g k, hp]
          simp only [Node.exec, ← h.1]
          exact leftRedundant _ _ _ _ _ (onLeft_ok db g i _ h.2)
        · rfl
      | _ => rfl
    | _ => rfl

end SummonDB.Rules.Stream
