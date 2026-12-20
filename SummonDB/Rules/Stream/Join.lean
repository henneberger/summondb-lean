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

def onPushRule : Expansion where
  apply g n := match n with
    | .join .inner (.and p q) i j =>
      if onLeft g i p then ⟨[.join .inner q 0 (j + 1), .filter p i], 0⟩ else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k c i j =>
      cases k <;> try rfl
      cases c <;> try rfl
      dsimp only
      split
      · next h =>
        simp only [Replacement.result, List.cons_append, List.nil_append,
          tables_cons, read_cons, Node.exec]
        exact innerPush _ _ _ _ (onLeft_ok db g i _ h)
      · rfl
    | _ => rfl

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
