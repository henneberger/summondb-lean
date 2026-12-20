import SummonDB.Metadata.Width
import SummonDB.Metadata.Schema.Inference
import SummonDB.Semantics.NullLaws
import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

def literalMembership (c : Nat) : Table → Pred
  | [] => .const false
  | r :: rs => .or (.eq (.col c) (.lit (r.atCol 0))) (literalMembership c rs)

private theorem membership_test (c : Nat) (a : Row) (hc : c < a.length) (rs : Table) :
    test (literalMembership c rs) a =
    !(rs.filter (fun b => test (.eq (.col c) (.col a.length)) (a ++ b))).isEmpty := by
  induction rs with
  | nil => rfl
  | cons b bs ih =>
    have h : test (.eq (.col c) (.col a.length)) (a ++ b) =
        test (.eq (.col c) (.lit (b.atCol 0))) a := by
      simp [test, Pred.eval, Expr.eval, Row.atCol, List.getElem?_append_left hc,
        List.getElem?_append_right]
    have hor (p q : Pred) : test (.or p q) a = (test p a || test q a) := by
      simp [test, Pred.eval]
    rw [literalMembership, hor, ih, List.filter_cons, h]
    cases test (.eq (.col c) (.lit (b.atCol 0))) a <;> rfl

theorem membership_sound (g : Graph) (i c w : Nat)
    (hw : read (tabulate rowWidthProperty.derive g) i = some w) (hc : c < w)
    (db : DB) (rs : Table) :
    (read (tables db g) i).filter (test (literalMembership c rs)) =
      joinRows .semi (.eq (.col c) (.col w)) (read (tables db g) i) rs := by
  unfold joinRows
  apply List.filter_congr
  intro a ha
  have h := rowWidthProperty.correct db trivial g i w hw a ha
  subst w
  exact membership_test c a hc rs

def expandMembership : Expansion where
  apply g n := match n with
    | .join .semi (.eq (.col c) (.col w)) i j =>
      match prior g j with
      | .values [_] rs =>
        if read (tabulate rowWidthProperty.derive g) i = some w ∧ c < w ∧ rs.length ≤ 16 then
          .keep (.filter (literalMembership c rs) i)
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next c w i j =>
      split
      · next t rs hj =>
        split
        · next h =>
          change (read (tables db g) i).filter (test (literalMembership c rs)) =
            joinRows .semi (.eq (.col c) (.col w)) _ (read (tables db g) j)
          rw [← prior_exec db g j, hj]
          exact membership_sound g i c w h.1 h.2.1 db rs
        · rfl
      · rfl
    · rfl

private theorem membership_append (c : Nat) (xs ys : Table) (r : Row) :
    test (literalMembership c (xs ++ ys)) r =
      (test (literalMembership c xs) r || test (literalMembership c ys) r) := by
  induction xs with
  | nil => simp [literalMembership, test, Pred.eval, Truth.accept]
  | cons x xs ih =>
    have hor (p q : Pred) : test (.or p q) r = (test p r || test q r) := by
      simp [test, Pred.eval]
    simp only [List.cons_append, literalMembership, hor, ih, Bool.or_assoc]

private def gather (c : Nat) : Pred → Option Table
  | .eq (.col i) (.lit x) => if i = c then some [[x]] else none
  | .or p q => do return (← gather c p) ++ (← gather c q)
  | _ => none

private theorem gather_test (c : Nat) (p : Pred) (xs : Table) (h : gather c p = some xs)
    (r : Row) : test (literalMembership c xs) r = test p r := by
  induction p generalizing xs with
  | or p q hp hq =>
    simp only [gather, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [membership_append, hp _ ha, hq _ hb]
    simp [test, Pred.eval]
  | eq a b =>
    cases a <;> cases b <;> simp [gather] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [literalMembership, test, Pred.eval, Expr.eval, Row.atCol, Truth.accept]
  | _ => simp [gather] at h

private def lower (g : Graph) (i c : Nat) (p : Pred) : Replacement :=
  match read (tabulate rowWidthProperty.derive g) i, gather c p with
  | some w, some rs =>
    if c < w then
      let t := (rs.findSome? fun r => if r.atCol 0 == .null then none else (r.atCol 0).type?).getD .number
      ⟨[.join .semi (.eq (.col c) (.col w)) (i+1) 0, .values [t] rs], 0⟩
    else .keep (.filter p i)
  | _, _ => .keep (.filter p i)

private theorem lower_sound (db : DB) (g : Graph) (i c : Nat) (p : Pred) :
    (lower g i c p).result db g = (read (tables db g) i).filter (test p) := by
  unfold lower
  split
  · next w rs hw hr =>
    split
    · next hc =>
      simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons, Node.exec]
      change joinRows .semi (.eq (.col c) (.col w)) (read (tables db g) i) rs = _
      rw [← membership_sound g i c w hw hc db rs, funext (gather_test c p rs hr)]
    · rfl
  · rfl

def lowerMembership : Expansion where
  apply g n := match n with
    | .filter (.or (.eq (.col c) (.lit v)) q) i => lower g i c (.or (.eq (.col c) (.lit v)) q)
    | _ => .keep n
  sound db g n := by
    split
    · exact lower_sound db g _ _ _
    · rfl

def membershipRules : List Rule :=
  [.ofExpansion ⟨"expr.in-list", "predicate", [.explore], 41,
     fun | .join .semi (.eq (.col _) (.col _)) .. => true | _ => false⟩ expandMembership,
   .ofExpansion ⟨"expr.or-to-saop", "predicate", [.explore], 42,
     fun | .filter (.or ..) _ => true | _ => false⟩ lowerMembership]

end SummonDB.DAG
