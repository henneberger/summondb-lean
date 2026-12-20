import SummonDB.Metadata.Width
import SummonDB.Metadata.Schema.Inference
import SummonDB.Semantics.NullLaws
import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

def literalMembership (c : Nat) : Table → Pred
  | [] => .const false
  | r :: rs => .or (.eq (.col c) (.lit (r.atCol 0))) (literalMembership c rs)

private theorem membership_nil (c : Nat) (r : Row) :
    test (literalMembership c []) r = false := by
  simp [literalMembership, test, Pred.eval, Truth.accept]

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

/-! ### `IN`-list normal form -/

private def isList (c : Nat) : Pred → Bool
  | .eq (.col i) (.lit _) => i == c
  | .or p q => isList c p && isList c q
  | _ => false

private def gather (c : Nat) : Pred → Option Table
  | .eq (.col i) (.lit x) => if i = c then some [[x]] else none
  | .or p q => do return (← gather c p) ++ (← gather c q)
  | _ => none

private theorem gather_or (c : Nat) (p q : Pred) (rs : Table)
    (h : gather c (.or p q) = some rs) :
    ∃ xs ys, gather c p = some xs ∧ gather c q = some ys ∧ rs = xs ++ ys := by
  simp only [gather, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨xs, hxs, ys, hys, rfl⟩ := h
  exact ⟨xs, ys, hxs, hys, rfl⟩

private theorem membership_or_append (c : Nat) (xs ys : Table) :
    literalMembership c (xs ++ ys) = .or (literalMembership c xs) (literalMembership c ys) := by
  induction xs with
  | nil => simp [literalMembership]
  | cons z zs ih =>
    simp only [List.cons_append, literalMembership]
    rw [ih]

private theorem isList_membership {c : Nat} {p : Pred} (h : isList c p = true) :
    ∃ xs, p = literalMembership c xs := by
  cases p with
  | eq a b =>
    cases a with
    | col i =>
      cases b with
      | lit x =>
        simp only [isList, beq_iff_eq] at h
        subst h
        exact ⟨[[x]], by simp [literalMembership]⟩
      | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp [isList] at h
    | lit _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp [isList] at h
  | or p q =>
    simp only [isList, Bool.and_eq_true] at h
    obtain ⟨hp, hq⟩ := h
    obtain ⟨xs, hxs⟩ := isList_membership hp
    obtain ⟨ys, hys⟩ := isList_membership hq
    exact ⟨xs ++ ys, by rw [hxs, hys, membership_or_append]⟩
  | const _ | unknown | isNull _ | notDistinct .. | gt .. | and .. | neg _ =>
    simp [isList] at h

private theorem gather_test {c : Nat} {p : Pred} {xs : Table}
    (h : isList c p = true) (hr : gather c p = some xs) (r : Row) :
    test (literalMembership c xs) r = test p r := by
  cases p with
  | eq a b =>
    cases a with
    | col i =>
      cases b with
      | lit y =>
        simp only [isList, beq_iff_eq] at h
        subst h
        simp only [gather, if_pos rfl, Option.some.injEq] at hr
        subst hr
        simp [literalMembership, test, Pred.eval, Expr.eval, Row.atCol, Truth.accept]
      | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp [isList] at h
    | lit _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp [isList] at h
  | or p q =>
    simp only [isList, Bool.and_eq_true] at h
    obtain ⟨hp, hq⟩ := h
    obtain ⟨as, has, bs, hbs, rfl⟩ := gather_or c p q xs hr
    have ha := gather_test hp has r
    have hb := gather_test hq hbs r
    rw [membership_or_append]
    simp only [test, Pred.eval] at ha hb ⊢
    rw [ha, hb]
    simp [Pred.eval]
  | const _ | unknown | isNull _ | notDistinct .. | gt .. | and .. | neg _ =>
    simp [isList] at h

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

def membershipRules : List Rule :=
  [.ofExpansion ⟨"expr.in-list", "predicate", [.explore], 41,
     fun | .join .semi (.eq (.col _) (.col _)) .. => true | _ => false⟩ expandMembership]

end SummonDB.DAG
