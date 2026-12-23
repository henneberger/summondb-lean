import SummonDB.Rules.Join.SemiPullup
import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Rules.Predicate.Unshift
import SummonDB.Rules.Factorization.Rollup
import SummonDB.Metadata.Width
import SummonDB.Rules.Aggregate.UnionPushdown

/-!
# Verified `SUM` / `AVG` / `COUNT` Pre-Aggregation Rollup (`factor.equijoin-sum-rollup`)

Pushes child-side `SUM`, `AVG`, `COUNT(*)`, and `COUNT(expr)` pre-aggregation below an inner
equijoin when grouping keys depend only on parent columns (or the child join key itself),
including when `.project`, `.filter`, or `.calc` nodes intervene between the aggregate and
the inner join.

Targets TPC-H Q3, Q10, Q18, and Q19 patterns directly on `SummonDB`'s `DAG.Node`,
`DAG.Expansion`, and `DAG.Rule` with exact list equality (`=`) — preserving NULL semantics,
empty groups, duplicate parent keys, and compatibility with downstream `SORT ... LIMIT`.
-/
namespace SummonDB.Factorization.SumRollupRule

open SummonDB
open SummonDB.Factorization.Rollup

/-! ## 1. Expression & predicate analysis -/

/-- Decidable check that every column referenced in `e` is `< w` or equals `fk`. -/
def parentOrFkExpr (w fk : Nat) : Expr → Bool
  | .abs x => parentOrFkExpr w fk x
  | .lit _ => true
  | .col i => decide (i < w) || i == fk
  | .add a b => parentOrFkExpr w fk a && parentOrFkExpr w fk b
  | .mul a b => parentOrFkExpr w fk a && parentOrFkExpr w fk b
  | .call _ a b => parentOrFkExpr w fk a && parentOrFkExpr w fk b

/-- Replace every occurrence of `.col fromCol` with `.col toCol`. -/
def replaceCol (fromCol toCol : Nat) : Expr → Expr
  | .abs x => .abs (replaceCol fromCol toCol x)
  | .lit v => .lit v
  | .col i => if i == fromCol then .col toCol else .col i
  | .add a b => .add (replaceCol fromCol toCol a) (replaceCol fromCol toCol b)
  | .mul a b => .mul (replaceCol fromCol toCol a) (replaceCol fromCol toCol b)
  | .call op a b => .call op (replaceCol fromCol toCol a) (replaceCol fromCol toCol b)

theorem parentOrFk_replace_bounded {w fk pk : Nat} (hpk : pk < w) {e : Expr}
    (h : parentOrFkExpr w fk e = true) :
    BoundedCols w (replaceCol fk pk e) := by
  induction e with
  | abs x ih => exact ih h
  | lit _ => trivial
  | col i =>
    simp only [parentOrFkExpr, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    unfold replaceCol
    split
    · exact hpk
    · next hne =>
      have hne' : i ≠ fk := fun heq => hne (beq_iff_eq.mpr heq)
      exact h.resolve_right hne'
  | add a b iha ihb =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | call _ a b iha ihb =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩

theorem parentOrFk_eval_orig {w fk pk : Nat} {a b : Row} (ha : a.length = w)
    (hfk : Row.atCol (a ++ b) fk = Row.atCol a pk) {e : Expr}
    (h : parentOrFkExpr w fk e = true) :
    e.eval (a ++ b) = (replaceCol fk pk e).eval a := by
  induction e with
  | abs x ih => simp [replaceCol, Expr.eval, ih h]
  | lit _ => rfl
  | col i =>
    simp only [parentOrFkExpr, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    unfold replaceCol
    split
    · next heq =>
      have hi : i = fk := beq_iff_eq.mp heq
      subst hi
      exact hfk
    · next hne =>
      have hne' : i ≠ fk := fun heq => hne (beq_iff_eq.mpr heq)
      have hlt : i < a.length := ha.symm ▸ h.resolve_right hne'
      simp [Expr.eval, Row.atCol, List.getElem?_append_left hlt]
  | add x y ihx ihy =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    simp [replaceCol, Expr.eval, ihx h.1, ihy h.2]
  | mul x y ihx ihy =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    simp [replaceCol, Expr.eval, ihx h.1, ihy h.2]
  | call op x y ihx ihy =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    simp [replaceCol, Expr.eval, ihx h.1, ihy h.2]

theorem parentOrFk_eval_rolled {w fk pk : Nat} {a r : Row} (ha : a.length = w)
    (hw : Row.atCol (a ++ r) w = Row.atCol a pk) {e : Expr}
    (h : parentOrFkExpr w fk e = true) :
    (replaceCol fk w e).eval (a ++ r) = (replaceCol fk pk e).eval a := by
  induction e with
  | abs x ih => simp [replaceCol, Expr.eval, ih h]
  | lit _ => rfl
  | col i =>
    simp only [parentOrFkExpr, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    unfold replaceCol
    split
    · exact hw
    · next hne =>
      have hne' : i ≠ fk := fun heq => hne (beq_iff_eq.mpr heq)
      have hlt : i < a.length := ha.symm ▸ h.resolve_right hne'
      simp [Expr.eval, Row.atCol, List.getElem?_append_left hlt]
  | add x y ihx ihy =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    simp [replaceCol, Expr.eval, ihx h.1, ihy h.2]
  | mul x y ihx ihy =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    simp [replaceCol, Expr.eval, ihx h.1, ihy h.2]
  | call op x y ihx ihy =>
    simp only [parentOrFkExpr, Bool.and_eq_true] at h
    simp [replaceCol, Expr.eval, ihx h.1, ihy h.2]

/-- Shift every column index in `e` down by `w`, returning `none` if any column `< w`. -/
def unshiftExpr (w : Nat) : Expr → Option Expr
  | .abs x => (unshiftExpr w x).map .abs
  | .lit v => some (.lit v)
  | .col i => if w ≤ i then some (.col (i - w)) else none
  | .add a b => do return .add (← unshiftExpr w a) (← unshiftExpr w b)
  | .mul a b => do return .mul (← unshiftExpr w a) (← unshiftExpr w b)
  | .call op a b => do return .call op (← unshiftExpr w a) (← unshiftExpr w b)

theorem unshiftExpr_sound {w : Nat} {e e' : Expr} (h : unshiftExpr w e = some e') :
    shiftRight w e' = e := by
  induction e generalizing e' with
  | abs x ih =>
    simp only [unshiftExpr, Option.map_eq_some_iff] at h
    rcases h with ⟨x', hx', rfl⟩
    simp [shiftRight, ih hx']
  | lit v =>
    simp only [unshiftExpr, Option.some.injEq] at h
    subst h; rfl
  | col i =>
    simp only [unshiftExpr] at h
    split at h
    · next hle =>
      simp only [Option.some.injEq] at h
      subst h
      simp [shiftRight, Nat.add_sub_of_le hle]
    · cases h
  | add a b iha ihb =>
    simp only [unshiftExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨a', ha', b', hb', rfl⟩
    simp [shiftRight, iha ha', ihb hb']
  | mul a b iha ihb =>
    simp only [unshiftExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨a', ha', b', hb', rfl⟩
    simp [shiftRight, iha ha', ihb hb']
  | call op a b iha ihb =>
    simp only [unshiftExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨a', ha', b', hb', rfl⟩
    simp [shiftRight, iha ha', ihb hb']

/-- Decidable check that every column referenced in `e` is strictly `< w`. -/
def boundedExpr (w : Nat) : Expr → Bool
  | .abs x => boundedExpr w x
  | .lit _ => true
  | .col i => decide (i < w)
  | .add a b => boundedExpr w a && boundedExpr w b
  | .mul a b => boundedExpr w a && boundedExpr w b
  | .call _ a b => boundedExpr w a && boundedExpr w b

theorem boundedExpr_sound {w : Nat} {e : Expr} (h : boundedExpr w e = true) :
    BoundedCols w e := by
  induction e with
  | abs x ih => exact ih h
  | lit _ => trivial
  | col i => simpa [boundedExpr] using h
  | add a b iha ihb =>
    simp only [boundedExpr, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb =>
    simp only [boundedExpr, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | call _ a b iha ihb =>
    simp only [boundedExpr, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩

/-- Substitute column references in `e` through a projection list `es`. -/
def substExpr (es : List Expr) : Expr → Expr
  | .abs x => .abs (substExpr es x)
  | .lit v => .lit v
  | .col i => es.getD i (.lit .null)
  | .add a b => .add (substExpr es a) (substExpr es b)
  | .mul a b => .mul (substExpr es a) (substExpr es b)
  | .call op a b => .call op (substExpr es a) (substExpr es b)

theorem substExpr_eval (es : List Expr) (e : Expr) (r : Row) :
    (substExpr es e).eval r = e.eval (project es r) := by
  induction e with
  | abs x ih => simp [substExpr, Expr.eval, ih]
  | lit _ => rfl
  | col i =>
    simp only [substExpr, Expr.eval, project, Row.atCol, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases es[i]? <;> rfl
  | add a b iha ihb => simp [substExpr, Expr.eval, iha, ihb]
  | mul a b iha ihb => simp [substExpr, Expr.eval, iha, ihb]
  | call op a b iha ihb => simp [substExpr, Expr.eval, iha, ihb]

/-- Substitute column references in a predicate through a projection list `es`. -/
def substPred (es : List Expr) : Pred → Pred
  | .const b => .const b
  | .unknown => .unknown
  | .isNull a => .isNull (substExpr es a)
  | .notDistinct a b => .notDistinct (substExpr es a) (substExpr es b)
  | .gt a b => .gt (substExpr es a) (substExpr es b)
  | .eq a b => .eq (substExpr es a) (substExpr es b)
  | .and a b => .and (substPred es a) (substPred es b)
  | .or a b => .or (substPred es a) (substPred es b)
  | .neg p => .neg (substPred es p)

theorem substPred_eval (es : List Expr) (p : Pred) (r : Row) :
    (substPred es p).eval r = p.eval (project es r) := by
  induction p with
  | const _ | unknown => rfl
  | isNull a => simp [substPred, Pred.eval, substExpr_eval]
  | notDistinct a b | gt a b | eq a b => simp [substPred, Pred.eval, substExpr_eval]
  | and a b iha ihb | or a b iha ihb => simp [substPred, Pred.eval, iha, ihb]
  | neg p ih => simp [substPred, Pred.eval, ih]

theorem substPred_test (es : List Expr) (p : Pred) (r : Row) :
    test (substPred es p) r = test p (project es r) := by
  simp [test, substPred_eval]

/-- Decidable check that every column referenced in `p` is strictly `< w`. -/
def boundedPred (w : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => boundedExpr w a
  | .notDistinct a b | .gt a b | .eq a b => boundedExpr w a && boundedExpr w b
  | .and a b | .or a b => boundedPred w a && boundedPred w b
  | .neg p => boundedPred w p

theorem boundedPred_eval {w : Nat} {p : Pred} (h : boundedPred w p = true)
    {a b : Row} (ha : a.length = w) :
    p.eval (a ++ b) = p.eval a := by
  induction p with
  | const _ | unknown => rfl
  | isNull x =>
    have hb : BoundedCols a.length x := ha.symm ▸ boundedExpr_sound h
    simp [Pred.eval, eval_append_of_bounded hb]
  | notDistinct x y | gt x y | eq x y =>
    simp only [boundedPred, Bool.and_eq_true] at h
    have hx : BoundedCols a.length x := ha.symm ▸ boundedExpr_sound h.1
    have hy : BoundedCols a.length y := ha.symm ▸ boundedExpr_sound h.2
    simp [Pred.eval, eval_append_of_bounded hx, eval_append_of_bounded hy]
  | and x y ihx ihy | or x y ihx ihy =>
    simp only [boundedPred, Bool.and_eq_true] at h
    simp [Pred.eval, ihx h.1, ihy h.2]
  | neg x ih => simp [Pred.eval, ih h]

/-- Shift every column index in `p` down by `w`, returning `none` if any column `< w`. -/
def unshiftPred (w : Nat) : Pred → Option Pred
  | .const b => some (.const b)
  | .unknown => some .unknown
  | .isNull a => (unshiftExpr w a).map .isNull
  | .notDistinct a b => do return .notDistinct (← unshiftExpr w a) (← unshiftExpr w b)
  | .gt a b => do return .gt (← unshiftExpr w a) (← unshiftExpr w b)
  | .eq a b => do return .eq (← unshiftExpr w a) (← unshiftExpr w b)
  | .and a b => do return .and (← unshiftPred w a) (← unshiftPred w b)
  | .or a b => do return .or (← unshiftPred w a) (← unshiftPred w b)
  | .neg p => (unshiftPred w p).map .neg

theorem unshiftPred_eval {w : Nat} {p p' : Pred} (h : unshiftPred w p = some p')
    {a b : Row} (ha : a.length = w) :
    p.eval (a ++ b) = p'.eval b := by
  induction p generalizing p' with
  | const v =>
    simp only [unshiftPred, Option.some.injEq] at h; subst h; rfl
  | unknown =>
    simp only [unshiftPred, Option.some.injEq] at h; subst h; rfl
  | isNull x =>
    simp only [unshiftPred, Option.map_eq_some_iff] at h
    rcases h with ⟨x', hx', rfl⟩
    have hs := unshiftExpr_sound hx'
    rw [← hs, ← ha]
    simp [Pred.eval, shiftRight_eval]
  | notDistinct x y | gt x y | eq x y =>
    simp only [unshiftPred, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨x', hx', y', hy', rfl⟩
    rw [← unshiftExpr_sound hx', ← unshiftExpr_sound hy', ← ha]
    simp [Pred.eval, shiftRight_eval]
  | and x y ihx ihy | or x y ihx ihy =>
    simp only [unshiftPred, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨x', hx', y', hy', rfl⟩
    simp [Pred.eval, ihx hx', ihy hy']
  | neg x ih =>
    simp only [unshiftPred, Option.map_eq_some_iff] at h
    rcases h with ⟨x', hx', rfl⟩
    simp [Pred.eval, ih hx']

/-- Conjoin two predicates, simplifying `.const true` identities. -/
def andPred (a b : Pred) : Pred :=
  match a, b with
  | .const true, p => p
  | p, .const true => p
  | p, q => .and p q

theorem andPred_test (a b : Pred) (r : Row) :
    test (andPred a b) r = (test a r && test b r) := by
  unfold andPred
  cases a with
  | const va =>
    cases va
    · cases b with
      | const vb => cases vb <;> simp [test, Pred.eval, Truth.accept_and, Truth.accept]
      | _ => simp [test, Pred.eval, Truth.accept_and, Truth.accept]
    · simp [test, Pred.eval, Truth.accept]
  | _ =>
    cases b with
    | const vb =>
      cases vb
      · simp [test, Pred.eval, Truth.accept_and, Truth.accept]
      · simp [test, Pred.eval, Truth.accept]
    | _ => simp [test, Pred.eval, Truth.accept_and]

/-- Split a single predicate that depends exclusively on parent or child columns. -/
def splitAtom (w : Nat) (p : Pred) : Option (Pred × Pred) :=
  if p == .const true then some (.const true, .const true)
  else if boundedPred w p then some (p, .const true)
  else (unshiftPred w p).map fun p' => (.const true, p')

theorem splitAtom_test {w : Nat} {p pL pR : Pred} (h : splitAtom w p = some (pL, pR))
    {a b : Row} (ha : a.length = w) :
    test p (a ++ b) = (test pL a && test pR b) := by
  unfold splitAtom at h
  split at h
  · next ht =>
    have hp : p = .const true := beq_iff_eq.mp ht
    subst hp
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · split at h
    · next hbd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [test, boundedPred_eval hbd ha, Pred.eval, Truth.accept]
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨p', hun, rfl, rfl⟩
      simp [test, unshiftPred_eval hun ha, Pred.eval, Truth.accept]

/-- Split a join-level predicate into independent `(parentPred, childPred)` conjuncts. -/
def splitPred (w : Nat) : Pred → Option (Pred × Pred)
  | .and a b =>
    match splitAtom w (.and a b) with
    | some res => some res
    | none => do
      let (la, ra) ← splitPred w a
      let (lb, rb) ← splitPred w b
      return (andPred la lb, andPred ra rb)
  | p => splitAtom w p

theorem splitPred_test {w : Nat} {p pL pR : Pred} (h : splitPred w p = some (pL, pR))
    {a b : Row} (ha : a.length = w) :
    test p (a ++ b) = (test pL a && test pR b) := by
  induction p generalizing pL pR with
  | and x y ihx ihy =>
    simp only [splitPred] at h
    cases hat : splitAtom w (.and x y) with
    | some res =>
      rw [hat] at h
      simp only [Option.some.injEq] at h
      subst h
      exact splitAtom_test hat ha
    | none =>
      rw [hat] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨la, ra⟩, hla, ⟨lb, rb⟩, hlb, rfl, rfl⟩
      simp only [test, Pred.eval, Truth.accept_and]
      rw [show Truth.accept (x.eval (a ++ b)) = test x (a ++ b) from rfl,
          show Truth.accept (y.eval (a ++ b)) = test y (a ++ b) from rfl,
          show Truth.accept ((andPred la lb).eval a) = test (andPred la lb) a from rfl,
          show Truth.accept ((andPred ra rb).eval b) = test (andPred ra rb) b from rfl,
          ihx hla, ihy hlb, andPred_test, andPred_test]
      cases test la a <;> cases test ra b <;> cases test lb a <;> cases test rb b <;> rfl
  | const _ | unknown | isNull _ | notDistinct _ _ | gt _ _ | eq _ _ | or _ _ | neg _ =>
    exact splitAtom_test h ha

theorem joinRows_inner_filter_split (joinPred p pL pR : Pred) (w : Nat)
    (parent child : Table) (hw : ∀ a ∈ parent, a.length = w)
    (hsplit : splitPred w p = some (pL, pR)) :
    (joinRows .inner joinPred parent child).filter (test p) =
      joinRows .inner joinPred (parent.filter (test pL)) (child.filter (test pR)) := by
  rw [inner_join_eq_flatMap, inner_join_eq_flatMap, List.filter_flatMap]
  induction parent with
  | nil => rfl
  | cons a as ih =>
    have ha : a.length = w := hw a (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    simp only [List.flatMap_cons, List.filter_cons]
    cases hpl : test pL a with
    | false =>
      have hnil : ((matchingChildren joinPred child a).map (a ++ ·)).filter (test p) = [] := by
        rw [List.filter_map]
        have hf : (matchingChildren joinPred child a).filter (test p ∘ (a ++ ·)) = [] :=
          List.filter_eq_nil_iff.mpr fun b _ => by
            simp only [Function.comp_def, splitPred_test hsplit ha, hpl, Bool.false_and]
            decide
        rw [hf]; rfl
      simpa [hnil] using hrest
    | true =>
      simp only [List.flatMap_cons]
      congr 1
      rw [List.filter_map]
      congr 1
      simp only [matchingChildren, List.filter_filter]
      apply List.filter_congr
      intro b _
      simp only [Function.comp_def, splitPred_test hsplit ha, hpl, Bool.true_and, Bool.and_comm]

/-- Extract `(pk, fk')` from an equijoin predicate `.eq (.col i) (.col j)` (in either direction). -/
def extractEquiKeys (w : Nat) : Pred → Option (Nat × Nat)
  | .eq (.col i) (.col j) =>
    if i < w && w ≤ j then some (i, j - w)
    else if j < w && w ≤ i then some (j, i - w)
    else none
  | _ => none

private theorem cell_sqlEq_comm (x y : Cell) : x.sqlEq y = y.sqlEq x := by
  unfold Cell.sqlEq
  by_cases hx : x = .null <;> by_cases hy : y = .null
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp only [hx, hy, or_self, ↓reduceIte]
    exact congrArg some (Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (of_decide_eq_true h).symm,
      fun h => decide_eq_true (of_decide_eq_true h).symm⟩)

theorem extractEquiKeys_sound {w : Nat} {jp : Pred} {pk fk' : Nat}
    (h : extractEquiKeys w jp = some (pk, fk')) :
    pk < w ∧ ∀ r, test jp r = test (.eq (.col pk) (.col (w + fk'))) r := by
  cases jp with
  | eq a b =>
    cases a with
    | col i =>
      cases b with
      | col j =>
        simp only [extractEquiKeys] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨hc.1, fun r => by rw [Nat.add_sub_of_le hc.2]⟩
        · split at h
          · next hc =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨hc.1, fun r => ?_⟩
            rw [Nat.add_sub_of_le hc.2]
            simp [test, Pred.eval, Expr.eval, cell_sqlEq_comm]
          · cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem joinRows_inner_pred_congr {p q : Pred} (h : ∀ r, test p r = test q r)
    (l r : Table) : joinRows .inner p l r = joinRows .inner q l r := by
  simp only [joinRows]
  exact congrArg (fun f => (l.flatMap fun a => r.map (a ++ ·)).filter f) (funext h)

/-! ## 2. Composing `Grouping` with an intervening `.project` -/

def substAggregate (es : List Expr) : Aggregate → Aggregate
  | .count => .count
  | .countExpr e => .countExpr (substExpr es e)
  | .sum e => .sum (substExpr es e)
  | .avg e => .avg (substExpr es e)
  | .min e => .min (substExpr es e)
  | .max e => .max (substExpr es e)

def substAggCall (es : List Expr) (c : AggCall) : AggCall :=
  { fn := substAggregate es c.fn, distinct := c.distinct, filter := substPred es c.filter, order := [] }

def substGrouping (es : List Expr) (spec : Grouping) : Grouping :=
  { keys := spec.keys.map (substExpr es)
    sets := spec.sets
    calls := spec.calls.map (substAggCall es) }

private theorem project_subst (es ks : List Expr) (r : Row) :
    project (ks.map (substExpr es)) r = project ks (project es r) := by
  simp only [project, List.map_map]
  apply List.map_congr_left
  intro e _
  exact substExpr_eval es e r

private theorem numbers_map_project (es : List Expr) (e : Expr) (t : Table) :
    numbers e (t.map (project es)) = numbers (substExpr es e) t := by
  simp only [numbers, List.filterMap_map, Function.comp_def, substExpr_eval]

private theorem present_map_project (es : List Expr) (e : Expr) (t : Table) :
    (present e (t.map (project es))).length = (present (substExpr es e) t).length := by
  simp only [present, List.filter_map, List.length_map, Function.comp_def, substExpr_eval]

theorem AggCall.run_map_project (es : List Expr) (c : AggCall)
    (hd : c.distinct = false) (hf : c.filter = .const true) (t : Table) :
    c.run (t.map (project es)) = (substAggCall es c).run t := by
  rw [← AggCall.run_strip_order]
  simp only [AggCall.run, substAggCall, hd, hf, substPred, Bool.false_eq_true, ↓reduceIte,
    orderRows, List.isEmpty_nil, FilterLaws.filter_const_true]
  cases c.fn with
  | count => simp [substAggregate, Aggregate.eval, SummonDB.count]
  | countExpr e =>
    simp [substAggregate, Aggregate.eval, SummonDB.count, present_map_project]
  | sum e =>
    simp [substAggregate, Aggregate.eval, numbers_map_project]
  | avg e =>
    simp [substAggregate, Aggregate.eval, SummonDB.avg, numbers_map_project]
  | min e =>
    simp [substAggregate, Aggregate.eval, numbers_map_project]
  | max e =>
    simp [substAggregate, Aggregate.eval, numbers_map_project]

theorem Grouping.run_map_project (es : List Expr) (spec : Grouping)
    (hsets : spec.sets = none)
    (hcalls : ∀ c ∈ spec.calls, c.distinct = false ∧ c.filter = .const true) (t : Table) :
    spec.run (t.map (project es)) = (substGrouping es spec).run t := by
  unfold Grouping.run substGrouping
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hz1 : ∀ r, ((project spec.keys r).zipIdx.map fun (x, i) =>
      if (List.range spec.keys.length).contains i then x else Cell.null) = project spec.keys r :=
    zipIdx_proj_range spec.keys
  have hz2 : ∀ r, ((project (spec.keys.map (substExpr es)) r).zipIdx.map fun (x, i) =>
      if (List.range (spec.keys.map (substExpr es)).length).contains i then x else Cell.null) =
      project (spec.keys.map (substExpr es)) r :=
    zipIdx_proj_range (spec.keys.map (substExpr es))
  simp only [hz1, hz2]
  simp only [List.length_map]
  have hmap_key : (t.map (project es)).map (project spec.keys) =
      t.map (project (spec.keys.map (substExpr es))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    exact (project_subst es spec.keys r).symm
  rw [hmap_key]
  cases hlen : spec.keys.length with
  | zero =>
    simp only [List.range_zero, List.isEmpty_nil, ↓reduceIte, List.replicate_zero,
      List.map_cons, List.map_nil, List.nil_append, List.cons.injEq, and_true]
    have hknil : spec.keys = [] := List.eq_nil_of_length_eq_zero hlen
    have hf1 : (t.map (project es)).filter (fun r => project spec.keys r == []) = t.map (project es) :=
      List.filter_eq_self.mpr fun r _ => by simp [hknil, project]
    have hf2 : t.filter (fun r => project (spec.keys.map (substExpr es)) r == []) = t :=
      List.filter_eq_self.mpr fun r _ => by simp [hknil, project]
    rw [hf1, hf2, List.map_map]
    apply List.map_congr_left
    intro c hc
    exact AggCall.run_map_project es c (hcalls c hc).1 (hcalls c hc).2 t
  | succ m =>
    have hne : (List.range (m + 1)).isEmpty = false := by simp [List.isEmpty_iff]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    apply List.map_congr_left
    intro k _
    congr 1
    rw [List.filter_map, List.map_map]
    have hfilt : t.filter (fun r => project spec.keys (project es r) == k) =
        t.filter (fun r => project (spec.keys.map (substExpr es)) r == k) := by
      congr 1; funext r; rw [project_subst]
    rw [show ((fun r => project spec.keys r == k) ∘ project es) =
        (fun r => project spec.keys (project es r) == k) from rfl, hfilt]
    apply List.map_congr_left
    intro c hc
    exact AggCall.run_map_project es c (hcalls c hc).1 (hcalls c hc).2 _

/-! ## 3. Decoded rollup calls & pre-aggregated plan specs -/

/-- A single child-column aggregate call eligible for equijoin pre-aggregation rollup. -/
inductive RollupCall where
  | count
  | countExpr (e' : Expr)
  | sum (e' : Expr)
  | avg (e' : Expr)
  deriving Repr, DecidableEq

def decodeCall (w : Nat) (c : AggCall) : Option RollupCall :=
  if !c.distinct && c.filter == .const true then
    match c.fn with
    | .count => some .count
    | .countExpr e => (unshiftExpr w e).map .countExpr
    | .sum e => (unshiftExpr w e).map .sum
    | .avg e => (unshiftExpr w e).map .avg
    | .min _ | .max _ => none
  else none

def RollupCall.toOrig (w : Nat) : RollupCall → Aggregate
  | .count => .count
  | .countExpr e' => .countExpr (shiftRight w e')
  | .sum e' => .sum (shiftRight w e')
  | .avg e' => .avg (shiftRight w e')

theorem decodeCall_sound {w : Nat} {c : AggCall} {rc : RollupCall}
    (h : decodeCall w c = some rc) :
    c.distinct = false ∧ c.filter = .const true ∧ c.fn = rc.toOrig w := by
  unfold decodeCall at h
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    refine ⟨hcond.1, hcond.2, ?_⟩
    cases hfn : c.fn with
    | count =>
      simp only [hfn, Option.some.injEq] at h; subst h; rfl
    | countExpr e =>
      simp only [hfn, Option.map_eq_some_iff] at h
      rcases h with ⟨e', he', rfl⟩
      simp [RollupCall.toOrig, unshiftExpr_sound he']
    | sum e =>
      simp only [hfn, Option.map_eq_some_iff] at h
      rcases h with ⟨e', he', rfl⟩
      simp [RollupCall.toOrig, unshiftExpr_sound he']
    | avg e =>
      simp only [hfn, Option.map_eq_some_iff] at h
      rcases h with ⟨e', he', rfl⟩
      simp [RollupCall.toOrig, unshiftExpr_sound he']
    | min _ | max _ => simp [hfn] at h
  · cases h

/-- Partial aggregates computed per child join key. -/
def RollupCall.innerAggs : RollupCall → List Aggregate
  | .count => [.count]
  | .countExpr e' => [.countExpr e']
  | .sum e' => [.sum e']
  | .avg e' => [.sum e', .countExpr (.add e' (.lit (.num 0)))]

def childGrouping (fk' : Nat) (innerAggs : List Aggregate) : Grouping where
  keys := [.col fk']
  sets := none
  calls := innerAggs.map fun f => { fn := f }

def outerGrouping (outerKeys : List Expr) (w numInner : Nat) : Grouping where
  keys := outerKeys
  sets := none
  calls := (List.range numInner).map fun off => { fn := .sum (.col (w + 1 + off)) }

/-- Whether a post-projection is needed to finalize `AVG` division or global `COUNT` zero-coalescing. -/
def needsPostProject (isGlobal : Bool) (rcs : List RollupCall) : Bool :=
  rcs.any fun
    | .avg _ => true
    | .count | .countExpr _ => isGlobal
    | .sum _ => false

def postCallExprs (isGlobal : Bool) (base : Nat) : List RollupCall → Nat → List Expr
  | [], _ => []
  | rc :: rest, off =>
    match rc with
    | .sum _ => .col (base + off) :: postCallExprs isGlobal base rest (off + 1)
    | .count | .countExpr _ =>
      let e := if isGlobal then .call (.coalesce .number) (.col (base + off)) (.lit (.num 0))
               else .col (base + off)
      e :: postCallExprs isGlobal base rest (off + 1)
    | .avg _ =>
      .call .divide (.col (base + off)) (.col (base + off + 1)) ::
        postCallExprs isGlobal base rest (off + 2)

def postProjectExprs (keysLen : Nat) (rcs : List RollupCall) : Option (List Expr) :=
  let isGlobal := keysLen == 0
  if needsPostProject isGlobal rcs then
    some ((List.range keysLen).map Expr.col ++ postCallExprs isGlobal keysLen rcs 0)
  else none

/-! ## 4. Exact `eraseDups` invariance & core rollup theorem -/

private theorem eraseDups_loop_replicate_mem {α : Type} [BEq α] [LawfulBEq α]
    (k : Nat) (x : α) (rest acc : List α) (hx : acc.elem x = true) :
    List.eraseDups.loop (List.replicate k x ++ rest) acc = List.eraseDups.loop rest acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.eraseDups.loop, hx, ↓reduceIte]
    exact ih

theorem eraseDups_flatMap_replicate {α β : Type} [BEq β] [LawfulBEq β]
    (xs : List α) (f : α → β) (n : α → Nat) :
    (xs.flatMap fun a => List.replicate (n a) (f a)).eraseDups =
      (xs.flatMap fun a => if n a = 0 then [] else [f a]).eraseDups := by
  suffices h : ∀ (ys : List α) (acc : List β),
      List.eraseDups.loop (ys.flatMap fun a => List.replicate (n a) (f a)) acc =
        List.eraseDups.loop (ys.flatMap fun a => if n a = 0 then [] else [f a]) acc from
    h xs []
  intro ys
  induction ys with
  | nil => intro acc; rfl
  | cons a ys ih =>
    intro acc
    simp only [List.flatMap_cons]
    cases hn : n a with
    | zero =>
      simp only [List.replicate_zero, ↓reduceIte, List.nil_append]
      exact ih acc
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, List.replicate_succ, List.cons_append,
        List.singleton_append, List.eraseDups.loop]
      cases he : acc.elem (f a) with
      | true =>
        simp only [↓reduceIte]
        rw [eraseDups_loop_replicate_mem m (f a) _ acc he]
        exact ih acc
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hin : (f a :: acc).elem (f a) = true := by simp [List.elem_cons]
        rw [eraseDups_loop_replicate_mem m (f a) _ (f a :: acc) hin]
        exact ih (f a :: acc)

private theorem filter_nodup_eq {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (key : α)
    (hnd : xs.Nodup) (hmem : key ∈ xs) : xs.filter (· == key) = [key] := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hx : x = key
    · subst hx
      have hnone : xs.filter (· == x) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by
          simp only [beq_iff_eq]
          exact fun heq => hnd.1 (heq ▸ hy)
      simp [hnone]
    · simp only [beq_iff_eq, hx, ite_false]
      exact ih hnd.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm hx))

private theorem childGrouping_run_eq (fk' : Nat) (fs : List Aggregate) (child : Table) :
    (childGrouping fk' fs).run child =
      ((child.map fun r => Row.atCol r fk').eraseDups).map fun key =>
        key :: fs.map fun f =>
          ((f.eval (child.filter fun r => Row.atCol r fk' == key)).map Cell.num).getD .null := by
  have h1 : (child.map fun r => [Row.atCol r fk']).eraseDups =
      ((child.map fun r => Row.atCol r fk').eraseDups).map fun k => [k] := by
    have loop : ∀ (ys acc : List Cell),
        List.eraseDups.loop (ys.map fun k => [k]) (acc.map fun k => [k]) =
          (List.eraseDups.loop ys acc).map fun k => [k] := by
      intro ys
      induction ys with
      | nil => intro acc; simp [List.eraseDups.loop, List.map_reverse]
      | cons y ys ih =>
        intro acc
        have hmem : List.elem [y] (acc.map fun k => [k]) = List.elem y acc := by
          induction acc with
          | nil => rfl
          | cons a as iha => simp [List.elem_cons, iha]
        simp only [List.map_cons, List.eraseDups.loop, hmem]
        split
        · exact ih acc
        · exact ih (y :: acc)
    simpa [List.eraseDups] using loop (child.map fun r => Row.atCol r fk') []
  have hrun : (childGrouping fk' fs).run child =
      ((child.map fun r => [Row.atCol r fk']).eraseDups).map fun k =>
        k ++ fs.map fun f =>
          ((f.eval (child.filter fun r => [Row.atCol r fk'] == k)).map Cell.num).getD .null := by
    simp [childGrouping, Grouping.run, project, Expr.eval, AggCall.run, orderRows, test,
      Pred.eval, Truth.accept, List.map_map, Function.comp_def]
  rw [hrun, h1, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, List.cons_append, List.nil_append, List.cons.injEq, true_and]
  have hf : (child.filter fun r => [Row.atCol r fk'] == [k]) =
      (child.filter fun r => Row.atCol r fk' == k) :=
    congrArg (fun p => child.filter p) (funext fun r => by simp)
  rw [hf]

/-- Key structural lemma: for each parent row `a`, the matching rows in `childGrouping` are
empty iff the original matching children are empty, and otherwise form a single row
containing `[Row.atCol a pk]` followed by the partial aggregates over `origMatches a`. -/
private theorem matchingChildren_rolled_eq (pk fk' w : Nat) (fs : List Aggregate) (child : Table)
    (hpk : pk < w) (a : Row) (ha : a.length = w) :
    let orig := matchingChildren (.eq (.col pk) (.col (w + fk'))) child a
    let rolled := (childGrouping fk' fs).run child
    matchingChildren (.eq (.col pk) (.col w)) rolled a =
      if orig.isEmpty then []
      else [Row.atCol a pk :: fs.map fun f => ((f.eval orig).map Cell.num).getD .null] := by
  dsimp only
  by_cases hnn : Row.atCol a pk = .null
  · have hl : ∀ b : Row, test (.eq (.col pk) (.col w)) (a ++ b) = false := fun b => by
      have hcol : Row.atCol (a ++ b) pk = .null := by
        rw [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk)]; exact hnn
      simp [test, Pred.eval, Expr.eval, hcol, Cell.sqlEq, Truth.accept]
    have hr : ∀ b : Row, test (.eq (.col pk) (.col (w + fk'))) (a ++ b) = false := fun b => by
      have hcol : Row.atCol (a ++ b) pk = .null := by
        rw [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk)]; exact hnn
      simp [test, Pred.eval, Expr.eval, hcol, Cell.sqlEq, Truth.accept]
    simp [matchingChildren, hl, hr]
  · set key := Row.atCol a pk
    have hr_eq : matchingChildren (.eq (.col pk) (.col (w + fk'))) child a =
        child.filter fun b => Row.atCol b fk' == key := by
      simp only [matchingChildren]
      congr 1; funext b
      have hl : Row.atCol (a ++ b) pk = key := by
        simp [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk), key]
      have hr : Row.atCol (a ++ b) (w + fk') = Row.atCol b fk' := by
        rw [← ha]; simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right a.length fk')]
      simp only [test, Pred.eval, Expr.eval, hl, hr, Cell.sqlEq, Truth.accept]
      by_cases hb : Row.atCol b fk' = .null
      · simp [hb, Ne.symm hnn]
      · simp only [hnn, hb, or_self, ite_false, Option.getD_some]
        exact Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (of_decide_eq_true h).symm,
                                    fun h => decide_eq_true (beq_iff_eq.mp h).symm⟩
    have hm_eq : matchingChildren (.eq (.col pk) (.col w)) ((childGrouping fk' fs).run child) a =
        (((child.map fun r => Row.atCol r fk').eraseDups).filter (· == key)).map fun k =>
          k :: fs.map fun f =>
            ((f.eval (child.filter fun r => Row.atCol r fk' == k)).map Cell.num).getD .null := by
      rw [matchingChildren, childGrouping_run_eq, List.filter_map]
      apply congrArg (List.map fun k => k :: fs.map fun f =>
        ((f.eval (child.filter fun r => Row.atCol r fk' == k)).map Cell.num).getD .null)
      congr 1; funext k
      have hl : Row.atCol (a ++ (k :: fs.map fun f =>
          ((f.eval (child.filter fun r => Row.atCol r fk' == k)).map Cell.num).getD .null)) pk = key := by
        simp [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk), key]
      have hr : Row.atCol (a ++ (k :: fs.map fun f =>
          ((f.eval (child.filter fun r => Row.atCol r fk' == k)).map Cell.num).getD .null)) w = k := by
        rw [← ha]; simp [Row.atCol, List.getElem?_append_right (Nat.le_refl a.length)]
      simp only [Function.comp_def, test, Pred.eval, Expr.eval, hl, hr, Cell.sqlEq, Truth.accept]
      by_cases hk : k = .null
      · simp [hk, Ne.symm hnn]
      · simp only [hnn, hk, or_self, ite_false, Option.getD_some]
        exact Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (of_decide_eq_true h).symm,
                                    fun h => decide_eq_true (beq_iff_eq.mp h).symm⟩
    rw [hm_eq, hr_eq]
    by_cases hmem : key ∈ child.map (fun r => Row.atCol r fk')
    · have hfilt : ((child.map fun r => Row.atCol r fk').eraseDups).filter (· == key) = [key] :=
        filter_nodup_eq _ key (SetEq.nodup_eraseDups _) (SetEq.mem_eraseDups.mpr hmem)
      have hnonempty : (child.filter fun b => Row.atCol b fk' == key).isEmpty = false := by
        obtain ⟨r, hr, hrk⟩ := List.mem_map.mp hmem
        have hrin : r ∈ child.filter fun b => Row.atCol b fk' == key :=
          List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hrk⟩
        cases h : child.filter (fun b => Row.atCol b fk' == key) with
        | nil => simp [h] at hrin
        | cons _ _ => rfl
      rw [hfilt, hnonempty]
      rfl
    · have hfilt : ((child.map fun r => Row.atCol r fk').eraseDups).filter (· == key) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          simp only [beq_iff_eq]; intro heq
          exact hmem (heq ▸ SetEq.mem_eraseDups.mp hx)
      have hempty : (child.filter fun b => Row.atCol b fk' == key) = [] :=
        List.filter_eq_nil_iff.mpr fun r hr => by
          simp only [beq_iff_eq]; intro heq
          exact hmem (List.mem_map.mpr ⟨r, hr, heq⟩)
      simp [hfilt, hempty]

private theorem test_eq_atCol_eq {pk col : Nat} {r : Row}
    (h : test (.eq (.col pk) (.col col)) r = true) :
    Row.atCol r col = Row.atCol r pk := by
  simp only [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept] at h
  split at h
  · cases h
  · simp only [Option.getD_some, decide_eq_true_eq] at h
    exact h.symm

private theorem join_empty_iff_rolled_empty (pk fk' w : Nat) (fs : List Aggregate)
    (ps child : Table) (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w) :
    joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child) = [] ↔
      joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child = [] := by
  induction ps with
  | nil => simp [joinRows]
  | cons a as ih =>
    have ha : a.length = w := hw a (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    rw [inner_join_eq_flatMap, inner_join_eq_flatMap, List.flatMap_cons, List.flatMap_cons,
      ← inner_join_eq_flatMap, ← inner_join_eq_flatMap,
      matchingChildren_rolled_eq pk fk' w fs child hpk a ha]
    cases hm : matchingChildren (.eq (.col pk) (.col (w + fk'))) child a with
    | nil => simpa using hrest
    | cons _ _ => simp

private theorem atCol_rolled_slot (a : Row) (key : Cell) (fs : List Aggregate) (orig : Table)
    {w off : Nat} (ha : a.length = w) {f : Aggregate} (hf : fs[off]? = some f) :
    Row.atCol (a ++ (key :: fs.map fun g => ((g.eval orig).map Cell.num).getD .null)) (w + 1 + off) =
      ((f.eval orig).map Cell.num).getD .null := by
  rw [← ha, Row.atCol, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right a.length (1 + off)),
    Nat.add_sub_cancel_left]
  rw [show 1 + off = off + 1 from Nat.add_comm 1 off, List.getElem?_cons_succ, List.getElem?_map, hf]
  rfl

private theorem numbers_rolled_count (pk fk' w off : Nat) (fs : List Aggregate)
    (ps child : Table) (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w)
    (hf : fs[off]? = some .count) :
    let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
    let G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
    (numbers (.col (w + 1 + off)) G').length = G'.length ∧
      (numbers (.col (w + 1 + off)) G').sum = (G.length : ℚ) := by
  induction ps with
  | nil => simp [joinRows, numbers]
  | cons a as ih =>
    have ha : a.length = w := hw a (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    dsimp only at hrest ⊢
    rw [inner_join_eq_flatMap, inner_join_eq_flatMap, List.flatMap_cons, List.flatMap_cons,
      ← inner_join_eq_flatMap, ← inner_join_eq_flatMap,
      matchingChildren_rolled_eq pk fk' w fs child hpk a ha]
    cases hm : matchingChildren (.eq (.col pk) (.col (w + fk'))) child a with
    | nil => simpa using hrest
    | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.singleton_append]
      have hslot := atCol_rolled_slot a (Row.atCol a pk) fs (b :: bs) ha hf
      have hcons :
          numbers (.col (w + 1 + off))
            ((a ++ Row.atCol a pk :: fs.map fun f => ((f.eval (b :: bs)).map Cell.num).getD .null) ::
              joinRows .inner (.eq (.col pk) (.col w)) as ((childGrouping fk' fs).run child)) =
          (((b :: bs).length : ℚ)) ::
            numbers (.col (w + 1 + off))
              (joinRows .inner (.eq (.col pk) (.col w)) as ((childGrouping fk' fs).run child)) := by
        simp only [numbers, List.filterMap_cons, Expr.eval]
        rw [hslot]
        simp [Aggregate.eval, SummonDB.count, Cell.number?, Cell.num]
      rw [hcons]
      simp only [List.length_cons, List.length_append, List.length_map, List.sum_cons,
        Nat.cast_add, Nat.cast_succ]
      constructor
      · exact congrArg (· + 1) hrest.1
      · rw [hrest.2]

private theorem numbers_rolled_countExpr (pk fk' w off : Nat) (fs : List Aggregate) (e' : Expr)
    (ps child : Table) (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w)
    (hf : fs[off]? = some (.countExpr e')) :
    let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
    let G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
    (numbers (.col (w + 1 + off)) G').length = G'.length ∧
      (numbers (.col (w + 1 + off)) G').sum = ((present (shiftRight w e') G).length : ℚ) := by
  induction ps with
  | nil => simp [joinRows, numbers, present]
  | cons a as ih =>
    have ha : a.length = w := hw a (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    dsimp only at hrest ⊢
    rw [inner_join_eq_flatMap, inner_join_eq_flatMap, List.flatMap_cons, List.flatMap_cons,
      ← inner_join_eq_flatMap, ← inner_join_eq_flatMap,
      matchingChildren_rolled_eq pk fk' w fs child hpk a ha]
    cases hm : matchingChildren (.eq (.col pk) (.col (w + fk'))) child a with
    | nil => simpa using hrest
    | cons b bs =>
      have hpres_block :
          (present (shiftRight w e') ((b :: bs).map (a ++ ·))).length =
            (present e' (b :: bs)).length := by
        simp only [present, List.filter_map, List.length_map, Function.comp_def]
        rw [← ha]
        simp only [shiftRight_eval]
      have hpres_app :
          present (shiftRight w e') (((b :: bs).map (a ++ ·)) ++
            joinRows .inner (.eq (.col pk) (.col (w + fk'))) as child) =
          present (shiftRight w e') ((b :: bs).map (a ++ ·)) ++
            present (shiftRight w e') (joinRows .inner (.eq (.col pk) (.col (w + fk'))) as child) :=
        List.filter_append ..
      rw [hpres_app]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.singleton_append]
      have hslot := atCol_rolled_slot a (Row.atCol a pk) fs (b :: bs) ha hf
      have hcons :
          numbers (.col (w + 1 + off))
            ((a ++ Row.atCol a pk :: fs.map fun f => ((f.eval (b :: bs)).map Cell.num).getD .null) ::
              joinRows .inner (.eq (.col pk) (.col w)) as ((childGrouping fk' fs).run child)) =
          ((present e' (b :: bs)).length : ℚ) ::
            numbers (.col (w + 1 + off))
              (joinRows .inner (.eq (.col pk) (.col w)) as ((childGrouping fk' fs).run child)) := by
        simp only [numbers, List.filterMap_cons, Expr.eval]
        rw [hslot]
        simp [Aggregate.eval, SummonDB.count, Cell.number?, Cell.num]
      rw [hcons, List.length_cons, List.length_cons, List.sum_cons, List.length_append,
        show (present (shiftRight w e') ((a ++ b) :: bs.map (a ++ ·))).length =
          (present (shiftRight w e') ((b :: bs).map (a ++ ·))).length from rfl,
        hpres_block, Nat.cast_add]
      exact ⟨congrArg (· + 1) hrest.1, congrArg _ hrest.2⟩

private theorem numbers_rolled_sum (pk fk' w off : Nat) (fs : List Aggregate) (e' : Expr)
    (ps child : Table) (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w)
    (hf : fs[off]? = some (.sum e')) :
    let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
    let G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
    ((numbers (.col (w + 1 + off)) G').length = 0 ↔ (numbers (shiftRight w e') G).length = 0) ∧
      (numbers (.col (w + 1 + off)) G').sum = (numbers (shiftRight w e') G).sum := by
  induction ps with
  | nil => simp [joinRows, numbers]
  | cons a as ih =>
    have ha : a.length = w := hw a (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    dsimp only at hrest ⊢
    rw [inner_join_eq_flatMap, inner_join_eq_flatMap, List.flatMap_cons, List.flatMap_cons,
      ← inner_join_eq_flatMap, ← inner_join_eq_flatMap,
      matchingChildren_rolled_eq pk fk' w fs child hpk a ha]
    cases hm : matchingChildren (.eq (.col pk) (.col (w + fk'))) child a with
    | nil => simpa using hrest
    | cons b bs =>
      have hnum_block : numbers (shiftRight w e') ((b :: bs).map (a ++ ·)) = numbers e' (b :: bs) := by
        rw [← ha]; simp only [numbers, List.filterMap_map, Function.comp_def, shiftRight_eval]
      have hnum_app :
          numbers (shiftRight w e') (((b :: bs).map (a ++ ·)) ++
            joinRows .inner (.eq (.col pk) (.col (w + fk'))) as child) =
          numbers (shiftRight w e') ((b :: bs).map (a ++ ·)) ++
            numbers (shiftRight w e') (joinRows .inner (.eq (.col pk) (.col (w + fk'))) as child) :=
        List.filterMap_append ..
      rw [hnum_app, hnum_block]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.singleton_append]
      have hslot := atCol_rolled_slot a (Row.atCol a pk) fs (b :: bs) ha hf
      have hhead :
          numbers (.col (w + 1 + off))
            ((a ++ Row.atCol a pk :: fs.map fun f => ((f.eval (b :: bs)).map Cell.num).getD .null) ::
              joinRows .inner (.eq (.col pk) (.col w)) as ((childGrouping fk' fs).run child)) =
          match ((((Aggregate.sum e').eval (b :: bs)).map Cell.num).getD .null).number? with
          | none => numbers (.col (w + 1 + off))
              (joinRows .inner (.eq (.col pk) (.col w)) as ((childGrouping fk' fs).run child))
          | some q => q :: numbers (.col (w + 1 + off))
              (joinRows .inner (.eq (.col pk) (.col w)) as ((childGrouping fk' fs).run child)) := by
        conv => lhs; unfold numbers; rw [List.filterMap_cons, Expr.eval, hslot]
        cases ((((Aggregate.sum e').eval (b :: bs)).map Cell.num).getD .null).number? <;> rfl
      rw [hhead]
      simp only [Aggregate.eval, finishSum]
      cases hnb : (numbers e' (b :: bs)) with
      | nil =>
        simp only [List.length_nil, ↓reduceIte, Option.map_none, Option.getD_none,
          Cell.number?, Cell.null, List.nil_append]
        exact hrest
      | cons q qs =>
        simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.sum_cons,
          List.cons_append, List.length_append, List.sum_append]
        have hnum_some :
            ((Option.map Cell.num (some (q + qs.sum))).getD Cell.null).number? = some (q + qs.sum) := rfl
        rw [hnum_some]
        dsimp only
        simp only [List.length_cons, List.sum_cons]
        constructor
        · simp
        · rw [hrest.2, add_assoc]

private theorem present_add_zero_length (e : Expr) (t : Table) :
    (present (.add e (.lit (.num 0))) t).length = (numbers e t).length := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [present, numbers, List.filter_cons, List.filterMap_cons, Expr.eval, Cell.arith]
    cases (e.eval r).number? with
    | none => exact ih
    | some q =>
      simp only [Cell.num, Cell.number?, Cell.null, bne_iff_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, ↓reduceIte, List.length_cons]
      exact congrArg (· + 1) ih

private theorem eval_sum_col_eq (col : Nat) (G' : Table) :
    ({ fn := .sum (.col col) } : AggCall).run G' =
      ((finishSum (numbers (.col col) G').length (numbers (.col col) G').sum).map Cell.num).getD .null := by
  simp [AggCall.run, orderRows, FilterLaws.filter_const_true, Aggregate.eval]

private theorem rollup_call_eval_count (pk fk' w off : Nat) (fs : List Aggregate)
    (ps child : Table) (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w)
    (hf : fs[off]? = some .count) (isGlobal : Bool)
    (hne : isGlobal = false → joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child ≠ []) :
    let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
    let G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
    let raw := ({ fn := .sum (.col (w + 1 + off)) } : AggCall).run G'
    (if isGlobal then (Builtin.coalesce .number).eval raw (.num 0) else raw) =
      ({ fn := .count } : AggCall).run G := by
  dsimp only
  have hrc := numbers_rolled_count pk fk' w off fs ps child hw hpk hf
  have hemp := join_empty_iff_rolled_empty pk fk' w fs ps child hw hpk
  dsimp only at hrc
  rw [eval_sum_col_eq, hrc.1, hrc.2]
  simp only [AggCall.run, orderRows, List.isEmpty_nil, ↓reduceIte, FilterLaws.filter_const_true,
    Bool.false_eq_true, Aggregate.eval, SummonDB.count, Option.map_some, Option.getD_some, finishSum]
  set G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
  set G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
  cases isGlobal with
  | false =>
    have hGne : G ≠ [] := hne rfl
    have hG'ne : G' ≠ [] := fun h => hGne (hemp.mp h)
    have hlen : G'.length ≠ 0 := List.length_pos_of_ne_nil hG'ne |>.ne'
    simp [hlen]
  | true =>
    by_cases hlen : G'.length = 0
    · have hG'nil : G' = [] := List.eq_nil_of_length_eq_zero hlen
      have hGnil : G = [] := hemp.mp hG'nil
      simp [hlen, hGnil, Builtin.eval, Builtin.raw, Builtin.result, DataType.checked,
        DataType.number, DataType.accepts, ScalarType.accepts, Atom.kind, Cell.null, Cell.num]
    · simp [hlen, Builtin.eval, Builtin.raw, Builtin.result, DataType.checked,
        DataType.number, DataType.accepts, ScalarType.accepts, Atom.kind, Cell.null, Cell.num]

private theorem rollup_call_eval_countExpr (pk fk' w off : Nat) (fs : List Aggregate) (e' : Expr)
    (ps child : Table) (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w)
    (hf : fs[off]? = some (.countExpr e')) (isGlobal : Bool)
    (hne : isGlobal = false → joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child ≠ []) :
    let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
    let G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
    let raw := ({ fn := .sum (.col (w + 1 + off)) } : AggCall).run G'
    (if isGlobal then (Builtin.coalesce .number).eval raw (.num 0) else raw) =
      ({ fn := .countExpr (shiftRight w e') } : AggCall).run G := by
  dsimp only
  have hrc := numbers_rolled_countExpr pk fk' w off fs e' ps child hw hpk hf
  have hemp := join_empty_iff_rolled_empty pk fk' w fs ps child hw hpk
  dsimp only at hrc
  rw [eval_sum_col_eq, hrc.1, hrc.2]
  simp only [AggCall.run, orderRows, List.isEmpty_nil, ↓reduceIte, FilterLaws.filter_const_true,
    Bool.false_eq_true, Aggregate.eval, SummonDB.count, Option.map_some, Option.getD_some, finishSum]
  set G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
  set G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
  cases isGlobal with
  | false =>
    have hGne : G ≠ [] := hne rfl
    have hG'ne : G' ≠ [] := fun h => hGne (hemp.mp h)
    have hlen : G'.length ≠ 0 := List.length_pos_of_ne_nil hG'ne |>.ne'
    simp [hlen]
  | true =>
    by_cases hlen : G'.length = 0
    · have hG'nil : G' = [] := List.eq_nil_of_length_eq_zero hlen
      have hGnil : G = [] := hemp.mp hG'nil
      simp [hlen, hGnil, present, Builtin.eval, Builtin.raw, Builtin.result, DataType.checked,
        DataType.number, DataType.accepts, ScalarType.accepts, Atom.kind, Cell.null, Cell.num]
    · simp [hlen, Builtin.eval, Builtin.raw, Builtin.result, DataType.checked,
        DataType.number, DataType.accepts, ScalarType.accepts, Atom.kind, Cell.null, Cell.num]

private theorem rollup_call_eval_sum (pk fk' w off : Nat) (fs : List Aggregate) (e' : Expr)
    (ps child : Table) (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w)
    (hf : fs[off]? = some (.sum e')) :
    let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
    let G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
    ({ fn := .sum (.col (w + 1 + off)) } : AggCall).run G' =
      ({ fn := .sum (shiftRight w e') } : AggCall).run G := by
  dsimp only
  have hrs := numbers_rolled_sum pk fk' w off fs e' ps child hw hpk hf
  dsimp only at hrs
  rw [eval_sum_col_eq]
  simp only [AggCall.run, orderRows, List.isEmpty_nil, ↓reduceIte, FilterLaws.filter_const_true,
    Bool.false_eq_true, Aggregate.eval, finishSum, hrs.1, hrs.2]

private theorem rollup_call_eval_avg (pk fk' w off : Nat) (fs : List Aggregate) (e' : Expr)
    (ps child : Table) (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w)
    (hf1 : fs[off]? = some (.sum e'))
    (hf2 : fs[off + 1]? = some (.countExpr (.add e' (.lit (.num 0))))) :
    let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
    let G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
    let rawSum := ({ fn := .sum (.col (w + 1 + off)) } : AggCall).run G'
    let rawCnt := ({ fn := .sum (.col (w + 1 + (off + 1))) } : AggCall).run G'
    Builtin.divide.eval rawSum rawCnt =
      ({ fn := .avg (shiftRight w e') } : AggCall).run G := by
  dsimp only
  have hrs := numbers_rolled_sum pk fk' w off fs e' ps child hw hpk hf1
  have hrc := numbers_rolled_countExpr pk fk' w (off + 1) fs (.add e' (.lit (.num 0))) ps child hw hpk hf2
  have hemp := join_empty_iff_rolled_empty pk fk' w fs ps child hw hpk
  dsimp only at hrs hrc
  rw [eval_sum_col_eq, eval_sum_col_eq, hrs.2, hrc.1, hrc.2]
  have hpres : (present (shiftRight w (.add e' (.lit (.num 0))))
      (joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child)).length =
      (numbers (shiftRight w e') (joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child)).length := by
    simpa [shiftRight] using present_add_zero_length (shiftRight w e')
      (joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child)
  rw [hpres]
  simp only [AggCall.run, orderRows, List.isEmpty_nil, ↓reduceIte, FilterLaws.filter_const_true,
    Bool.false_eq_true, Aggregate.eval, SummonDB.avg, finishAvg, finishSum]
  set G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
  set G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
  by_cases h0 : (numbers (shiftRight w e') G).length = 0
  · have h0' : (numbers (.col (w + 1 + off)) G').length = 0 := hrs.1.mpr h0
    simp only [h0, h0', ↓reduceIte, Option.map_none, Option.getD_none, Nat.cast_zero]
    by_cases hG'0 : G'.length = 0 <;>
      simp [hG'0, Builtin.eval, Builtin.raw, Builtin.result, DataType.checked,
        DataType.number, DataType.accepts, Cell.number?, Cell.num, Cell.null, Cell.arith]
  · have h0' : (numbers (.col (w + 1 + off)) G').length ≠ 0 := fun h => h0 (hrs.1.mp h)
    have hGne : G ≠ [] := fun h => h0 (by simp [h, numbers])
    have hG'ne : G' ≠ [] := fun h => hGne (hemp.mp h)
    have hG'0 : G'.length ≠ 0 := List.length_pos_of_ne_nil hG'ne |>.ne'
    have hqne : ((numbers (shiftRight w e') G).length : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    simp [h0, h0', hG'0, hqne, Builtin.eval, Builtin.raw, Builtin.result, DataType.checked,
      DataType.number, DataType.accepts, ScalarType.accepts, Atom.kind, Cell.number?, Cell.num,
      Cell.null, Cell.arith]

private theorem getElem?_append_middle {α : Type} (xs ys zs : List α) (i : Nat) (hi : i < ys.length) :
    (xs ++ ys ++ zs)[xs.length + i]? = ys[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right xs.length i),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

private theorem eval_postCallExprs (pk fk' w : Nat) (isGlobal : Bool)
    (k : Row) (fs : List Aggregate) (ps child : Table)
    (hw : ∀ a ∈ ps, a.length = w) (hpk : pk < w)
    (hne : isGlobal = false → joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child ≠ [])
    (rcs : List RollupCall) (off : Nat) (pre suf : List Aggregate)
    (hfs : fs = pre ++ rcs.flatMap RollupCall.innerAggs ++ suf)
    (hoff : off = pre.length) :
    let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
    let G' := joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)
    let outRow := k ++ ((List.range fs.length).map fun i =>
      ({ fn := .sum (.col (w + 1 + i)) } : AggCall).run G')
    project (postCallExprs isGlobal k.length rcs off) outRow =
      rcs.map fun rc => ({ fn := rc.toOrig w } : AggCall).run G := by
  induction rcs generalizing off pre with
  | nil => rfl
  | cons rc rest ih =>
    dsimp only
    subst hoff
    have hflat : (rc :: rest).flatMap RollupCall.innerAggs =
        rc.innerAggs ++ rest.flatMap RollupCall.innerAggs := List.flatMap_cons ..
    rw [hflat] at hfs
    have hcol : ∀ idx, idx < fs.length →
        Row.atCol (k ++ ((List.range fs.length).map fun i =>
          ({ fn := .sum (.col (w + 1 + i)) } : AggCall).run
            (joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child))))
          (k.length + idx) =
        ({ fn := .sum (.col (w + 1 + idx)) } : AggCall).run
          (joinRows .inner (.eq (.col pk) (.col w)) ps ((childGrouping fk' fs).run child)) := by
      intro idx hidx
      simp only [Row.atCol, List.getElem?_append_right (Nat.le_add_right k.length idx),
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hidx]
      rfl
    cases rc with
    | sum e' =>
      have hfs' : fs = (pre ++ [.sum e']) ++ rest.flatMap RollupCall.innerAggs ++ suf := by
        simpa [RollupCall.innerAggs, List.append_assoc] using hfs
      have hidx : pre.length < fs.length := by rw [hfs]; simp [RollupCall.innerAggs]
      have hf : fs[pre.length]? = some (.sum e') := by
        rw [hfs]
        have := getElem?_append_middle pre [.sum e'] (rest.flatMap RollupCall.innerAggs ++ suf) 0 (by simp)
        simp [RollupCall.innerAggs, List.append_assoc] at this ⊢
      simp only [postCallExprs, project, List.map_cons, Expr.eval, hcol pre.length hidx]
      congr 1
      · exact rollup_call_eval_sum pk fk' w pre.length fs e' ps child hw hpk hf
      · exact ih (pre.length + 1) (pre ++ [.sum e']) hfs' (by simp)
    | count =>
      have hfs' : fs = (pre ++ [.count]) ++ rest.flatMap RollupCall.innerAggs ++ suf := by
        simpa [RollupCall.innerAggs, List.append_assoc] using hfs
      have hidx : pre.length < fs.length := by rw [hfs]; simp [RollupCall.innerAggs]
      have hf : fs[pre.length]? = some .count := by
        rw [hfs]
        have := getElem?_append_middle pre [.count] (rest.flatMap RollupCall.innerAggs ++ suf) 0 (by simp)
        simp [RollupCall.innerAggs, List.append_assoc] at this ⊢
      simp only [postCallExprs, project, List.map_cons]
      congr 1
      · have hcall := rollup_call_eval_count pk fk' w pre.length fs ps child hw hpk hf isGlobal hne
        cases isGlobal <;> simpa [Expr.eval, hcol pre.length hidx] using hcall
      · exact ih (pre.length + 1) (pre ++ [.count]) hfs' (by simp)
    | countExpr e' =>
      have hfs' : fs = (pre ++ [.countExpr e']) ++ rest.flatMap RollupCall.innerAggs ++ suf := by
        simpa [RollupCall.innerAggs, List.append_assoc] using hfs
      have hidx : pre.length < fs.length := by rw [hfs]; simp [RollupCall.innerAggs]
      have hf : fs[pre.length]? = some (.countExpr e') := by
        rw [hfs]
        have := getElem?_append_middle pre [.countExpr e'] (rest.flatMap RollupCall.innerAggs ++ suf) 0 (by simp)
        simp [RollupCall.innerAggs, List.append_assoc] at this ⊢
      simp only [postCallExprs, project, List.map_cons]
      congr 1
      · have hcall := rollup_call_eval_countExpr pk fk' w pre.length fs e' ps child hw hpk hf isGlobal hne
        cases isGlobal <;> simpa [Expr.eval, hcol pre.length hidx] using hcall
      · exact ih (pre.length + 1) (pre ++ [.countExpr e']) hfs' (by simp)
    | avg e' =>
      have hfs' : fs = (pre ++ [.sum e', .countExpr (.add e' (.lit (.num 0)))]) ++
          rest.flatMap RollupCall.innerAggs ++ suf := by
        simpa [RollupCall.innerAggs, List.append_assoc] using hfs
      have hidx1 : pre.length < fs.length := by rw [hfs]; simp [RollupCall.innerAggs]
      have hidx2 : pre.length + 1 < fs.length := by rw [hfs]; simp [RollupCall.innerAggs]
      have hf1 : fs[pre.length]? = some (.sum e') := by
        rw [hfs]
        have := getElem?_append_middle pre [.sum e', .countExpr (.add e' (.lit (.num 0)))]
          (rest.flatMap RollupCall.innerAggs ++ suf) 0 (by simp)
        simp [RollupCall.innerAggs, List.append_assoc] at this ⊢
      have hf2 : fs[pre.length + 1]? = some (.countExpr (.add e' (.lit (.num 0)))) := by
        rw [hfs]
        have := getElem?_append_middle pre [.sum e', .countExpr (.add e' (.lit (.num 0)))]
          (rest.flatMap RollupCall.innerAggs ++ suf) 1 (by simp)
        simp [RollupCall.innerAggs, List.append_assoc] at this ⊢
      have hcol2 := hcol (pre.length + 1) hidx2
      rw [← Nat.add_assoc] at hcol2
      simp only [postCallExprs, project, List.map_cons, Expr.eval, hcol pre.length hidx1, hcol2]
      congr 1
      · exact rollup_call_eval_avg pk fk' w pre.length fs e' ps child hw hpk hf1 hf2
      · exact ih (pre.length + 2) (pre ++ [.sum e', .countExpr (.add e' (.lit (.num 0)))]) hfs' (by simp)

private theorem no_postProject_postCallExprs (isGlobal : Bool) (base : Nat)
    (rcs : List RollupCall) (off : Nat) (hno : needsPostProject isGlobal rcs = false) :
    postCallExprs isGlobal base rcs off =
      (List.range rcs.length).map fun i => Expr.col (base + off + i) := by
  induction rcs generalizing off with
  | nil => rfl
  | cons rc rest ih =>
    simp only [needsPostProject, List.any_cons, Bool.or_eq_false_iff] at hno
    rcases hno with ⟨hrc, hrest⟩
    have hrest' : needsPostProject isGlobal rest = false := hrest
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    cases rc with
    | avg _ => simp at hrc
    | sum _ =>
      simp only [postCallExprs, Nat.add_zero]
      congr 1
      rw [ih (off + 1) hrest']
      apply List.map_congr_left
      intro i _; simp only [Function.comp_def]; congr 1; omega
    | count =>
      have hg : isGlobal = false := hrc
      subst hg
      simp only [postCallExprs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      congr 1
      rw [ih (off + 1) hrest']
      apply List.map_congr_left
      intro i _; simp only [Function.comp_def]; congr 1; omega
    | countExpr _ =>
      have hg : isGlobal = false := hrc
      subst hg
      simp only [postCallExprs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      congr 1
      rw [ih (off + 1) hrest']
      apply List.map_congr_left
      intro i _; simp only [Function.comp_def]; congr 1; omega

private theorem no_postProject_inner_len (isGlobal : Bool) (rcs : List RollupCall)
    (hno : needsPostProject isGlobal rcs = false) :
    (rcs.flatMap RollupCall.innerAggs).length = rcs.length := by
  induction rcs with
  | nil => rfl
  | cons rc rest ih =>
    simp only [needsPostProject, List.any_cons, Bool.or_eq_false_iff] at hno
    cases rc with
    | avg _ => simp at hno
    | sum _ | count | countExpr _ =>
      simp [List.flatMap_cons, RollupCall.innerAggs, ih hno.2]

private theorem project_cols_identity (k vals : Row) :
    project ((List.range vals.length).map fun i => Expr.col (k.length + 0 + i)) (k ++ vals) = vals := by
  apply List.ext_getElem
  · simp [project]
  · intro i hi _
    have hi' : i < vals.length := by simpa [project] using hi
    simp [project, Expr.eval, Row.atCol, List.getElem?_append_right (Nat.le_add_right k.length i),
      List.getElem?_eq_getElem hi']

private theorem project_range_prefix (k vals : Row) :
    project ((List.range k.length).map Expr.col) (k ++ vals) = k := by
  apply List.ext_getElem
  · simp [project]
  · intro i hi _
    have hi' : i < k.length := by simpa [project] using hi
    simp [project, Expr.eval, Row.atCol, List.getElem?_append_left hi',
      List.getElem?_eq_getElem hi']

private theorem project_orig_join_row {w fk pk : Nat} (hpk : pk < w) {keys : List Expr}
    (hkeys : ∀ e ∈ keys, parentOrFkExpr w fk e = true)
    {a b : Row} (ha : a.length = w) (hmatch : test (.eq (.col pk) (.col fk)) (a ++ b) = true) :
    project keys (a ++ b) = project (keys.map (replaceCol fk pk)) a := by
  have hfk : Row.atCol (a ++ b) fk = Row.atCol a pk := by
    have heq := test_eq_atCol_eq hmatch
    have hpk_lt : Row.atCol (a ++ b) pk = Row.atCol a pk := by
      simp [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk)]
    rw [heq, hpk_lt]
  simp only [project, List.map_map]
  apply List.map_congr_left
  intro e he
  exact parentOrFk_eval_orig ha hfk (hkeys e he)

private theorem project_rolled_join_row {w fk pk : Nat} (hpk : pk < w) {keys : List Expr}
    (hkeys : ∀ e ∈ keys, parentOrFkExpr w fk e = true)
    {a r : Row} (ha : a.length = w) (hmatch : test (.eq (.col pk) (.col w)) (a ++ r) = true) :
    project (keys.map (replaceCol fk w)) (a ++ r) = project (keys.map (replaceCol fk pk)) a := by
  have hw_eq : Row.atCol (a ++ r) w = Row.atCol a pk := by
    have heq := test_eq_atCol_eq hmatch
    have hpk_lt : Row.atCol (a ++ r) pk = Row.atCol a pk := by
      simp [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk)]
    rw [heq, hpk_lt]
  simp only [project, List.map_map]
  apply List.map_congr_left
  intro e he
  exact parentOrFk_eval_rolled ha hw_eq (hkeys e he)

private theorem filter_orig_join_by_key {w fk' pk : Nat} (hpk : pk < w) {keys : List Expr}
    (hkeys : ∀ e ∈ keys, parentOrFkExpr w (w + fk') e = true)
    (parent child : Table) (hw : ∀ a ∈ parent, a.length = w) (k : Row) :
    (joinRows .inner (.eq (.col pk) (.col (w + fk'))) parent child).filter
        (fun r => project keys r == k) =
      joinRows .inner (.eq (.col pk) (.col (w + fk')))
        (parent.filter fun a => project (keys.map (replaceCol (w + fk') pk)) a == k) child := by
  rw [inner_join_eq_flatMap, inner_join_eq_flatMap, List.filter_flatMap]
  induction parent with
  | nil => rfl
  | cons a as ih =>
    have ha : a.length = w := hw a (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    simp only [List.flatMap_cons, List.filter_cons]
    have hblock : ((matchingChildren (.eq (.col pk) (.col (w + fk'))) child a).map (a ++ ·)).filter
        (fun r => project keys r == k) =
        if project (keys.map (replaceCol (w + fk') pk)) a == k then
          (matchingChildren (.eq (.col pk) (.col (w + fk'))) child a).map (a ++ ·)
        else [] := by
      rw [List.filter_map]
      have hcongr : (matchingChildren (.eq (.col pk) (.col (w + fk'))) child a).filter
          ((fun r => project keys r == k) ∘ (a ++ ·)) =
          (matchingChildren (.eq (.col pk) (.col (w + fk'))) child a).filter
          (fun _ => project (keys.map (replaceCol (w + fk') pk)) a == k) := by
        apply List.filter_congr
        intro b hb
        have hmatch : test (.eq (.col pk) (.col (w + fk'))) (a ++ b) = true :=
          (List.mem_filter.mp hb).2
        simp only [Function.comp_def, project_orig_join_row hpk hkeys ha hmatch]
      rw [hcongr]
      cases hc : (project (keys.map (replaceCol (w + fk') pk)) a == k) <;> simp
    rw [hblock]
    cases hc : (project (keys.map (replaceCol (w + fk') pk)) a == k) <;>
      simp [hc, List.flatMap_cons, hrest]

private theorem filter_rolled_join_by_key {w fk' pk : Nat} (hpk : pk < w) {keys : List Expr}
    (hkeys : ∀ e ∈ keys, parentOrFkExpr w (w + fk') e = true)
    (parent rolled : Table) (hw : ∀ a ∈ parent, a.length = w) (k : Row) :
    (joinRows .inner (.eq (.col pk) (.col w)) parent rolled).filter
        (fun r => project (keys.map (replaceCol (w + fk') w)) r == k) =
      joinRows .inner (.eq (.col pk) (.col w))
        (parent.filter fun a => project (keys.map (replaceCol (w + fk') pk)) a == k) rolled := by
  rw [inner_join_eq_flatMap, inner_join_eq_flatMap, List.filter_flatMap]
  induction parent with
  | nil => rfl
  | cons a as ih =>
    have ha : a.length = w := hw a (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    simp only [List.flatMap_cons, List.filter_cons]
    have hblock : ((matchingChildren (.eq (.col pk) (.col w)) rolled a).map (a ++ ·)).filter
        (fun r => project (keys.map (replaceCol (w + fk') w)) r == k) =
        if project (keys.map (replaceCol (w + fk') pk)) a == k then
          (matchingChildren (.eq (.col pk) (.col w)) rolled a).map (a ++ ·)
        else [] := by
      rw [List.filter_map]
      have hcongr : (matchingChildren (.eq (.col pk) (.col w)) rolled a).filter
          ((fun r => project (keys.map (replaceCol (w + fk') w)) r == k) ∘ (a ++ ·)) =
          (matchingChildren (.eq (.col pk) (.col w)) rolled a).filter
          (fun _ => project (keys.map (replaceCol (w + fk') pk)) a == k) := by
        apply List.filter_congr
        intro r hr
        have hmatch : test (.eq (.col pk) (.col w)) (a ++ r) = true :=
          (List.mem_filter.mp hr).2
        simp only [Function.comp_def, project_rolled_join_row hpk hkeys ha hmatch]
      rw [hcongr]
      cases hc : (project (keys.map (replaceCol (w + fk') pk)) a == k) <;> simp
    rw [hblock]
    cases hc : (project (keys.map (replaceCol (w + fk') pk)) a == k) <;>
      simp [hc, List.flatMap_cons, hrest]

private theorem map_const_eq_replicate {α β : Type} (xs : List α) (y : β) :
    xs.map (fun _ => y) = List.replicate xs.length y := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [List.replicate_succ, ih]

private theorem eraseDups_keys_eq (pk fk' w : Nat) (hpk : pk < w) (fs : List Aggregate)
    (keys : List Expr) (hkeys : ∀ e ∈ keys, parentOrFkExpr w (w + fk') e = true)
    (parent child : Table) (hw : ∀ a ∈ parent, a.length = w) :
    let origJoin := joinRows .inner (.eq (.col pk) (.col (w + fk'))) parent child
    let rolled := (childGrouping fk' fs).run child
    let rolledJoin := joinRows .inner (.eq (.col pk) (.col w)) parent rolled
    (rolledJoin.map (project (keys.map (replaceCol (w + fk') w)))).eraseDups =
      (origJoin.map (project keys)).eraseDups := by
  dsimp only
  have h1 : (joinRows .inner (.eq (.col pk) (.col (w + fk'))) parent child).map (project keys) =
      parent.flatMap fun a =>
        List.replicate (matchingChildren (.eq (.col pk) (.col (w + fk'))) child a).length
          (project (keys.map (replaceCol (w + fk') pk)) a) := by
    rw [inner_join_eq_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro a ha
    rw [List.map_map]
    have hmap : (matchingChildren (.eq (.col pk) (.col (w + fk'))) child a).map
        (project keys ∘ (a ++ ·)) =
        (matchingChildren (.eq (.col pk) (.col (w + fk'))) child a).map
        (fun _ => project (keys.map (replaceCol (w + fk') pk)) a) := by
      apply List.map_congr_left
      intro b hb
      exact project_orig_join_row hpk hkeys (hw a ha) (List.mem_filter.mp hb).2
    rw [hmap, map_const_eq_replicate]
  have h2 : (joinRows .inner (.eq (.col pk) (.col w)) parent ((childGrouping fk' fs).run child)).map
        (project (keys.map (replaceCol (w + fk') w))) =
      parent.flatMap fun a =>
        if (matchingChildren (.eq (.col pk) (.col (w + fk'))) child a).length = 0 then []
        else [project (keys.map (replaceCol (w + fk') pk)) a] := by
    rw [inner_join_eq_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro a ha
    rw [List.map_map]
    have hmap : (matchingChildren (.eq (.col pk) (.col w)) ((childGrouping fk' fs).run child) a).map
        (project (keys.map (replaceCol (w + fk') w)) ∘ (a ++ ·)) =
        (matchingChildren (.eq (.col pk) (.col w)) ((childGrouping fk' fs).run child) a).map
        (fun _ => project (keys.map (replaceCol (w + fk') pk)) a) := by
      apply List.map_congr_left
      intro r hr
      exact project_rolled_join_row hpk hkeys (hw a ha) (List.mem_filter.mp hr).2
    rw [hmap, matchingChildren_rolled_eq pk fk' w fs child hpk a (hw a ha)]
    cases matchingChildren (.eq (.col pk) (.col (w + fk'))) child a with
    | nil => simp
    | cons _ _ => simp
  rw [h1, h2, eraseDups_flatMap_replicate]

private theorem mapM_decodeCall_sound {w : Nat} {cs : List AggCall} {rcs : List RollupCall}
    (h : cs.mapM (decodeCall w) = some rcs) :
    List.Forall₂ (fun c rc => c.distinct = false ∧ c.filter = .const true ∧ c.fn = rc.toOrig w)
      cs rcs := by
  induction cs generalizing rcs with
  | nil =>
    simp only [List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | cons c cs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨rc, hrc, rest, hrest, rfl⟩
    exact List.Forall₂.cons (decodeCall_sound hrc) (ih hrest)

private theorem calls_map_eq_of_decode {w : Nat} {cs : List AggCall} {rcs : List RollupCall}
    (h : cs.mapM (decodeCall w) = some rcs) (G : Table) :
    cs.map (·.run G) = rcs.map (fun rc => ({ fn := rc.toOrig w } : AggCall).run G) := by
  have hfa := mapM_decodeCall_sound h
  clear h
  induction hfa with
  | nil => rfl
  | cons hhead _ ih =>
    rcases hhead with ⟨hd, hf, hfn⟩
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    rw [← AggCall.run_strip_order]
    cases ‹AggCall›
    simp_all

/-- Core exactness theorem for `factor.equijoin-sum-rollup`:
Pre-aggregating `child` by `fk'` and joining with `parent` before outer grouping produces
the **exact same output table (`=`)** as aggregating over the inner equijoin directly,
for both grouped (`spec.keys ≠ []`) and global (`spec.keys = []`) queries, preserving NULLs,
empty groups, duplicate parent keys, and exact row ordering. -/
theorem equijoin_rollup_exact (pk fk' w : Nat) (hpk : pk < w)
    (spec : Grouping) (rcs : List RollupCall)
    (hsets : spec.sets = none)
    (hkeys : ∀ e ∈ spec.keys, parentOrFkExpr w (w + fk') e = true)
    (hcalls : spec.calls.mapM (decodeCall w) = some rcs)
    (parent child : Table) (hw : ∀ a ∈ parent, a.length = w) :
    let fs := rcs.flatMap RollupCall.innerAggs
    let rolled := (childGrouping fk' fs).run child
    let outerKeys := spec.keys.map (replaceCol (w + fk') w)
    let rolledJoin := joinRows .inner (.eq (.col pk) (.col w)) parent rolled
    let origJoin := joinRows .inner (.eq (.col pk) (.col (w + fk'))) parent child
    let outerRes := (outerGrouping outerKeys w fs.length).run rolledJoin
    (match postProjectExprs spec.keys.length rcs with
     | none => outerRes
     | some pe => outerRes.map (project pe)) =
      spec.run origJoin := by
  dsimp only
  set fs := rcs.flatMap RollupCall.innerAggs
  set rolled := (childGrouping fk' fs).run child
  set outerKeys := spec.keys.map (replaceCol (w + fk') w)
  set rolledJoin := joinRows .inner (.eq (.col pk) (.col w)) parent rolled
  set origJoin := joinRows .inner (.eq (.col pk) (.col (w + fk'))) parent child
  have hrow : ∀ (isGlobal : Bool) (k : Row) (ps : Table),
      (k.length == 0) = isGlobal →
      (∀ a ∈ ps, a.length = w) →
      (isGlobal = false → joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child ≠ []) →
      let G := joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child
      let G' := joinRows .inner (.eq (.col pk) (.col w)) ps rolled
      let outRow := k ++ (outerGrouping outerKeys w fs.length).calls.map (·.run G')
      (match postProjectExprs k.length rcs with
       | none => outRow
       | some pe => project pe outRow) =
        k ++ spec.calls.map (·.run G) := by
    intro isGlobal k ps hkg hps hne
    dsimp only
    have hcalls_eq := calls_map_eq_of_decode hcalls
      (joinRows .inner (.eq (.col pk) (.col (w + fk'))) ps child)
    rw [hcalls_eq]
    have hout_calls : (outerGrouping outerKeys w fs.length).calls.map
          (·.run (joinRows .inner (.eq (.col pk) (.col w)) ps rolled)) =
        (List.range fs.length).map fun i =>
          ({ fn := .sum (.col (w + 1 + i)) } : AggCall).run
            (joinRows .inner (.eq (.col pk) (.col w)) ps rolled) := by
      simp [outerGrouping, List.map_map, Function.comp_def]
    rw [hout_calls]
    have hpost := eval_postCallExprs pk fk' w isGlobal k fs ps child hps hpk hne
      rcs 0 [] [] (by simp [fs]) rfl
    dsimp only at hpost
    unfold postProjectExprs
    dsimp only
    rw [hkg]
    cases hneed : needsPostProject isGlobal rcs with
    | true =>
      simp only [↓reduceIte]
      rw [show project ((List.range k.length).map Expr.col ++ postCallExprs isGlobal k.length rcs 0)
            (k ++ (List.range fs.length).map fun i =>
              ({ fn := .sum (.col (w + 1 + i)) } : AggCall).run
                (joinRows .inner (.eq (.col pk) (.col w)) ps rolled)) =
          project ((List.range k.length).map Expr.col) _ ++
            project (postCallExprs isGlobal k.length rcs 0) _ from List.map_append ..]
      rw [project_range_prefix, hpost]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      rw [← hpost, no_postProject_postCallExprs isGlobal k.length rcs 0 hneed]
      have hlen : fs.length = rcs.length := no_postProject_inner_len isGlobal rcs hneed
      have hvlen : ((List.range fs.length).map fun i =>
          ({ fn := .sum (.col (w + 1 + i)) } : AggCall).run
            (joinRows .inner (.eq (.col pk) (.col w)) ps rolled)).length = rcs.length := by
        simp [hlen]
      rw [← hvlen]
      exact (project_cols_identity k _).symm
  unfold Grouping.run
  simp only [hsets, outerGrouping, Option.getD_none, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  simp only [zipIdx_proj_range]
  have houterLen : outerKeys.length = spec.keys.length := List.length_map ..
  rw [houterLen]
  cases hlen : spec.keys.length with
  | zero =>
    have hknil : spec.keys = [] := List.eq_nil_of_length_eq_zero hlen
    simp only [List.range_zero, List.isEmpty_nil, ↓reduceIte, List.replicate_zero,
      List.map_cons, List.map_nil]
    have hf1 : rolledJoin.filter (fun r => project outerKeys r == []) = rolledJoin :=
      List.filter_eq_self.mpr fun r _ => by simp [outerKeys, hknil, project]
    have hf2 : origJoin.filter (fun r => project spec.keys r == []) = origJoin :=
      List.filter_eq_self.mpr fun r _ => by simp [hknil, project]
    rw [hf1, hf2]
    have h1 := hrow true [] parent rfl hw (by intro h; cases h)
    dsimp only [outerGrouping] at h1
    simp only [List.length_nil] at h1
    cases hp : postProjectExprs 0 rcs with
    | none =>
      rw [hp] at h1
      dsimp only at h1 ⊢
      exact congrArg (fun r => [r]) h1
    | some pe =>
      rw [hp] at h1
      dsimp only at h1 ⊢
      exact congrArg (fun r => [r]) h1
  | succ m =>
    have hne : (List.range (m + 1)).isEmpty = false := by simp [List.isEmpty_iff]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hgrps := eraseDups_keys_eq pk fk' w hpk fs spec.keys hkeys parent child hw
    dsimp only at hgrps
    change (match postProjectExprs (m + 1) rcs with
      | none =>
        ((rolledJoin.map (project outerKeys)).eraseDups).map fun k =>
          k ++ ((List.range fs.length).map fun off =>
            ({ fn := .sum (.col (w + 1 + off)) } : AggCall)).map
            fun a => a.run (rolledJoin.filter fun r => project outerKeys r == k)
      | some pe =>
        (((rolledJoin.map (project outerKeys)).eraseDups).map fun k =>
          k ++ ((List.range fs.length).map fun off =>
            ({ fn := .sum (.col (w + 1 + off)) } : AggCall)).map
            fun a => a.run (rolledJoin.filter fun r => project outerKeys r == k)).map (project pe)) =
      ((origJoin.map (project spec.keys)).eraseDups).map fun k =>
        k ++ spec.calls.map fun a => a.run (origJoin.filter fun r => project spec.keys r == k)
    rw [hgrps]
    cases hp : postProjectExprs (m + 1) rcs with
    | none =>
      apply List.map_congr_left
      intro k hk
      have hklen : k.length = m + 1 := by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp (SetEq.mem_eraseDups.mp hk)
        simp [project, hlen]
      have hGne : origJoin.filter (fun r => project spec.keys r == k) ≠ [] := by
        obtain ⟨r, hr, hrk⟩ := List.mem_map.mp (SetEq.mem_eraseDups.mp hk)
        have hrin : r ∈ origJoin.filter (fun r => project spec.keys r == k) :=
          List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hrk⟩
        intro hnil; simp [hnil] at hrin
      rw [filter_orig_join_by_key hpk hkeys parent child hw k] at hGne ⊢
      rw [filter_rolled_join_by_key hpk hkeys parent rolled hw k]
      have h1 := hrow false k
        (parent.filter fun a => project (spec.keys.map (replaceCol (w + fk') pk)) a == k)
        (by simp [hklen])
        (fun a ha => hw a (List.mem_filter.mp ha).1) (fun _ => hGne)
      dsimp only [outerGrouping] at h1
      rw [hklen, hp] at h1
      exact h1
    | some pe =>
      dsimp only
      rw [List.map_map]
      apply List.map_congr_left
      intro k hk
      have hklen : k.length = m + 1 := by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp (SetEq.mem_eraseDups.mp hk)
        simp [project, hlen]
      have hGne : origJoin.filter (fun r => project spec.keys r == k) ≠ [] := by
        obtain ⟨r, hr, hrk⟩ := List.mem_map.mp (SetEq.mem_eraseDups.mp hk)
        have hrin : r ∈ origJoin.filter (fun r => project spec.keys r == k) :=
          List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hrk⟩
        intro hnil; simp [hnil] at hrin
      simp only [Function.comp_def]
      rw [filter_orig_join_by_key hpk hkeys parent child hw k] at hGne ⊢
      rw [filter_rolled_join_by_key hpk hkeys parent rolled hw k]
      have h1 := hrow false k
        (parent.filter fun a => project (spec.keys.map (replaceCol (w + fk') pk)) a == k)
        (by simp [hklen])
        (fun a ha => hw a (List.mem_filter.mp ha).1) (fun _ => hGne)
      dsimp only [outerGrouping] at h1
      rw [hklen, hp] at h1
      exact h1

/-! ## 5. DAG pattern matching, builders, `DAG.Expansion`, and `DAG.Rule` -/

/-- Peel optional intervening `.project`, `.filter`, or `.calc` nodes above an inner join. -/
def unwrapJoinInput (g : DAG.Graph) (i : Nat) :
    Option (Option (List Expr) × Pred × Pred × Nat × Nat) :=
  match DAG.prior g i with
  | .join .inner jp a b => some (none, .const true, jp, a, b)
  | .project es j =>
    match DAG.prior g j with
    | .join .inner jp a b => some (some es, .const true, jp, a, b)
    | .filter p k =>
      match DAG.prior g k with
      | .join .inner jp a b => some (some es, p, jp, a, b)
      | _ => none
    | _ => none
  | .filter p j =>
    match DAG.prior g j with
    | .join .inner jp a b => some (none, p, jp, a, b)
    | .project es k =>
      match DAG.prior g k with
      | .join .inner jp a b => some (some es, substPred es p, jp, a, b)
      | _ => none
    | _ => none
  | .calc p es j =>
    match DAG.prior g j with
    | .join .inner jp a b => some (some es, p, jp, a, b)
    | _ => none
  | _ => none

theorem unwrapJoinInput_sound (db : DB) (g : DAG.Graph) (i : Nat)
    {proj? : Option (List Expr)} {p jp : Pred} {a b : Nat}
    (h : unwrapJoinInput g i = some (proj?, p, jp, a, b)) :
    DAG.read (DAG.tables db g) i =
      let base := (joinRows .inner jp (DAG.read (DAG.tables db g) a)
        (DAG.read (DAG.tables db g) b)).filter (test p)
      match proj? with
      | none => base
      | some es => base.map (project es) := by
  unfold unwrapJoinInput at h
  cases hi : DAG.prior g i with
  | join kind jp' a' b' =>
    cases kind with
    | inner =>
      simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [← DAG.prior_exec db g i, hi]
      simp [DAG.Node.exec, FilterLaws.filter_const_true]
    | _ => simp [hi] at h
  | project es j =>
    simp only [hi] at h
    cases hj : DAG.prior g j with
    | join kind jp' a' b' =>
      cases kind with
      | inner =>
        simp only [hj, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [← DAG.prior_exec db g i, hi]
        simp only [DAG.Node.exec]
        rw [← DAG.prior_exec db g j, hj]
        simp [DAG.Node.exec, FilterLaws.filter_const_true]
      | _ => simp [hj] at h
    | filter p' k =>
      simp only [hj] at h
      cases hk : DAG.prior g k with
      | join kind jp' a' b' =>
        cases kind with
        | inner =>
          simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          rw [← DAG.prior_exec db g i, hi]
          simp only [DAG.Node.exec]
          rw [← DAG.prior_exec db g j, hj]
          simp only [DAG.Node.exec]
          rw [← DAG.prior_exec db g k, hk]
          rfl
        | _ => simp [hk] at h
      | _ => simp [hk] at h
    | _ => simp [hj] at h
  | filter p' j =>
    simp only [hi] at h
    cases hj : DAG.prior g j with
    | join kind jp' a' b' =>
      cases kind with
      | inner =>
        simp only [hj, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [← DAG.prior_exec db g i, hi]
        simp only [DAG.Node.exec]
        rw [← DAG.prior_exec db g j, hj]
        rfl
      | _ => simp [hj] at h
    | project es k =>
      simp only [hj] at h
      cases hk : DAG.prior g k with
      | join kind jp' a' b' =>
        cases kind with
        | inner =>
          simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          rw [← DAG.prior_exec db g i, hi]
          simp only [DAG.Node.exec]
          rw [← DAG.prior_exec db g j, hj]
          simp only [DAG.Node.exec]
          rw [← DAG.prior_exec db g k, hk]
          simp only [DAG.Node.exec, List.filter_map]
          congr 1; congr 1; funext r
          exact (substPred_test es p' r).symm
        | _ => simp [hk] at h
      | _ => simp [hk] at h
    | _ => simp [hj] at h
  | «calc» p' es j =>
    simp only [hi] at h
    cases hj : DAG.prior g j with
    | join kind jp' a' b' =>
      cases kind with
      | inner =>
        simp only [hj, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [← DAG.prior_exec db g i, hi]
        simp only [DAG.Node.exec]
        rw [← DAG.prior_exec db g j, hj]
        rfl
      | _ => simp [hj] at h
    | _ => simp [hj] at h
  | _ => simp [hi] at h

/-- Build the child pre-aggregation subgraph (with optional child filter pushed below it). -/
def buildChildNodes (b : Nat) (pR : Pred) (childSpec : Grouping) : DAG.Graph :=
  if pR == .const true then
    [.aggregate childSpec b]
  else
    [.aggregate childSpec 0, .filter pR b]

private theorem buildChildNodes_eval (db : DB) (g : DAG.Graph) (b : Nat) (pR : Pred)
    (childSpec : Grouping) :
    DAG.read (DAG.tables db (buildChildNodes b pR childSpec ++ g)) 0 =
      childSpec.run ((DAG.read (DAG.tables db g) b).filter (test pR)) := by
  unfold buildChildNodes
  split
  · next h =>
    have hp : pR = .const true := beq_iff_eq.mp h
    subst hp
    simp [DAG.tables_cons, DAG.read, DAG.Node.exec, FilterLaws.filter_const_true]
  · simp [DAG.tables_cons, DAG.read, DAG.Node.exec]

/-- Build the inner join subgraph on top of `childNodes` (with optional parent filter). -/
def buildJoinNodes (a : Nat) (pL : Pred) (pk w : Nat) (childNodes : DAG.Graph) : DAG.Graph :=
  if pL == .const true then
    .join .inner (.eq (.col pk) (.col w)) (a + childNodes.length) 0 :: childNodes
  else
    .join .inner (.eq (.col pk) (.col w)) 0 1 ::
      .filter pL (a + childNodes.length) :: childNodes

private theorem buildJoinNodes_eval (db : DB) (g : DAG.Graph) (a : Nat) (pL : Pred)
    (pk w : Nat) (childNodes : DAG.Graph) :
    DAG.read (DAG.tables db (buildJoinNodes a pL pk w childNodes ++ g)) 0 =
      joinRows .inner (.eq (.col pk) (.col w))
        ((DAG.read (DAG.tables db g) a).filter (test pL))
        (DAG.read (DAG.tables db (childNodes ++ g)) 0) := by
  unfold buildJoinNodes
  split
  · next h =>
    have hp : pL = .const true := beq_iff_eq.mp h
    subst hp
    simp only [List.cons_append, DAG.tables_cons, DAG.Node.exec, FilterLaws.filter_const_true]
    change joinRows .inner (.eq (.col pk) (.col w))
        (DAG.read (DAG.tables db (childNodes ++ g)) (a + childNodes.length))
        (DAG.read (DAG.tables db (childNodes ++ g)) 0) = _
    rw [DAG.read_append db childNodes g a]
  · simp only [List.cons_append, DAG.tables_cons, DAG.Node.exec]
    change joinRows .inner (.eq (.col pk) (.col w))
        ((DAG.read (DAG.tables db (childNodes ++ g)) (a + childNodes.length)).filter (test pL))
        (DAG.read (DAG.tables db (childNodes ++ g)) 0) = _
    rw [DAG.read_append db childNodes g a]

/-- Build the outer aggregate + optional post-projection on top of `joinNodes`. -/
def buildOuterNodes (outerSpec : Grouping) (postProj? : Option (List Expr))
    (joinNodes : DAG.Graph) : DAG.Graph :=
  match postProj? with
  | none => .aggregate outerSpec 0 :: joinNodes
  | some pe => .project pe 0 :: .aggregate outerSpec 0 :: joinNodes

private theorem buildOuterNodes_eval (db : DB) (g : DAG.Graph) (outerSpec : Grouping)
    (postProj? : Option (List Expr)) (joinNodes : DAG.Graph) :
    DAG.read (DAG.tables db (buildOuterNodes outerSpec postProj? joinNodes ++ g)) 0 =
      let outerRes := outerSpec.run (DAG.read (DAG.tables db (joinNodes ++ g)) 0)
      match postProj? with
      | none => outerRes
      | some pe => outerRes.map (project pe) := by
  cases postProj? with
  | none => simp [buildOuterNodes, DAG.tables_cons, DAG.read, DAG.Node.exec]
  | some pe => simp [buildOuterNodes, DAG.tables_cons, DAG.read, DAG.Node.exec]

/-- Check whether `child` is already pre-aggregated on column 0 with no child filter to push. -/
private def alreadyPreAggregated (g : DAG.Graph) (b fk' : Nat) (pR : Pred) : Bool :=
  match DAG.prior g b with
  | .aggregate cspec _ =>
    fk' == 0 && cspec.keys.length == 1 && cspec.sets.isNone && pR == .const true
  | _ => false

/-- Core `DAG.Expansion` logic for `factor.equijoin-sum-rollup`. -/
def equijoinSumRollup (g : DAG.Graph) (spec : Grouping) (i : Nat) : DAG.Replacement :=
  let keep := DAG.Replacement.keep (.aggregate spec i)
  if spec.sets.isNone && !spec.calls.isEmpty &&
      spec.calls.all (fun c => !c.distinct && c.filter == .const true) &&
      spec.calls.all (fun c => match c.fn with | .sum _ | .avg _ => true | _ => false) then
    match unwrapJoinInput g i with
    | some (proj?, filtPred, jp, a, b) =>
      match DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) a with
      | some w =>
        match extractEquiKeys w jp, splitPred w filtPred with
        | some (pk, fk'), some (pL, pR) =>
          if alreadyPreAggregated g b fk' pR then keep
          else
            let spec' := match proj? with
              | none => spec
              | some es => substGrouping es spec
            if spec'.keys.all (parentOrFkExpr w (w + fk')) then
              match spec'.calls.mapM (decodeCall w) with
              | some rcs =>
                let fs := rcs.flatMap RollupCall.innerAggs
                let childSpec := childGrouping fk' fs
                let outerKeys := spec'.keys.map (replaceCol (w + fk') w)
                let outerSpec := outerGrouping outerKeys w fs.length
                let postProj? := postProjectExprs spec'.keys.length rcs
                let childNodes := buildChildNodes b pR childSpec
                let joinNodes := buildJoinNodes a pL pk w childNodes
                let allNodes := buildOuterNodes outerSpec postProj? joinNodes
                ⟨allNodes, 0⟩
              | none => keep
            else keep
        | _, _ => keep
      | none => keep
    | none => keep
  else keep

/-- Verified `DAG.Expansion` for `factor.equijoin-sum-rollup` with exact table equality (`=`). -/
def equijoinSumRollupExpansion : DAG.Expansion where
  apply g n := match n with
    | .aggregate spec i => equijoinSumRollup g spec i
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      change (equijoinSumRollup g spec i).result db g = spec.run (DAG.read (DAG.tables db g) i)
      unfold equijoinSumRollup
      dsimp only
      split
      · next hguard =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
          List.all_eq_true, beq_iff_eq] at hguard
        rcases hguard with ⟨⟨⟨hsets, _⟩, hcallsBasic⟩, _⟩
        cases hu : unwrapJoinInput g i with
        | none => rfl
        | some uw =>
          rcases uw with ⟨proj?, filtPred, jp, a, b⟩
          dsimp only
          cases hw_opt : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) a with
          | none => rfl
          | some w =>
            dsimp only
            cases heq : extractEquiKeys w jp with
            | none => rfl
            | some keysPair =>
              rcases keysPair with ⟨pk, fk'⟩
              cases hsp : splitPred w filtPred with
              | none => rfl
              | some predPair =>
                rcases predPair with ⟨pL, pR⟩
                dsimp only
                split
                · rfl
                · set spec' := match proj? with | none => spec | some es => substGrouping es spec
                  split_ifs with hkeysBool
                  · cases hdec : spec'.calls.mapM (decodeCall w) with
                    | none => rfl
                    | some rcs =>
                      have hw : ∀ r ∈ DAG.read (DAG.tables db g) a, r.length = w :=
                        DAG.rowWidthProperty.correct db trivial g a w hw_opt
                      have hpk_pred := extractEquiKeys_sound heq
                      obtain ⟨hpk, hjp⟩ := hpk_pred
                      have hkeys : ∀ e ∈ spec'.keys, parentOrFkExpr w (w + fk') e = true :=
                        List.all_eq_true.mp hkeysBool
                      have hsets' : spec'.sets = none := by
                        dsimp only [spec']
                        cases proj? <;> simp [substGrouping, hsets]
                      have hspec_eq :
                          spec.run (DAG.read (DAG.tables db g) i) =
                          spec'.run ((joinRows .inner jp (DAG.read (DAG.tables db g) a)
                              (DAG.read (DAG.tables db g) b)).filter (test filtPred)) := by
                        rw [unwrapJoinInput_sound db g i hu]
                        dsimp only [spec']
                        cases proj? with
                        | none => rfl
                        | some es =>
                          exact Grouping.run_map_project es spec hsets hcallsBasic _
                      rw [hspec_eq]
                      rw [joinRows_inner_filter_split jp filtPred pL pR w
                        (DAG.read (DAG.tables db g) a) (DAG.read (DAG.tables db g) b) hw hsp]
                      rw [joinRows_inner_pred_congr hjp]
                      simp only [DAG.Replacement.result]
                      rw [buildOuterNodes_eval, buildJoinNodes_eval, buildChildNodes_eval]
                      exact equijoin_rollup_exact pk fk' w hpk spec' rcs hsets' hkeys hdec
                        ((DAG.read (DAG.tables db g) a).filter (test pL))
                        ((DAG.read (DAG.tables db g) b).filter (test pR))
                        (fun r hr => hw r (List.mem_filter.mp hr).1)
                  · rfl
      · rfl
    | _ => rfl

/-- Conservative syntactic pre-filter matching `.aggregate` nodes eligible for
`factor.equijoin-sum-rollup` (`SUM` / `AVG` only so SQL output types are preserved
without widening `COUNT` from `BIGINT` to `HUGEINT`). -/
def equijoinSumRollupAccepts : DAG.Node → Bool
  | .aggregate spec _ =>
    spec.sets.isNone && !spec.calls.isEmpty &&
      spec.calls.all fun c =>
        !c.distinct && c.filter == .const true &&
          match c.fn with
          | .sum _ | .avg _ => true
          | .count | .countExpr _ | .min _ | .max _ => false
  | _ => false

/-- Verified `DAG.Rule` for SQL-type-safe `SUM` / `AVG` pre-aggregation rollup below an inner equijoin. -/
def equijoinSumRollupRule : DAG.Rule :=
  .ofExpansion
    ⟨"factor.equijoin-sum-rollup", "aggregate", [.explore], 31, equijoinSumRollupAccepts⟩
    equijoinSumRollupExpansion

/-- Reassociate a dimension followed by two fact inputs before rolling up.
    Keep the dimension first to preserve the original group order at LIMIT.
    Partial sums still get combined after the join, including duplicate parents. -/
private def chainRollup (g : DAG.Graph) (spec : Grouping) (i : Nat) : DAG.Replacement :=
  let keep := DAG.Replacement.keep (.aggregate spec i)
  match DAG.prior g i with
  | .join .inner q ab c =>
    match DAG.prior g ab with
    | .join .inner p a b =>
      let widths := DAG.tabulate DAG.rowWidthProperty.derive g
      match DAG.read widths a, DAG.read widths b with
      | some wa, some wb =>
        match predUnshiftCols wa q with
        | some q' =>
          if predColsBelow (wa+wb) p && predShiftCols wa q' == q &&
             (extractEquiKeys wb q').isSome then
            let tail : DAG.Graph := [.join .inner p (a+1) 0, .join .inner q' b c]
            let rep := equijoinSumRollup (tail ++ g) spec 0
            if rep.nodes.length > 1 then ⟨rep.nodes ++ tail, rep.output⟩ else keep
          else keep
        | none => keep
      | _, _ => keep
    | _ => keep
  | _ => keep

private theorem assocChain (wa wb : Nat) (p q : Pred) (A B C : Table)
    (ha : ∀ a ∈ A, a.length = wa) (hb : ∀ b ∈ B, b.length = wb)
    (hp : predColsBelow (wa+wb) p) :
    joinRows .inner p A (joinRows .inner q B C) =
    joinRows .inner (predShiftCols wa q) (joinRows .inner p A B) C := by
  have h := DAG.joinRows_inner_assoc_push_bc wa wb p q (.const true) A B C ha hb hp
  have he (s : Pred) (l r : Table) :
      joinRows .inner (.and s (.const true)) l r = joinRows .inner s l r :=
    joinRows_inner_pred_congr (by intro x; rw [test_and]; exact Bool.and_true _) _ _
  rw [he, he] at h
  exact h.symm

private theorem chainRollup_sound (db : DB) (g : DAG.Graph) (spec : Grouping) (i : Nat) :
    (chainRollup g spec i).result db g = spec.run (DAG.read (DAG.tables db g) i) := by
  unfold chainRollup
  have hi := (DAG.prior_exec db g i).symm
  cases hj : DAG.prior g i with
  | join k q ab c =>
    cases k with
    | inner =>
      rw [hj] at hi
      dsimp only
      have hab := (DAG.prior_exec db g ab).symm
      cases hj' : DAG.prior g ab with
      | join k' p a b =>
        cases k' with
        | inner =>
          rw [hj'] at hab
          dsimp only
          cases ha : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) a with
          | none => rfl
          | some wa =>
            cases hb : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) b with
            | none => rfl
            | some wb =>
              dsimp only
              cases hq : predUnshiftCols wa q with
              | none => rfl
              | some q' =>
                dsimp only
                split
                · next h =>
                  simp only [Bool.and_eq_true,beq_iff_eq] at h
                  split
                  · let tail : DAG.Graph := [.join .inner p (a+1) 0, .join .inner q' b c]
                    have hs := equijoinSumRollupExpansion.sound db (tail ++ g) (.aggregate spec 0)
                    change (equijoinSumRollup (tail ++ g) spec 0).result db (tail ++ g) =
                      spec.run (DAG.read (DAG.tables db (tail ++ g)) 0) at hs
                    simp only [DAG.Replacement.result, List.append_assoc]
                    rw [← DAG.Replacement.result, hs, hi, DAG.Node.exec, hab]
                    simp only [tail, List.cons_append, List.nil_append, DAG.tables_cons, DAG.read_cons,
                      DAG.Node.exec]
                    rw [← h.1.2]
                    exact congrArg spec.run (assocChain wa wb p q' _ _ _
                      (DAG.rowWidthProperty.correct db trivial g a wa ha)
                      (DAG.rowWidthProperty.correct db trivial g b wb hb) h.1.1)
                  · rfl
                · rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

open DAG

private def projectInput : DAG.Node → Option (List Expr × Nat)
  | .project es i | .calc (.const true) es i => some (es,i)
  | _ => none

private theorem projectInput_sound (n : DAG.Node) (get : Nat → Table) {es : List Expr} {i : Nat}
    (h : projectInput n = some (es,i)) : n.exec db get = (get i).map (project es) := by
  unfold projectInput at h
  split at h <;> try simp only [Option.some.injEq, Prod.mk.injEq] at h
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  · obtain ⟨rfl,rfl⟩ := h
    simp only [DAG.Node.exec, List.filter_eq_self.mpr (show ∀ r ∈ get _, test (.const true) r = true from fun _ _ => rfl)]
  · contradiction

/-- Inline the measure projection into the aggregate only when the resulting
    join can be rolled up. On a miss keep the original projection intact. -/
private def projectedRollup (roll : DAG.Graph → Grouping → Nat → DAG.Replacement)
    (sound : ∀ db g spec i, (roll g spec i).result db g =
      spec.run (DAG.read (DAG.tables db g) i)) : DAG.Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      match projectInput (DAG.prior g i) with
      | some (es,j) =>
        if equijoinSumRollupAccepts (.aggregate spec i) then
          let r := roll g (substGrouping es spec) j
          if r.nodes.length > 1 then r else .keep n
        else .keep n
      | none => roll g spec i
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | aggregate spec i =>
      dsimp only
      cases h : projectInput (DAG.prior g i) with
      | none => exact sound db g spec i
      | some args =>
        obtain ⟨es,j⟩ := args
        dsimp only
        split
        · next ha =>
          split
          · simp only [equijoinSumRollupAccepts, Bool.and_eq_true, Option.isNone_iff_eq_none,
              List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at ha
            rw [sound, DAG.Node.exec, ← DAG.prior_exec db g i, projectInput_sound _ _ h]
            exact (Grouping.run_map_project es spec ha.1.1
              (fun c hc => (ha.2 c hc).1) _).symm
          · rfl
        · rfl
    | _ => rfl

def chainRollupExpansion := projectedRollup chainRollup chainRollup_sound

def chainRollupRule : DAG.Rule :=
  .ofExpansion ⟨"factor.chain-sum-rollup", "aggregate", [.explore], 31, equijoinSumRollupAccepts⟩
    chainRollupExpansion

private theorem appendKeys {xs ys us vs : Table}
    (h : xs.eraseDups = ys.eraseDups) (k : us.eraseDups = vs.eraseDups) :
    (xs ++ us).eraseDups = (ys ++ vs).eraseDups := by
  rw [← eraseDups_append_eraseDups, h, k, eraseDups_append_eraseDups]

private theorem repeatedKeys (xs ys : Table) (f : Row → Row) :
    (xs.flatMap fun _ => ys.map f).eraseDups =
    (ys.flatMap fun y => xs.map fun _ => f y).eraseDups := by
  have left : (xs.flatMap fun _ => ys.map f).eraseDups =
      if xs.isEmpty then [] else (ys.map f).eraseDups := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, ← eraseDups_append_eraseDups, ih]
      cases xs with
      | nil => simp [eraseDups_idem]
      | cons =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, eraseDups_append_eraseDups]
        exact eraseDups_append_self _
  rw [left]
  simp only [map_const_eq_replicate]
  rw [eraseDups_flatMap_replicate ys f (fun _ => xs.length)]
  cases xs with
  | nil =>
    have h : (ys.flatMap fun _ => ([] : Table)) = [] := by
      clear left
      induction ys <;> simp_all
    simp [h]
    rfl
  | cons =>
    have h : (ys.flatMap fun y => [f y]) = ys.map f := by
      clear left
      induction ys <;> simp_all
    simp [h]

private def dimRestore (wa wb wc : Nat) : List Expr :=
  identityExprs wa ++ (swapColsExprs wc wb).map (exprShiftCols wa)

private theorem dimRestore_eval (a b c : Row) :
    project (dimRestore a.length b.length c.length) ((a ++ c) ++ b) = (a ++ b) ++ c := by
  rw [List.append_assoc, List.append_assoc]
  unfold dimRestore project
  rw [List.map_append,List.map_map]
  congr 1
  · refine Eq.trans ?_ (project_identityExprs a)
    apply List.map_congr_left
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact expr_eval_append_left _ _ _ (decide_eq_true (List.mem_range.mp hi))
  · refine Eq.trans ?_ (project_swapColsExprs b c)
    exact List.map_congr_left fun e _ => expr_eval_shiftCols_append a (c ++ b) e

private theorem rotateRows (p q : Pred) (A B C : Table) (wa wb wc : Nat)
    (ha : ∀ a ∈ A, a.length = wa) (hb : ∀ b ∈ B, b.length = wb) (hc : ∀ c ∈ C, c.length = wc)
    (key : Row → Row) (hkey : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, key ((a ++ b) ++ c) = key ((a ++ List.replicate wb .null) ++ c)) :
    let orig := joinRows .inner (predShiftAbove wa wb q) (joinRows .inner p A B) C
    let rot := (joinRows .inner (predShiftAbove wa wc p) (joinRows .inner q A C) B).map
      (project (dimRestore wa wb wc))
    BagEq orig rot ∧ (orig.map key).eraseDups = (rot.map key).eraseDups := by
  dsimp only
  simp only [joinRows_inner_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def]
  induction A with
  | nil => simp [BagEq.refl]
  | cons a A ih =>
    have hlen := ha a (by simp)
    have ih' := ih (fun x hx => ha x (by simp [hx])) (fun x hx => hkey x (by simp [hx]))
    let bs := B.filter fun b => test p (a ++ b)
    let cs := C.filter fun c => test q (a ++ c)
    have h1 : (bs.flatMap fun b =>
        (C.filter fun c => test (predShiftAbove wa wb q) ((a ++ b) ++ c)).map
          (fun c => (a ++ b) ++ c)) =
        bs.flatMap fun b => cs.map fun c => (a ++ b) ++ c := by
      apply List.flatMap_congr
      intro b h
      rw [← hlen, ← hb b (List.mem_filter.mp h).1]
      simp only [pred_test_shiftAbove, cs]
    have h2 : (cs.flatMap fun c =>
        (B.filter fun b => test (predShiftAbove wa wc p) ((a ++ c) ++ b)).map
          (fun b => project (dimRestore wa wb wc) ((a ++ c) ++ b))) =
        cs.flatMap fun c => bs.map fun b => (a ++ b) ++ c := by
      apply List.flatMap_congr
      intro c h
      rw [← hlen, ← hc c (List.mem_filter.mp h).1]
      simp only [pred_test_shiftAbove]
      apply List.map_congr_left
      intro b h'
      rw [← hb b (List.mem_filter.mp h').1, dimRestore_eval]
    simp only [List.flatMap_cons, List.map_append]
    constructor
    · rw [h1, h2]
      exact List.Perm.append (flatMap_comm_perm (fun b c => (a ++ b) ++ c) bs cs).symm ih'.1
    · apply appendKeys _ ih'.2
      have hh1 := congrArg (List.map key) h1
      have hh2 := congrArg (List.map key) h2
      simp only [List.map_flatMap, List.map_map, Function.comp_def] at hh1 hh2
      rw [hh1, hh2]
      have hbc : ∀ b ∈ bs, ∀ c ∈ cs, key ((a ++ b) ++ c) = key ((a ++ List.replicate wb .null) ++ c) :=
        fun b h c k => hkey a (by simp) b (List.mem_filter.mp h).1 c (List.mem_filter.mp k).1
      refine Eq.trans ?_ ((repeatedKeys bs cs (fun c => key ((a ++ List.replicate wb .null) ++ c))).trans ?_)
      · exact congrArg List.eraseDups (List.flatMap_congr fun b h => List.map_congr_left (hbc b h))
      · exact congrArg List.eraseDups (List.flatMap_congr fun c k =>
          List.map_congr_left fun b h => (hbc b h c k).symm)

private theorem rotateGroup (spec : Grouping) (p q : Pred) (A B C : Table) (wa wb wc : Nat)
    (ha : ∀ a ∈ A, a.length = wa) (hb : ∀ b ∈ B, b.length = wb) (hc : ∀ c ∈ C, c.length = wc)
    (hk : spec.keys.all fun e => (exprUnshiftAbove wa wb e).isSome) :
    spec.run (joinRows .inner (predShiftAbove wa wb q) (joinRows .inner p A B) C) =
    spec.run ((joinRows .inner (predShiftAbove wa wc p) (joinRows .inner q A C) B).map
      (project (dimRestore wa wb wc))) := by
  unfold Grouping.run
  dsimp only
  apply List.flatMap_congr
  intro indices _
  let key : Row → Row := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
    if indices.contains i then x else Cell.null
  have hkey : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      key ((a ++ b) ++ c) = key ((a ++ List.replicate wb .null) ++ c) := by
    intro a h b k c _
    have he : project spec.keys ((a ++ b) ++ c) =
        project spec.keys ((a ++ List.replicate wb .null) ++ c) := by
      apply List.map_congr_left
      intro e he
      obtain ⟨e',he'⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hk e he)
      rw [← exprShiftAbove_of_unshiftAbove wa wb he', ← ha a h, ← hb b k, expr_eval_shiftAbove]
      simpa using (expr_eval_shiftAbove a (List.replicate b.length Cell.null) c e').symm
    unfold key
    rw [he]
  obtain ⟨hperm,hkeys⟩ := rotateRows p q A B C wa wb wc ha hb hc key hkey
  rw [hkeys]
  apply List.map_congr_left
  intro k _
  congr 1
  apply List.map_congr_left
  intro call _
  exact AggCall.run_bag_congr _ (BagEq.filter _ hperm)

/-- Move a second dimension ahead of the fact input when all grouping keys
    ignore the fact rows. The group order proof also covers duplicate dimensions. -/
private def rotateRollup (g : DAG.Graph) (spec : Grouping) (i : Nat) : DAG.Replacement :=
  let keep := DAG.Replacement.keep (.aggregate spec i)
  match DAG.prior g i with
  | .join .inner q ab c =>
    match DAG.prior g ab with
    | .join .inner p a b =>
      let widths := DAG.tabulate DAG.rowWidthProperty.derive g
      match DAG.read widths a, DAG.read widths b, DAG.read widths c with
      | some wa, some wb, some wc =>
        match predUnshiftAbove wa wb q with
        | some q' =>
          if spec.keys.all (fun e => (exprUnshiftAbove wa wb e).isSome) then
            let tail : DAG.Graph := [.project (dimRestore wa wb wc) 0, .join .inner (predShiftAbove wa wc p) 0 (b+1), .join .inner q' a c]
            let rep := equijoinSumRollup (tail ++ g) spec 0
            if rep.nodes.length > 1 then ⟨rep.nodes ++ tail, rep.output⟩ else keep
          else keep
        | none => keep
      | _, _, _ => keep
    | _ => keep
  | _ => keep

private theorem rotateRollup_sound (db : DB) (g : DAG.Graph) (spec : Grouping) (i : Nat) :
    (rotateRollup g spec i).result db g = spec.run (DAG.read (DAG.tables db g) i) := by
  unfold rotateRollup
  have hi := (DAG.prior_exec db g i).symm
  cases hj : DAG.prior g i with
  | join k q ab c =>
    cases k with
    | inner =>
      rw [hj] at hi
      dsimp only
      have hab := (DAG.prior_exec db g ab).symm
      cases hj' : DAG.prior g ab with
      | join k' p a b =>
        cases k' with
        | inner =>
          rw [hj'] at hab
          dsimp only
          cases ha : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) a with
          | none => rfl
          | some wa =>
            cases hb : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) b with
            | none => rfl
            | some wb =>
              cases hc : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) c with
              | none => rfl
              | some wc =>
                dsimp only
                cases hq : predUnshiftAbove wa wb q with
                | none => rfl
                | some q' =>
                  dsimp only
                  split
                  · next h =>
                    split
                    · let tail : DAG.Graph := [.project (dimRestore wa wb wc) 0, .join .inner (predShiftAbove wa wc p) 0 (b+1), .join .inner q' a c]
                      have hs := equijoinSumRollupExpansion.sound db (tail ++ g) (.aggregate spec 0)
                      change (equijoinSumRollup (tail ++ g) spec 0).result db (tail ++ g) =
                        spec.run (DAG.read (DAG.tables db (tail ++ g)) 0) at hs
                      simp only [DAG.Replacement.result, List.append_assoc]
                      rw [← DAG.Replacement.result, hs, hi, DAG.Node.exec, hab]
                      simp only [tail, List.cons_append, List.nil_append, DAG.tables_cons, DAG.read_cons,
                        DAG.Node.exec]
                      rw [← predShiftAbove_of_unshiftAbove wa wb hq]
                      exact (rotateGroup spec p q' _ _ _ wa wb wc
                        (DAG.rowWidthProperty.correct db trivial g a wa ha)
                        (DAG.rowWidthProperty.correct db trivial g b wb hb)
                        (DAG.rowWidthProperty.correct db trivial g c wc hc) h).symm
                    · rfl
                  · rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

def rotateRollupExpansion := projectedRollup rotateRollup rotateRollup_sound

def rotateRollupRule : DAG.Rule :=
  .ofExpansion ⟨"factor.rotate-sum-rollup", "aggregate", [.explore], 31, equijoinSumRollupAccepts⟩
    rotateRollupExpansion

end SummonDB.Factorization.SumRollupRule
