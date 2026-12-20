import SummonDB.Rules.Predicate.Membership

namespace SummonDB.DAG

def scalarEntries (xs : List Atom) : Table := xs.map fun x => [.scalar x]

def sealedIn (c : Nat) (xs : List Atom) : Pred :=
  .eq (.call .inArray (.col c) (.lit (.array xs))) (.lit (.scalar (.bool true)))

private theorem test_list (c : Nat) (xs : List Atom) (r : Row) :
    test (literalMembership c (scalarEntries xs)) r =
      xs.any (fun x => test (.eq (.col c) (.lit (.scalar x))) r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change test (.or _ (literalMembership c (scalarEntries xs))) _ = _
    have hor (a b : Pred) : test (.or a b) r = (test a r || test b r) := by
      simp [test, Pred.eval]
    rw [hor, ih, List.any_cons]
    simp [Row.atCol]

theorem sealedIn_test (c : Nat) (xs : List Atom) (r : Row) :
    test (sealedIn c xs) r = test (literalMembership c (scalarEntries xs)) r := by
  rw [test_list]
  unfold sealedIn
  have hb : ∀ v : Atom, (xs.any fun x => test (.eq (.lit (.scalar v)) (.lit (.scalar x))) r) =
      (v != .null && xs.contains v) := by
    intro v
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, test, Pred.eval, Expr.eval, Cell.sqlEq, Cell.null,
      Cell.scalar.injEq, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem]
    constructor
    · rintro ⟨x,hx,ht⟩
      split at ht
      · cases ht
      · next h =>
        have he : v = x := of_decide_eq_true ht
        exact ⟨fun hn => h (.inl hn), he.symm ▸ hx⟩
    · rintro ⟨h,hm⟩
      exact ⟨v,hm,by simp [h, Truth.accept]⟩
  cases hv : r.atCol c with
  | scalar v =>
    have hh := hb v
    simp only [test, Pred.eval, Expr.eval] at hh ⊢
    rw [hv,hh]
    cases xs with
    | nil => simp [sealedIn, test, Pred.eval, Expr.eval, Builtin.eval, Builtin.raw, hv,
        Builtin.result, DataType.checked, DataType.accepts, ScalarType.accepts, Atom.kind,
        Cell.sqlEq, Cell.null, Truth.accept]
    | cons x xs =>
      by_cases hn : v = .null <;> by_cases hm : (x :: xs).contains v <;>
        by_cases hz : (x :: xs).contains Atom.null <;>
        simp_all [sealedIn, test, Pred.eval, Expr.eval, Builtin.eval, Builtin.raw, Builtin.result,
          DataType.checked, DataType.accepts, ScalarType.accepts, Atom.kind,
          Cell.sqlEq, Cell.null, Truth.accept]
  | _ =>
    simp [sealedIn, test, Pred.eval, Expr.eval, hv, Builtin.eval, Builtin.raw, Builtin.result,
      DataType.checked, DataType.accepts, Cell.sqlEq, Cell.null, Truth.accept]
    try (intro x _; split <;> rfl)

private def atoms (rs : Table) : List Atom :=
  rs.filterMap fun row => match row with | [.scalar a] => some a | _ => none

/-! ## Production rewrite: semi-join over a one-column constant `VALUES` to `= ANY(ARRAY[...])` -/

def sealValues : Expansion where
  apply g n := match n with
    | .join .semi (.eq (.col c) (.col w)) i j =>
      match prior g j with
      | .values [_] rs =>
        if read (tabulate rowWidthProperty.derive g) i = some w ∧ c < w ∧
            scalarEntries (atoms rs) = rs then
          .keep (.filter (sealedIn c (atoms rs)) i)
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
          change (read (tables db g) i).filter (test (sealedIn c (atoms rs))) =
            joinRows .semi (.eq (.col c) (.col w)) _ (read (tables db g) j)
          rw [funext (sealedIn_test c (atoms rs)), h.2.2, ← prior_exec db g j, hj]
          exact membership_sound g i c w h.1 h.2.1 db rs
        · rfl
      · rfl
    · rfl

def sealValuesRule : Rule :=
  .ofExpansion ⟨"expr.in-values-to-any","predicate",[.explore],43,
    fun | .join .semi (.eq (.col _) (.col _)) .. => true | _ => false⟩ sealValues

end SummonDB.DAG
