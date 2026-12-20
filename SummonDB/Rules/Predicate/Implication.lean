import SummonDB.Rules.Predicate.Folding
import SummonDB.Rules.Predicate.Range

namespace SummonDB

/-- Single conjunct implication check `c ⊢ q` in filter context. -/
def Pred.conjunctImplies (c q : Pred) : Bool :=
  c == q || c.rangeImplies q || match q with
  | .const true => true
  | .neg p =>
    match p with
    | .isNull a => c.rejectsNull a
    | _ => false
  | .notDistinct a b =>
      a == b || match c with
      | .eq x y | .notDistinct x y => (x == a && y == b) || (x == b && y == a)
      | _ => false
  | .eq a b =>
      (a == b && c.rejectsNull a) || match c with
      | .eq x y => x == b && y == a
      | _ => false
  | .gt a b =>
    match b with
    | .lit v2 =>
      (match c with
        | .gt x y =>
          match y with
          | .lit v1 => x == a && v1.sqlGt v2 == some true
          | _ => false
        | _ => false) ||
      (match c.eqLit? with
        | some (x, v1) => x == a && v1.sqlGt v2 == some true
        | none => false)
    | _ =>
      match a with
      | .lit v2 =>
        (match c with
          | .gt x y =>
            match x with
            | .lit v1 => y == b && v2.sqlGt v1 == some true
            | _ => false
          | _ => false) ||
        (match c.eqLit? with
          | some (x, v1) => x == b && v2.sqlGt v1 == some true
          | none => false)
      | _ => false
  | _ => false

private theorem gtLitRight_sound {c : Pred} {a : Expr} {v2 : Cell} {r : Row}
    (h : ((match c with
            | .gt x y =>
              match y with
              | .lit v1 => x == a && v1.sqlGt v2 == some true
              | _ => false
            | _ => false) ||
          (match c.eqLit? with
            | some (x, v1) => x == a && v1.sqlGt v2 == some true
            | none => false)) = true)
    (hc : test c r = true) :
    test (.gt a (.lit v2)) r = true := by
  have hc' := (testTrue_iff c r).mp hc
  rw [Bool.or_eq_true] at h
  rcases h with hgt | heql
  · cases c with
    | gt x y =>
      cases y with
      | lit v1 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hgt
        rcases hgt with ⟨rfl, hcmp⟩
        rw [testTrue_iff]
        exact Cell.sqlGt_trans hc' hcmp
      | _ => cases hgt
    | _ => cases hgt
  · cases hce : c.eqLit? with
    | none => rw [hce] at heql; cases heql
    | some xv1 =>
      rcases xv1 with ⟨x, v1⟩
      rw [hce] at heql
      simp only [Bool.and_eq_true, beq_iff_eq] at heql
      rcases heql with ⟨rfl, hcmp⟩
      have hx := Pred.eqLit?_sound hce hc
      rw [testTrue_iff, Pred.eval, Expr.eval, hx]
      exact hcmp

private theorem gtLitLeft_sound {c : Pred} {a : Expr} {v2 : Cell} {r : Row}
    (h : ((match c with
            | .gt x y =>
              match x with
              | .lit v1 => y == a && v2.sqlGt v1 == some true
              | _ => false
            | _ => false) ||
          (match c.eqLit? with
            | some (x, v1) => x == a && v2.sqlGt v1 == some true
            | none => false)) = true)
    (hc : test c r = true) :
    test (.gt (.lit v2) a) r = true := by
  have hc' := (testTrue_iff c r).mp hc
  rw [Bool.or_eq_true] at h
  rcases h with hgt | heql
  · cases c with
    | gt x y =>
      cases x with
      | lit v1 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hgt
        rcases hgt with ⟨rfl, hcmp⟩
        rw [testTrue_iff]
        exact Cell.sqlGt_trans hcmp hc'
      | _ => cases hgt
    | _ => cases hgt
  · cases hce : c.eqLit? with
    | none => rw [hce] at heql; cases heql
    | some xv1 =>
      rcases xv1 with ⟨x, v1⟩
      rw [hce] at heql
      simp only [Bool.and_eq_true, beq_iff_eq] at heql
      rcases heql with ⟨rfl, hcmp⟩
      have hx := Pred.eqLit?_sound hce hc
      rw [testTrue_iff, Pred.eval, hx]
      exact hcmp

theorem Pred.conjunctImplies_sound (c q : Pred) (r : Row)
    (hi : c.conjunctImplies q = true) (hc : test c r = true) :
    test q r = true := by
  unfold conjunctImplies at hi
  simp only [Bool.or_eq_true, beq_iff_eq] at hi
  rcases hi with (rfl | hrange) | hm
  · exact hc
  · exact Pred.rangeImplies_sound c q r hrange hc
  · have hc' := (testTrue_iff c r).mp hc
    cases q with
    | const b =>
      cases b
      · cases hm
      · rfl
    | neg p =>
      cases p with
      | isNull a =>
        have hna := rejectsNull_sound a c r hm hc
        rw [test, eval, eval, decide_eq_false hna]; rfl
      | _ => cases hm
    | notDistinct a b =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      rcases hm with rfl | hm'
      · rw [test, eval, decide_eq_true rfl]; rfl
      · cases c with
        | eq x y =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm'
          have hxy := ((Pred.eq_spec r x y).mp hc').2
          rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [test, eval, decide_eq_true hxy]; rfl
          · rw [test, eval, decide_eq_true hxy.symm]; rfl
        | notDistinct x y =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm'
          have hxy : x.eval r = y.eval r := by
            rw [Pred.eval] at hc'
            exact of_decide_eq_true (Option.some.inj hc')
          rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [test, eval, decide_eq_true hxy]; rfl
          · rw [test, eval, decide_eq_true hxy.symm]; rfl
        | _ => cases hm'
    | eq a b =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨rfl, hrn⟩ | hm'
      · have hna := rejectsNull_sound a c r hrn hc
        rw [testTrue_iff, Pred.eq_spec]
        exact ⟨hna, rfl⟩
      · cases c with
        | eq x y =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hm'
          rcases hm' with ⟨rfl, rfl⟩
          have ⟨hnx, hxy⟩ := (Pred.eq_spec r x y).mp hc'
          rw [testTrue_iff, Pred.eq_spec]
          exact ⟨by rw [← hxy]; exact hnx, hxy.symm⟩
        | _ => cases hm'
    | gt a b =>
      cases b with
      | lit v2 => exact gtLitRight_sound hm hc
      | _ =>
        cases a with
        | lit v2 => exact gtLitLeft_sound hm hc
        | _ => cases hm
    | _ => cases hm

private def impliesAtom (q : Pred) : Pred → Bool
  | .or p1 p2 => impliesAtom q p1 && impliesAtom q p2
  | p => if p.isContradiction then true else p.conjuncts.any (·.conjunctImplies q)

private def impliesPos (p : Pred) : Pred → Bool
  | .const true => true
  | .and q1 q2 => impliesPos p q1 && impliesPos p q2
  | .or q1 q2 => p.conjuncts.any (·.conjunctImplies (.or q1 q2)) || impliesPos p q1 || impliesPos p q2
  | q => impliesAtom q p

/-- Certified filter-context implication check `p ⊢ q`: whenever `p.implies q = true`,
every row accepted by `p` is also accepted by `q`. Reusable by join/predicate rules. -/
def Pred.implies (p q : Pred) : Bool :=
  if p.isContradiction then true else impliesPos p q

private theorem conjuncts_any_implies_sound {p q : Pred} {r : Row}
    (h : p.conjuncts.any (·.conjunctImplies q) = true) (hp : test p r = true) :
    test q r = true := by
  rw [← Pred.test_conjuncts] at hp
  simp only [List.any_eq_true] at h
  obtain ⟨c, hcm, hci⟩ := h
  exact Pred.conjunctImplies_sound c q r hci (List.all_eq_true.mp hp c hcm)

private theorem impliesAtom_sound (q p : Pred) (r : Row)
    (hi : impliesAtom q p = true) (hp : test p r = true) :
    test q r = true := by
  induction p with
  | or p1 p2 ih1 ih2 =>
    simp only [impliesAtom, Bool.and_eq_true] at hi
    rcases (Pred.or_spec r p1 p2).mp ((testTrue_iff _ r).mp hp) with hp1 | hp2
    · exact ih1 hi.1 ((testTrue_iff _ r).mpr hp1)
    · exact ih2 hi.2 ((testTrue_iff _ r).mpr hp2)
  | _ =>
    dsimp [impliesAtom] at hi
    split at hi
    · next hc =>
      rw [Pred.isContradiction_sound _ r hc] at hp
      contradiction
    · exact conjuncts_any_implies_sound hi hp

private theorem impliesPos_sound (p q : Pred) (r : Row)
    (hi : impliesPos p q = true) (hp : test p r = true) :
    test q r = true := by
  induction q with
  | const b =>
    cases b
    · exact impliesAtom_sound (.const false) p r hi hp
    · rfl
  | and q1 q2 ih1 ih2 =>
    simp only [impliesPos, Bool.and_eq_true] at hi
    rw [test_and, Bool.and_eq_true]
    exact ⟨ih1 hi.1, ih2 hi.2⟩
  | or q1 q2 ih1 ih2 =>
    simp only [impliesPos, Bool.or_eq_true] at hi
    rcases hi with (hdirect | h1) | h2
    · exact conjuncts_any_implies_sound hdirect hp
    · rw [testTrue_iff, Pred.or_spec]
      exact Or.inl ((testTrue_iff q1 r).mp (ih1 h1))
    · rw [testTrue_iff, Pred.or_spec]
      exact Or.inr ((testTrue_iff q2 r).mp (ih2 h2))
  | _ => exact impliesAtom_sound _ p r hi hp

theorem Pred.implies_sound (p q : Pred) (r : Row)
    (hi : p.implies q = true) (hp : test p r = true) :
    test q r = true := by
  unfold implies at hi
  split at hi
  · next hc =>
    rw [isContradiction_sound p r hc] at hp
    contradiction
  · exact impliesPos_sound p q r hi hp

/-- Remove a common factor in filter context. Never descend through NOT,
    which distinguishes UNKNOWN from FALSE. -/
private def without (q : Pred) : Pred → Pred
  | .and a b => .and (without q a) (without q b)
  | .or a b => if q == .or a b then .const true else .or (without q a) (without q b)
  | p => if q == p then .const true else p

private theorem acceptOr (p q : Pred) (r : Row) :
    test (.or p q) r = (test p r || test q r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, testTrue_iff, Pred.or_spec]

private theorem without_sound (q p : Pred) (r : Row) (h : test q r = true) :
    test (without q p) r = test p r := by
  induction p <;> simp only [without, test_and, acceptOr, *]
  all_goals split
  all_goals first | rfl | simp_all [beq_iff_eq, acceptOr, show test (.const true) r = true from rfl]

private def candidates : Pred → List Pred
  | .or p _ => candidates p
  | p => p.conjuncts

private def factorList : List Pred → Pred → Pred
  | [], p => p
  | q :: qs, p =>
    if impliesAtom q p then .and q (factorList qs (without q p))
    else factorList qs p

private theorem factorList_sound (qs : List Pred) (p : Pred) (r : Row) :
    test (factorList qs p) r = test p r := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih =>
    simp only [factorList]
    split
    · next h =>
      rw [test_and, ih]
      by_cases hq : test q r = true
      · simp [hq, without_sound q p r hq]
      · have hp : test p r ≠ true := fun hp => hq (impliesAtom_sound q p r h hp)
        simp [hq, hp]
    · exact ih _

def Pred.factorFilter (p : Pred) : Pred :=
  match p with
  | .or .. => factorList (candidates p) p
  | _ => p

theorem Pred.factorFilter_sound (p : Pred) (r : Row) :
    test p.factorFilter r = test p r := by
  cases p <;> first | rfl | exact factorList_sound _ _ _

/-- An OR may span relations while each branch constrains the same input.
    Keep the original residual. Push only conditions certified for every branch. -/
def Pred.localCondition (keep : Pred → Bool) : Pred → Pred
  | .or a b => (Pred.or (a.localCondition keep) (b.localCondition keep)).reduce
  | p =>
    let q := (p.conjuncts.filter keep).foldr Pred.and (.const true)
    if p.implies q then q.reduce else .const true

theorem Pred.localCondition_sound (keep : Pred → Bool) (r : Row) (p : Pred)
    (hp : test p r = true) : test (p.localCondition keep) r = true := by
  induction p with
  | or a b ha hb =>
    simp only [localCondition, test, reduce_eval]
    apply (testTrue_iff _ _).mpr
    apply (Pred.or_spec r _ _).mpr
    rcases (Pred.or_spec r _ _).mp ((testTrue_iff _ _).mp hp) with h | h
    · exact .inl ((testTrue_iff _ _).mp (ha ((testTrue_iff _ _).mpr h)))
    · exact .inr ((testTrue_iff _ _).mp (hb ((testTrue_iff _ _).mpr h)))
  | _ =>
    simp only [localCondition]
    split
    · next h =>
      have ht := Pred.implies_sound _ _ r h hp
      simpa only [test, reduce_eval] using ht
    · rfl

end SummonDB
