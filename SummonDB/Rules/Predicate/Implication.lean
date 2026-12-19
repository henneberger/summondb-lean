import SummonDB.Rules.Predicate.Contradiction

namespace SummonDB

/-- Single conjunct implication check `c ⊢ q` in filter context. -/
def Pred.conjunctImplies (c q : Pred) : Bool :=
  c == q || match q with
  | .const true => true
  | .neg (.isNull a) => c.rejectsNull a
  | .notDistinct a b =>
      a == b || match c with
      | .eq x y | .notDistinct x y => (x == a && y == b) || (x == b && y == a)
      | _ => false
  | .eq a b =>
      (a == b && c.rejectsNull a) || match c with
      | .eq x y => x == b && y == a
      | _ => false
  | .gt a (.lit v2) =>
      (match c with
        | .gt x (.lit v1) => x == a && v1.sqlGt v2 == some true
        | _ => false) ||
      (match c.eqLit? with
        | some (x, v1) => x == a && v1.sqlGt v2 == some true
        | none => false)
  | .gt (.lit v2) a =>
      (match c with
        | .gt (.lit v1) x => x == a && v2.sqlGt v1 == some true
        | _ => false) ||
      (match c.eqLit? with
        | some (x, v1) => x == a && v2.sqlGt v1 == some true
        | none => false)
  | _ => false

theorem Pred.conjunctImplies_sound (c q : Pred) (r : Row)
    (hi : c.conjunctImplies q = true) (hc : test c r = true) :
    test q r = true := by
  unfold conjunctImplies at hi
  simp only [Bool.or_eq_true, beq_iff_eq] at hi
  rcases hi with rfl | hm
  · exact hc
  · have hc' := (testTrue_iff c r).mp hc
    split at hm
    · rfl
    · next a =>
      have hna := rejectsNull_sound a c r hm hc
      simp [test, eval, hna, Truth.neg, Truth.accept]
    · next a b =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      rcases hm with rfl | hm'
      · simp [test, eval, Truth.accept]
      · split at hm'
        · next x y =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm'
          have hxy := ((Pred.eq_spec r x y).mp hc').2
          rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [test, eval, hxy, Truth.accept]
        · next x y =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm'
          have hxy : x.eval r = y.eval r := by simpa [Pred.eval] using hc'
          rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [test, eval, hxy, Truth.accept]
        · contradiction
    · next a b =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨rfl, hrn⟩ | hm'
      · have hna := rejectsNull_sound a c r hrn hc
        rw [testTrue_iff, Pred.eq_spec]
        exact ⟨hna, rfl⟩
      · split at hm'
        · next x y =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hm'
          rcases hm' with ⟨rfl, rfl⟩
          have ⟨hnx, hxy⟩ := (Pred.eq_spec r x y).mp hc'
          rw [testTrue_iff, Pred.eq_spec]
          exact ⟨by rw [← hxy]; exact hnx, hxy.symm⟩
        · contradiction
    · next a v2 =>
      simp only [Bool.or_eq_true] at hm
      rcases hm with hgt | heql
      · split at hgt
        · next x v1 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hgt
          rcases hgt with ⟨rfl, hcmp⟩
          rw [testTrue_iff]
          exact Cell.sqlGt_trans hc' hcmp
        · contradiction
      · cases hce : c.eqLit? with
        | none => simp [hce] at heql
        | some xv1 =>
          rcases xv1 with ⟨x, v1⟩
          simp only [hce, Bool.and_eq_true, beq_iff_eq] at heql
          rcases heql with ⟨rfl, hcmp⟩
          have hx := Pred.eqLit?_sound hce hc
          rw [testTrue_iff, Pred.eval, Expr.eval, hx]
          exact hcmp
    · next v2 a _ =>
      simp only [Bool.or_eq_true] at hm
      rcases hm with hgt | heql
      · split at hgt
        · next v1 x =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hgt
          rcases hgt with ⟨rfl, hcmp⟩
          rw [testTrue_iff]
          exact Cell.sqlGt_trans hcmp hc'
        · contradiction
      · cases hce : c.eqLit? with
        | none => simp [hce] at heql
        | some xv1 =>
          rcases xv1 with ⟨x, v1⟩
          simp only [hce, Bool.and_eq_true, beq_iff_eq] at heql
          rcases heql with ⟨rfl, hcmp⟩
          have hx := Pred.eqLit?_sound hce hc
          rw [testTrue_iff, Pred.eval, Expr.eval, hx]
          exact hcmp
    · contradiction

/-- Certified filter-context implication check `p ⊢ q`: whenever `p.implies q = true`,
every row accepted by `p` is also accepted by `q`. Reusable by join/predicate rules. -/
def Pred.implies (p q : Pred) : Bool :=
  if p.isContradiction then true
  else match q with
  | .const true => true
  | .and q1 q2 => p.implies q1 && p.implies q2
  | .or q1 q2 => p.conjuncts.any (·.conjunctImplies q) || p.implies q1 || p.implies q2
  | _ =>
    match p with
    | .or p1 p2 => p1.implies q && p2.implies q
    | _ => p.conjuncts.any (·.conjunctImplies q)

theorem Pred.implies_sound (p q : Pred) (r : Row)
    (hi : p.implies q = true) (hp : test p r = true) :
    test q r = true := by
  unfold implies at hi
  split at hi
  · next hc =>
    rw [isContradiction_sound p r hc] at hp
    contradiction
  · cases q with
    | const b =>
      cases b
      · cases p with
        | or p1 p2 =>
          simp only [Bool.and_eq_true] at hi
          have hor := (Pred.or_spec r p1 p2).mp ((testTrue_iff _ r).mp hp)
          rcases hor with h1 | h2
          · exact implies_sound p1 (.const false) r hi.1 ((testTrue_iff _ r).mpr h1)
          · exact implies_sound p2 (.const false) r hi.2 ((testTrue_iff _ r).mpr h2)
        | _ =>
          rw [← Pred.test_conjuncts] at hp
          simp only [List.any_eq_true] at hi
          obtain ⟨c, hcm, hci⟩ := hi
          exact conjunctImplies_sound c (.const false) r hci (List.all_eq_true.mp hp c hcm)
      · rfl
    | and q1 q2 =>
      simp only [Bool.and_eq_true] at hi
      simp only [test_and, Bool.and_eq_true]
      exact ⟨implies_sound p q1 r hi.1 hp, implies_sound p q2 r hi.2 hp⟩
    | or q1 q2 =>
      simp only [Bool.or_eq_true] at hi
      rcases hi with (hdirect | h1) | h2
      · rw [← Pred.test_conjuncts] at hp
        simp only [List.any_eq_true] at hdirect
        obtain ⟨c, hcm, hci⟩ := hdirect
        exact conjunctImplies_sound c (.or q1 q2) r hci (List.all_eq_true.mp hp c hcm)
      · rw [testTrue_iff, Pred.or_spec]
        exact Or.inl ((testTrue_iff q1 r).mp (implies_sound p q1 r h1 hp))
      · rw [testTrue_iff, Pred.or_spec]
        exact Or.inr ((testTrue_iff q2 r).mp (implies_sound p q2 r h2 hp))
    | _ =>
      cases p with
      | or p1 p2 =>
        simp only [Bool.and_eq_true] at hi
        have hor := (Pred.or_spec r p1 p2).mp ((testTrue_iff _ r).mp hp)
        rcases hor with h1 | h2
        · exact implies_sound p1 _ r hi.1 ((testTrue_iff _ r).mpr h1)
        · exact implies_sound p2 _ r hi.2 ((testTrue_iff _ r).mpr h2)
      | _ =>
        rw [← Pred.test_conjuncts] at hp
        simp only [List.any_eq_true] at hi
        obtain ⟨c, hcm, hci⟩ := hi
        exact conjunctImplies_sound c _ r hci (List.all_eq_true.mp hp c hcm)
termination_by sizeOf p + sizeOf q

end SummonDB
