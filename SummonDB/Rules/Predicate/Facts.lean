import SummonDB.Semantics.CellOrder
import SummonDB.Rules.Expression.Normalize

namespace SummonDB

/-- Whether `e` strictly propagates `Cell.null` from `target`: whenever `target` evaluates
to `Cell.null`, `e` also evaluates to `Cell.null`. -/
def Expr.strictIn : Expr → Expr → Bool
  | .abs x, target => (.abs x == target) || x.strictIn target
  | .add a b, target => (.add a b == target) || a.strictIn target || b.strictIn target
  | .mul a b, target => (.mul a b == target) || a.strictIn target || b.strictIn target
  | e, target => e == target

theorem Expr.strictIn_null (target e : Expr) (r : Row)
    (hs : e.strictIn target = true) (hn : target.eval r = .null) :
    e.eval r = .null := by
  induction e with
  | call op a b _ _ =>
    simp only [strictIn, beq_iff_eq] at hs
    rw [hs, hn]
  | lit v =>
    simp only [strictIn, beq_iff_eq] at hs
    rw [hs, hn]
  | col i =>
    simp only [strictIn, beq_iff_eq] at hs
    rw [hs, hn]
  | abs a ih =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | ha
    · exact hn
    · simp [eval, ih ha, Cell.absolute, Cell.null, Cell.number?]
  | add a b iha ihb =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with (rfl | ha) | hb
    · exact hn
    · simp [eval, iha ha, Cell.arith, Cell.null, Cell.number?]
    · rw [eval, ihb hb]; exact Cell.arith_none_right _ _ rfl
  | mul a b iha ihb =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with (rfl | ha) | hb
    · exact hn
    · simp [eval, iha ha, Cell.arith, Cell.null, Cell.number?]
    · rw [eval, ihb hb]; exact Cell.arith_none_right _ _ rfl

/-- Whether `p` is guaranteed to evaluate to a two-valued `some b` (never `none` / UNKNOWN). -/
def Pred.isBoolean : Pred → Bool
  | .const _ | .isNull _ | .notDistinct _ _ => true
  | .neg p => p.isBoolean
  | .and a b | .or a b => a.isBoolean && b.isBoolean
  | .unknown | .gt _ _ | .eq _ _ => false

theorem Pred.isBoolean_spec (r : Row) (p : Pred) (h : p.isBoolean = true) :
    ∃ b : Bool, p.eval r = some b := by
  induction p with
  | const b => exact ⟨b, rfl⟩
  | unknown | gt _ _ | eq _ _ => simp [isBoolean] at h
  | isNull a => exact ⟨_, rfl⟩
  | notDistinct a b => exact ⟨_, rfl⟩
  | neg a ih =>
    obtain ⟨b, hb⟩ := ih h
    exact ⟨!b, by simp [eval, hb, Truth.neg]⟩
  | and a b iha ihb =>
    simp only [isBoolean, Bool.and_eq_true] at h
    obtain ⟨ba, hba⟩ := iha h.1
    obtain ⟨bb, hbb⟩ := ihb h.2
    exact ⟨ba && bb, by cases ba <;> cases bb <;> simp [eval, hba, hbb, Truth.and]⟩
  | or a b iha ihb =>
    simp only [isBoolean, Bool.and_eq_true] at h
    obtain ⟨ba, hba⟩ := iha h.1
    obtain ⟨bb, hbb⟩ := ihb h.2
    exact ⟨ba || bb, by cases ba <;> cases bb <;> simp [eval, hba, hbb, Truth.or]⟩

/-- Flatten top-level conjunctions into a list of conjuncts. -/
def Pred.conjuncts : Pred → List Pred
  | .and a b => a.conjuncts ++ b.conjuncts
  | p => [p]

/-- Rebuild a conjunction from a list of conjuncts. -/
def Pred.ofConjuncts : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (ofConjuncts ps)

theorem Pred.test_conjuncts (p : Pred) (r : Row) :
    p.conjuncts.all (fun c => test c r) = test p r := by
  induction p with
  | and a b iha ihb =>
    simp [conjuncts, List.all_append, iha, ihb]
  | _ => simp [conjuncts]

theorem Pred.test_ofConjuncts (cs : List Pred) (r : Row) :
    test (Pred.ofConjuncts cs) r = cs.all (fun c => test c r) := by
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [ofConjuncts]
    | cons q qs =>
      simp only [ofConjuncts, test_and]
      rw [ih]
      rfl

/-- Certified NULL-rejection check: if `p.rejectsNull e = true`, then every row
accepted by `p` has `e.eval r ≠ Cell.null`. Reusable by join/outer-to-inner rules. -/
def Pred.rejectsNull (e : Expr) : Pred → Bool
  | .const false | .unknown => true
  | .neg (.isNull a) => a.strictIn e
  | .eq a b | .neg (.eq a b) | .gt a b | .neg (.gt a b) => a.strictIn e || b.strictIn e
  | .and a b => a.rejectsNull e || b.rejectsNull e
  | .or a b => a.rejectsNull e && b.rejectsNull e
  | _ => false

theorem Pred.rejectsNull_sound (e : Expr) (p : Pred) (r : Row)
    (h : p.rejectsNull e = true) (ht : test p r = true) :
    e.eval r ≠ .null := by
  intro hnull
  induction p with
  | const b =>
    cases b <;> simp [rejectsNull] at h
    simp [test, eval, Truth.accept] at ht
  | unknown =>
    simp [test, eval, Truth.accept] at ht
  | isNull _ | notDistinct _ _ =>
    simp [rejectsNull] at h
  | eq a b =>
    simp only [rejectsNull, Bool.or_eq_true] at h
    simp only [test, eval, Truth.accept] at ht
    cases heq : (a.eval r).sqlEq (b.eval r) with
    | none => simp [heq] at ht
    | some v =>
      have ⟨hna, hnb⟩ := Cell.sqlEq_isSome_nonnull heq
      rcases h with ha | hb
      · exact hna (Expr.strictIn_null e a r ha hnull)
      · exact hnb (Expr.strictIn_null e b r hb hnull)
  | gt a b =>
    simp only [rejectsNull, Bool.or_eq_true] at h
    simp only [test, eval, Truth.accept] at ht
    cases hgt : (a.eval r).sqlGt (b.eval r) with
    | none => simp [hgt] at ht
    | some v =>
      have ⟨hna, hnb⟩ := Cell.sqlGt_isSome_nonnull hgt
      rcases h with ha | hb
      · exact hna (Expr.strictIn_null e a r ha hnull)
      · exact hnb (Expr.strictIn_null e b r hb hnull)
  | neg q _ =>
    cases q with
    | isNull a =>
      simp only [rejectsNull] at h
      have ha := Expr.strictIn_null e a r h hnull
      simp [test, eval, ha, Truth.neg, Truth.accept] at ht
    | eq a b =>
      simp only [rejectsNull, Bool.or_eq_true] at h
      simp only [test, eval, Truth.neg, Truth.accept] at ht
      cases heq : (a.eval r).sqlEq (b.eval r) with
      | none => simp [heq] at ht
      | some v =>
        have ⟨hna, hnb⟩ := Cell.sqlEq_isSome_nonnull heq
        rcases h with ha | hb
        · exact hna (Expr.strictIn_null e a r ha hnull)
        · exact hnb (Expr.strictIn_null e b r hb hnull)
    | gt a b =>
      simp only [rejectsNull, Bool.or_eq_true] at h
      simp only [test, eval, Truth.neg, Truth.accept] at ht
      cases hgt : (a.eval r).sqlGt (b.eval r) with
      | none => simp [hgt] at ht
      | some v =>
        have ⟨hna, hnb⟩ := Cell.sqlGt_isSome_nonnull hgt
        rcases h with ha | hb
        · exact hna (Expr.strictIn_null e a r ha hnull)
        · exact hnb (Expr.strictIn_null e b r hb hnull)
    | _ => simp [rejectsNull] at h
  | and a b iha ihb =>
    simp only [rejectsNull, Bool.or_eq_true] at h
    simp only [test_and, Bool.and_eq_true] at ht
    rcases h with ha | hb
    · exact iha ha ht.1
    · exact ihb hb ht.2
  | or a b iha ihb =>
    simp only [rejectsNull, Bool.and_eq_true] at h
    have hor : a.eval r = some true ∨ b.eval r = some true := by
      rw [← Pred.or_spec]
      cases hev : (Pred.or a b).eval r with
      | none => simp [test, hev, Truth.accept] at ht
      | some v => cases v <;> simp [test, hev, Truth.accept] at ht ⊢
    rcases hor with ha | hb
    · exact iha h.1 (by simp [test, ha, Truth.accept])
    · exact ihb h.2 (by simp [test, hb, Truth.accept])

/-- Extract expression equalities guaranteed to hold on every row accepted by `p`.
Includes symmetric pairs and `isNull a` as `(a, .lit .null)`. Reusable by join rules. -/
def Pred.impliedEqs (p : Pred) : List (Expr × Expr) :=
  p.conjuncts.flatMap fun
    | .eq a b | .notDistinct a b => [(a, b), (b, a)]
    | .isNull a => [(a, .lit .null), (.lit .null, a)]
    | _ => []

theorem Pred.impliedEqs_sound (p : Pred) (r : Row) (a b : Expr)
    (hmem : (a, b) ∈ p.impliedEqs) (ht : test p r = true) :
    a.eval r = b.eval r := by
  rw [← Pred.test_conjuncts] at ht
  simp only [impliedEqs, List.mem_flatMap] at hmem
  obtain ⟨c, hc_mem, hc_pair⟩ := hmem
  have hct : test c r = true := List.all_eq_true.mp ht c hc_mem
  cases c with
  | eq x y =>
    have hxy : x.eval r = y.eval r := by
      have : (Pred.eq x y).eval r = some true := by
        cases hv : (Pred.eq x y).eval r with
        | none => simp [test, hv, Truth.accept] at hct
        | some v => cases v <;> simp [test, hv, Truth.accept] at hct ⊢
      exact ((Pred.eq_spec r x y).mp this).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc_pair
    rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  | notDistinct x y =>
    have hxy : x.eval r = y.eval r := by
      simp [test, eval, Truth.accept] at hct
      exact hct
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc_pair
    rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  | isNull x =>
    have hxn : x.eval r = .null := by
      simp [test, eval, Truth.accept] at hct
      exact hct
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc_pair
    rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxn
    · exact hxn.symm
  | _ => simp at hc_pair

end SummonDB
