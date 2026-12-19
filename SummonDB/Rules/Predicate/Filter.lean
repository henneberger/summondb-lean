import SummonDB.Rules.Predicate.Boolean

namespace SummonDB

/-! ## Level 2: Filter-Context (`Truth.accept`) Normalization, Propagation & Contradiction Collapse -/

/-- Substitute every occurrence of column `i` with `rep` inside an expression. -/
def Expr.substCol (i : Nat) (rep : Expr) : Expr → Expr
  | .col j => if j == i then rep else .col j
  | .lit v => .lit v
  | .abs a => .abs (Expr.substCol i rep a)
  | .add a b => .add (Expr.substCol i rep a) (Expr.substCol i rep b)
  | .mul a b => .mul (Expr.substCol i rep a) (Expr.substCol i rep b)

theorem Expr.substCol_eval (i : Nat) (rep : Expr) (r : Row)
    (h : rep.eval r = Row.atCol r i) (e : Expr) :
    (Expr.substCol i rep e).eval r = e.eval r := by
  induction e with
  | col j =>
    dsimp only [substCol]
    split
    · next hj =>
      have heq : j = i := eq_of_beq hj
      subst heq
      exact h
    · rfl
  | lit _ => rfl
  | abs a ih => simp [substCol, eval, ih]
  | add a b iha ihb => simp [substCol, eval, iha, ihb]
  | mul a b iha ihb => simp [substCol, eval, iha, ihb]

/-- Extract a sound column substitution `(i, rep)` guaranteed whenever `test c r = true`. -/
def Pred.colReplacement? : Pred → Option (Nat × Expr)
  | .eq (.col i) (.lit v) => if v == .null then none else some (i, .lit v)
  | .eq (.lit v) (.col i) => if v == .null then none else some (i, .lit v)
  | .notDistinct (.col i) (.lit v) => some (i, .lit v)
  | .notDistinct (.lit v) (.col i) => some (i, .lit v)
  | .isNull (.col i) => some (i, .lit .null)
  | .eq (.col i) (.col j) =>
      if i < j then some (j, .col i)
      else if j < i then some (i, .col j)
      else none
  | .notDistinct (.col i) (.col j) =>
      if i < j then some (j, .col i)
      else if j < i then some (i, .col j)
      else none
  | _ => none

theorem Pred.colReplacement?_sound (c : Pred) (i : Nat) (rep : Expr) (r : Row)
    (h : c.colReplacement? = some (i, rep)) (ht : test c r = true) :
    rep.eval r = Row.atCol r i := by
  have ht' : c.eval r = some true := by
    unfold test Truth.accept at ht
    cases hc : c.eval r with
    | none => simp [hc] at ht
    | some b => cases b <;> simp [hc] at ht ⊢
  cases c with
  | eq a b =>
    have heq := ((Pred.eq_spec r a b).mp ht').2
    cases a <;> cases b <;> simp only [colReplacement?] at h <;> try contradiction
    · split at h
      · contradiction
      · cases h; exact heq
    · split at h
      · contradiction
      · cases h; exact heq.symm
    · split at h
      · cases h; exact heq
      · split at h
        · cases h; exact heq.symm
        · contradiction
  | notDistinct a b =>
    have heq : a.eval r = b.eval r := by simpa [eval] using ht'
    cases a <;> cases b <;> simp only [colReplacement?] at h <;> try contradiction
    · cases h; exact heq
    · cases h; exact heq.symm
    · split at h
      · cases h; exact heq
      · split at h
        · cases h; exact heq.symm
        · contradiction
  | isNull a =>
    have heq : a.eval r = .null := by simpa [eval] using ht'
    cases a <;> simp only [colReplacement?] at h <;> try contradiction
    cases h; exact heq.symm
  | _ => simp [colReplacement?] at h

/-- Propagate constant, NULL, and column-equivalence bindings across all sibling conjuncts
without substituting a binding into itself. -/
def Pred.propagateAround : List Pred → List Pred → List Pred
  | pref, [] => pref.reverse
  | pref, c :: suff =>
    match c.colReplacement? with
    | some (i, rep) =>
      let sub := fun q : Pred => DAG.scalarReduction.visit (q.mapExpr (Expr.substCol i rep))
      propagateAround (c :: pref.map sub) (suff.map sub)
    | none => propagateAround (c :: pref) suff
termination_by _ suff => suff.length

theorem Pred.propagateAround_test (pref suff : List Pred) (r : Row) :
    (Pred.propagateAround pref suff).all (fun q => test q r) =
      (pref.all (fun q => test q r) && suff.all (fun q => test q r)) := by
  induction hn : suff.length generalizing pref suff with
  | zero =>
    have hnil : suff = [] := List.eq_nil_of_length_eq_zero hn
    subst hnil
    simp [propagateAround, List.all_reverse]
  | succ k ih =>
    cases suff with
    | nil => simp at hn
    | cons c suff' =>
      have hlen : suff'.length = k := Nat.succ.inj hn
      rw [propagateAround]
      cases hrep : c.colReplacement? with
      | none =>
        rw [ih (c :: pref) suff' hlen]
        simp only [List.all_cons]
        cases test c r <;> cases pref.all (fun q => test q r) <;> rfl
      | some pair =>
        rcases pair with ⟨i, rep⟩
        rw [ih _ _ (by simp [hlen])]
        simp only [List.all_cons]
        cases htc : test c r with
        | false =>
          simp
        | true =>
          have heq := Pred.colReplacement?_sound c i rep r hrep htc
          have hsub : ∀ q : Pred,
              test (DAG.scalarReduction.visit (q.mapExpr (Expr.substCol i rep))) r = test q r := by
            intro q
            rw [DAG.scalarReduction.test_sound]
            unfold test
            rw [Pred.map_eval _ r r (Expr.substCol_eval i rep r heq)]
          have hmap : ∀ xs : List Pred,
              (xs.map fun q => DAG.scalarReduction.visit (q.mapExpr (Expr.substCol i rep))).all
                (fun q => test q r) = xs.all (fun q => test q r) := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ihx => simp [hsub, ihx]
          simp [hmap]

/-- Rewrite self-equality `a = a` to `¬ isNull a` in filter (`Truth.accept`) context. -/
def Pred.selfEqToNotNull : Pred → Pred
  | .eq a b => if a == b then .neg (.isNull a) else .eq a b
  | p => p

theorem Pred.selfEqToNotNull_test (p : Pred) (r : Row) :
    test p.selfEqToNotNull r = test p r := by
  cases p with
  | eq a b =>
    dsimp only [selfEqToNotNull]
    split
    · next hab =>
      have heq : a = b := eq_of_beq hab
      subst heq
      by_cases hnull : a.eval r = .null <;>
        simp [test, eval, Cell.sqlEq, Truth.neg, Truth.accept, hnull]
    · rfl
  | _ => rfl

/-- Remove conjuncts that are `.const true` or implied by any sibling conjunct. -/
def Pred.dropRedundant : List Pred → List Pred → List Pred
  | kept, [] => kept.reverse
  | kept, c :: rest =>
    if c == .const true || kept.any (·.conjunctImplies c) || rest.any (·.conjunctImplies c) then
      dropRedundant kept rest
    else
      dropRedundant (c :: kept) rest

theorem Pred.dropRedundant_test (kept rest : List Pred) (r : Row) :
    (Pred.dropRedundant kept rest).all (fun q => test q r) =
      (kept.all (fun q => test q r) && rest.all (fun q => test q r)) := by
  induction rest generalizing kept with
  | nil =>
    simp [dropRedundant, List.all_reverse]
  | cons c rest ih =>
    unfold dropRedundant
    split
    · next hdrop =>
      rw [ih]
      simp only [List.all_cons]
      cases hk : kept.all (fun q => test q r) with
      | false => simp
      | true =>
        cases hr : rest.all (fun q => test q r) with
        | false => simp
        | true =>
          have htc : test c r = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hdrop
            rcases hdrop with (rfl | ⟨k, hkm, hki⟩) | ⟨q, hqm, hqi⟩
            · rfl
            · exact Pred.conjunctImplies_sound k c r hki (List.all_eq_true.mp hk k hkm)
            · exact Pred.conjunctImplies_sound q c r hqi (List.all_eq_true.mp hr q hqm)
          simp [htc]
    · rw [ih]
      simp only [List.all_cons]
      cases test c r <;> cases kept.all (fun q => test q r) <;> rfl

private theorem all_flatMap_conjuncts (cs : List Pred) (r : Row) :
    (cs.flatMap Pred.conjuncts).all (fun q => test q r) = cs.all (fun q => test q r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [List.flatMap_cons, List.all_append, Pred.test_conjuncts, ih]

/-- Top-level filter-context normalizer: combines 3-valued scalar normalization,
bounded constant/NULL/equality propagation, contradiction collapse, self-equality
reduction, and implied conjunct removal. Preserves `test p` for every `Row`. -/
def Pred.normalizeFilter (p : Pred) : Pred :=
  let p1 := DAG.scalarReduction.visit p
  if p1.isContradiction then .const false
  else
    let cs1 := Pred.propagateAround [] p1.conjuncts
    let cs2 := (Pred.propagateAround [] (cs1.flatMap Pred.conjuncts)).flatMap Pred.conjuncts
    let p2 := Pred.ofConjuncts cs2
    if p2.isContradiction then .const false
    else
      let cs3 := cs2.map Pred.selfEqToNotNull
      let cs4 := Pred.dropRedundant [] cs3
      let p3 := DAG.scalarReduction.visit (Pred.ofConjuncts cs4)
      if p3.isContradiction then .const false else p3

theorem Pred.normalizeFilter_test (p : Pred) (r : Row) :
    test p.normalizeFilter r = test p r := by
  dsimp only [normalizeFilter]
  have hp1 : test (DAG.scalarReduction.visit p) r = test p r := by
    rw [DAG.scalarReduction.test_sound]
  split
  · next hc =>
    rw [← hp1, Pred.isContradiction_sound _ r hc]
    rfl
  · have hcs1 : (Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).all
        (fun q => test q r) = test p r := by
      rw [Pred.propagateAround_test, List.all_nil, Bool.true_and, Pred.test_conjuncts, hp1]
    have hcs2 : ((Pred.propagateAround []
        ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
        Pred.conjuncts).all (fun q => test q r) = test p r := by
      rw [all_flatMap_conjuncts, Pred.propagateAround_test, List.all_nil, Bool.true_and,
          all_flatMap_conjuncts, hcs1]
    have hp2 : test (Pred.ofConjuncts ((Pred.propagateAround []
        ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
        Pred.conjuncts)) r = test p r := by
      rw [Pred.test_ofConjuncts, hcs2]
    split
    · next hc2 =>
      rw [← hp2, Pred.isContradiction_sound _ r hc2]
      rfl
    · have hcs3 : (((Pred.propagateAround []
          ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
          Pred.conjuncts).map Pred.selfEqToNotNull).all (fun q => test q r) = test p r := by
        rw [← hcs2]
        generalize ((Pred.propagateAround []
          ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
          Pred.conjuncts) = xs
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [Pred.selfEqToNotNull_test, ih]
      have hp3 : test (DAG.scalarReduction.visit (Pred.ofConjuncts (Pred.dropRedundant []
          (((Pred.propagateAround []
            ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
            Pred.conjuncts).map Pred.selfEqToNotNull)))) r = test p r := by
        rw [DAG.scalarReduction.test_sound, Pred.test_ofConjuncts, Pred.dropRedundant_test,
            List.all_nil, Bool.true_and, hcs3]
      split
      · next hc3 =>
        rw [← hp3, Pred.isContradiction_sound _ r hc3]
        rfl
      · exact hp3

end SummonDB
