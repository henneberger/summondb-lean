import SummonDB.Metadata.Properties
import SummonDB.Rewrite.Expansion
import SummonDB.Rules.Expression.Simplify
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Substitution
import SummonDB.Rules.Predicate.Implication

namespace SummonDB.Rules.Graph.Reachability
open SummonDB.DAG

/-! ## Cell Order Properties -/

private theorem cell_compare?_self_ne_gt (x : Cell) : x.compare? x ≠ some .gt := by
  cases x with
  | scalar a =>
    cases a with
    | null => simp [Cell.compare?]
    | num q => simp [Cell.compare?]
    | text s =>
      simp only [Cell.compare?, ne_eq, Option.some.injEq]
      have h : compare s s = .eq := Std.ReflOrd.compare_self
      rw [h]; decide
    | bool b => cases b <;> decide
    | date d | timestamp d | interval d =>
      simp only [Cell.compare?, ne_eq, Option.some.injEq]
      have h : compare d d = .eq := Std.ReflOrd.compare_self
      rw [h]; decide
    | binary bs =>
      simp only [Cell.compare?, ne_eq, Option.some.injEq]
      have h : compare bs bs = .eq := Std.ReflOrd.compare_self
      rw [h]; decide
  | array _ | record _ | map _ => simp [Cell.compare?]

private theorem cell_compare?_gt_asym (x y : Cell) (h : x.compare? y = some .gt) :
    y.compare? x ≠ some .gt := by
  cases x with
  | scalar a =>
    cases y with
    | scalar b =>
      cases a <;> cases b <;> simp only [Cell.compare?] at h ⊢
      all_goals try exact absurd h (by decide)
      · -- num
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        split at h
        · cases h
        · next h1 =>
          split at h
          · cases h
          · next h2 =>
            have hqp : q < p := (lt_trichotomy p q).resolve_left h1 |>.resolve_left h2
            simp [hqp]
      · -- bool
        rename_i p q
        cases p <;> cases q <;> simp_all [compare]
      · -- text
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := Std.OrientedOrd.eq_swap
        rw [hswap, h]; decide
      · -- binary
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := Std.OrientedOrd.eq_swap
        rw [hswap, h]; decide
      · -- date
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := Std.OrientedOrd.eq_swap
        rw [hswap, h]; decide
      · -- timestamp
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := Std.OrientedOrd.eq_swap
        rw [hswap, h]; decide
      · -- interval
        rename_i p q
        simp only [Option.some.injEq, ne_eq] at h ⊢
        have hswap : compare q p = (compare p q).swap := Std.OrientedOrd.eq_swap
        rw [hswap, h]; decide
    | array _ | record _ | map _ => simp [Cell.compare?] at h
  | array _ | record _ | map _ => simp [Cell.compare?] at h

/-! ## Certified Unsatisfiability Analysis for Graph Edge Predicates -/

private def eqPairsOf (cs : List Pred) : List (Expr × Expr) :=
  cs.flatMap fun
    | .eq a b | .notDistinct a b => [(a, b), (b, a)]
    | _ => []

private def seedBindings (cs : List Pred) : List (Expr × Cell) :=
  cs.flatMap fun
    | .eq e (.lit v) | .eq (.lit v) e
    | .notDistinct e (.lit v) | .notDistinct (.lit v) e => [(e, v), (.lit v, v)]
    | .isNull e => [(e, .null)]
    | _ => []

private def stepBindings (pairs : List (Expr × Expr)) (known : List (Expr × Cell)) :
    List (Expr × Cell) :=
  let extra := pairs.flatMap fun (a, b) =>
    known.filterMap fun (e, v) =>
      if e == a && !(known.any fun (e', v') => e' == b && v' == v) then some (b, v) else none
  known ++ extra

private def propagateBindings (pairs : List (Expr × Expr)) :
    Nat → List (Expr × Cell) → List (Expr × Cell)
  | 0, known => known
  | n + 1, known =>
    let next := stepBindings pairs known
    if next.length == known.length then known else propagateBindings pairs n next

private theorem eqPairsOf_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true) :
    ∀ p ∈ eqPairsOf cs, p.1.eval r = p.2.eval r := by
  intro p hp
  simp only [eqPairsOf, List.mem_flatMap] at hp
  rcases hp with ⟨c, hc, hpc⟩
  have htr := hcs c hc
  cases c with
  | eq a b =>
    have heq : a.eval r ≠ .null ∧ a.eval r = b.eval r :=
      (Pred.eq_spec r a b).mp (by
        cases he : (Pred.eq a b).eval r with
        | none => simp [test, Truth.accept, he] at htr
        | some bv => cases bv <;> simp [test, Truth.accept, he] at htr; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl
    · exact heq.2
    · exact heq.2.symm
  | notDistinct a b =>
    have heq : a.eval r = b.eval r := by
      simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at htr
      exact htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl
    · exact heq
    · exact heq.symm
  | _ => simp at hpc

private theorem seedBindings_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true) :
    ∀ kv ∈ seedBindings cs, kv.1.eval r = kv.2 := by
  intro kv hkv
  simp only [seedBindings, List.mem_flatMap] at hkv
  rcases hkv with ⟨c, hc, hmem⟩
  have htr := hcs c hc
  cases c with
  | eq a b =>
    have heq : a.eval r ≠ .null ∧ a.eval r = b.eval r :=
      (Pred.eq_spec r a b).mp (by
        cases he : (Pred.eq a b).eval r with
        | none => simp [test, Truth.accept, he] at htr
        | some bv => cases bv <;> simp [test, Truth.accept, he] at htr; rfl)
    cases a <;> cases b <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    all_goals rcases hmem with rfl | rfl <;> first | exact heq.2 | exact heq.2.symm | rfl
  | notDistinct a b =>
    have heq : a.eval r = b.eval r := by
      simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at htr
      exact htr
    cases a <;> cases b <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    all_goals rcases hmem with rfl | rfl <;> first | exact heq | exact heq.symm | rfl
  | isNull a =>
    have hnull : a.eval r = .null := by
      simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at htr
      exact htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    exact hnull
  | _ => simp at hmem

private theorem stepBindings_sound (pairs : List (Expr × Expr)) (known : List (Expr × Cell))
    (r : Row)
    (hpairs : ∀ p ∈ pairs, p.1.eval r = p.2.eval r)
    (hknown : ∀ kv ∈ known, kv.1.eval r = kv.2) :
    ∀ kv ∈ stepBindings pairs known, kv.1.eval r = kv.2 := by
  intro kv hkv
  simp only [stepBindings, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hkv
  rcases hkv with h | ⟨⟨a, b⟩, hab, ⟨e, v⟩, hev, hsome⟩
  · exact hknown kv h
  · split at hsome
    · next hcond =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have he : e.eval r = v := hknown (e, v) hev
      have hpe : a.eval r = b.eval r := hpairs (a, b) hab
      rw [← hpe, ← hcond.1, he]
    · cases hsome

private theorem propagateBindings_sound (pairs : List (Expr × Expr)) (r : Row)
    (hpairs : ∀ p ∈ pairs, p.1.eval r = p.2.eval r) :
    ∀ (n : Nat) (known : List (Expr × Cell)),
      (∀ kv ∈ known, kv.1.eval r = kv.2) →
      ∀ kv ∈ propagateBindings pairs n known, kv.1.eval r = kv.2
  | 0, _, hknown => hknown
  | n + 1, known, hknown => by
    unfold propagateBindings
    dsimp only
    split
    · exact hknown
    · exact propagateBindings_sound pairs r hpairs n _
        (stepBindings_sound pairs known r hpairs hknown)

private def isNullConstrained (e : Expr) (cs : List Pred) : Bool :=
  cs.any fun
    | .eq a b => a == e || b == e
    | .gt a b => a == e || b == e
    | _ => false

private def knownContradiction (cs : List Pred) (known : List (Expr × Cell)) : Bool :=
  known.any (fun (e1, v1) => known.any fun (e2, v2) => e1 == e2 && v1 != v2) ||
  known.any (fun (e, v) => v == .null && isNullConstrained e cs) ||
  cs.any fun c => match c with
    | .gt a b => known.any fun (ea, va) =>
        ea == a && known.any fun (eb, vb) => eb == b && va.sqlGt vb != some true
    | .neg (.eq a b) => known.any fun (ea, va) =>
        ea == a && va != .null && known.any fun (eb, vb) => eb == b && va == vb
    | .neg (.notDistinct a b) => known.any fun (ea, va) =>
        ea == a && known.any fun (eb, vb) => eb == b && va == vb
    | .neg (.isNull e) => known.any fun (e', v) => e' == e && v == .null
    | _ => false

private theorem knownContradiction_sound (cs : List Pred) (known : List (Expr × Cell)) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true)
    (hknown : ∀ kv ∈ known, kv.1.eval r = kv.2)
    (hcontra : knownContradiction cs known = true) : False := by
  unfold knownContradiction at hcontra
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcontra
  rcases hcontra with (⟨⟨e1, v1⟩, h1, ⟨e2, v2⟩, h2, heq, hne⟩ | ⟨⟨e, v⟩, h1, hv, hnc⟩) | ⟨c, hc, href⟩
  · have hv1 := hknown (e1, v1) h1
    have hv2 := hknown (e2, v2) h2
    subst heq
    exact hne (hv1.symm.trans hv2)
  · subst hv
    have he : e.eval r = .null := hknown (e, .null) h1
    simp only [isNullConstrained, List.any_eq_true] at hnc
    rcases hnc with ⟨c, hc, hmatch⟩
    have htr := hcs c hc
    cases c with
    | eq a b =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
      have hspec : a.eval r ≠ .null ∧ a.eval r = b.eval r :=
        (Pred.eq_spec r a b).mp (by
          cases hv' : (Pred.eq a b).eval r with
          | none => simp [test, Truth.accept, hv'] at htr
          | some bv => cases bv <;> simp [test, Truth.accept, hv'] at htr; rfl)
      rcases hmatch with rfl | rfl
      · exact hspec.1 he
      · exact hspec.1 (hspec.2.trans he)
    | gt a b =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
      have hspec : (a.eval r).compare? (b.eval r) = some .gt :=
        (Pred.gt_spec r a b).mp (by
          cases hv' : (Pred.gt a b).eval r with
          | none => simp [test, Truth.accept, hv'] at htr
          | some bv => cases bv <;> simp [test, Truth.accept, hv'] at htr; rfl)
      rcases hmatch with rfl | rfl
      · rw [he] at hspec; cases b.eval r <;> simp [Cell.compare?, Cell.null] at hspec
      · rw [he] at hspec; cases a.eval r with
        | scalar s => cases s <;> simp [Cell.compare?, Cell.null] at hspec
        | array _ | record _ | map _ => simp [Cell.compare?, Cell.null] at hspec
    | _ => simp at hmatch
  · have htr := hcs c hc
    cases c with
    | gt a b =>
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at href
      rcases href with ⟨⟨ea, va⟩, ha, rfl, ⟨eb, vb⟩, hb, rfl, hne⟩
      have hva := hknown (ea, va) ha
      have hvb := hknown (eb, vb) hb
      have hgt : (Pred.gt ea eb).eval r = some true := by
        cases hv' : (Pred.gt ea eb).eval r with
        | none => simp [test, Truth.accept, hv'] at htr
        | some bv => cases bv <;> simp [test, Truth.accept, hv'] at htr; rfl
      simp only [Pred.eval, hva, hvb] at hgt
      exact hne hgt
    | neg p =>
      cases p with
      | eq a b =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at href
        rcases href with ⟨⟨ea, va⟩, ha, ⟨rfl, hnn⟩, ⟨eb, vb⟩, hb, rfl, rfl⟩
        have hva := hknown (ea, va) ha
        have hvb := hknown (eb, va) hb
        have hneg : (Pred.neg (.eq ea eb)).eval r = some true := by
          cases hv' : (Pred.neg (.eq ea eb)).eval r with
          | none => simp [test, Truth.accept, hv'] at htr
          | some bv => cases bv <;> simp [test, Truth.accept, hv'] at htr; rfl
        have hfalse : (Pred.eq ea eb).eval r = some false := (Pred.neg_spec r _).mp hneg
        simp [Pred.eval, Cell.sqlEq, hva, hvb, hnn] at hfalse
      | notDistinct a b =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at href
        rcases href with ⟨⟨ea, va⟩, ha, rfl, ⟨eb, vb⟩, hb, rfl, rfl⟩
        have hva := hknown (ea, va) ha
        have hvb := hknown (eb, va) hb
        simp [test, Pred.eval, Truth.neg, Truth.accept, hva, hvb] at htr
      | isNull e =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at href
        rcases href with ⟨⟨e', v⟩, he', rfl, rfl⟩
        have hv := hknown (e', .null) he'
        simp [test, Pred.eval, Truth.neg, Truth.accept, hv] at htr
      | _ => simp at href
    | _ => simp at href

private def pairwiseContradiction (cs : List Pred) : Bool :=
  cs.any fun c => match c with
    | .neg p => cs.contains p
    | .gt a b =>
      cs.contains (.gt b a) || cs.contains (.eq a b) || cs.contains (.eq b a) ||
        cs.contains (.notDistinct a b) || cs.contains (.notDistinct b a)
    | _ => false

private theorem pairwiseContradiction_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true)
    (hpair : pairwiseContradiction cs = true) : False := by
  unfold pairwiseContradiction at hpair
  rcases List.any_eq_true.mp hpair with ⟨c, hc, hmatch⟩
  have htr := hcs c hc
  cases c with
  | neg p =>
    have hp : p ∈ cs := List.contains_iff_mem.mp hmatch
    have htp := hcs p hp
    have hpe : p.eval r = some true := by
      cases hv : p.eval r with
      | none => simp [test, Truth.accept, hv] at htp
      | some bv => cases bv <;> simp [test, Truth.accept, hv] at htp; rfl
    simp [test, Pred.eval, Truth.neg, Truth.accept, hpe] at htr
  | gt a b =>
    have hgt : (a.eval r).compare? (b.eval r) = some .gt :=
      (Pred.gt_spec r a b).mp (by
        cases hv : (Pred.gt a b).eval r with
        | none => simp [test, Truth.accept, hv] at htr
        | some bv => cases bv <;> simp [test, Truth.accept, hv] at htr; rfl)
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hmatch
    rcases hmatch with (((h1 | h2) | h3) | h4) | h5
    · have ht := hcs _ h1
      have hgt2 : (b.eval r).compare? (a.eval r) = some .gt :=
        (Pred.gt_spec r b a).mp (by
          cases hv : (Pred.gt b a).eval r with
          | none => simp [test, Truth.accept, hv] at ht
          | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl)
      exact cell_compare?_gt_asym _ _ hgt hgt2
    · have ht := hcs _ h2
      have heq : a.eval r = b.eval r := ((Pred.eq_spec r a b).mp (by
        cases hv : (Pred.eq a b).eval r with
        | none => simp [test, Truth.accept, hv] at ht
        | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl)).2
      rw [heq] at hgt
      exact cell_compare?_self_ne_gt _ hgt
    · have ht := hcs _ h3
      have heq : b.eval r = a.eval r := ((Pred.eq_spec r b a).mp (by
        cases hv : (Pred.eq b a).eval r with
        | none => simp [test, Truth.accept, hv] at ht
        | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl)).2
      rw [heq] at hgt
      exact cell_compare?_self_ne_gt _ hgt
    · have ht := hcs _ h4
      have heq : a.eval r = b.eval r := by
        simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at ht
        exact ht
      rw [heq] at hgt
      exact cell_compare?_self_ne_gt _ hgt
    · have ht := hcs _ h5
      have heq : b.eval r = a.eval r := by
        simp only [test, Pred.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at ht
        exact ht
      rw [heq] at hgt
      exact cell_compare?_self_ne_gt _ hgt
  | _ => simp at hmatch

private def atomUnsat : Pred → Bool
  | .const false => true
  | .unknown => true
  | .eq a b => a == .lit .null || b == .lit .null
  | .gt a b => a == .lit .null || b == .lit .null || a == b
  | .neg (.const true) => true
  | .neg (.notDistinct a b) => a == b
  | .neg (.isNull e) => e == .lit .null
  | .or a b => atomUnsat a && atomUnsat b
  | .and a b => atomUnsat a || atomUnsat b
  | _ => false

private theorem atomUnsat_sound : ∀ (p : Pred), atomUnsat p = true → ∀ r, test p r = false
  | .const false, _, _ => rfl
  | .unknown, _, _ => rfl
  | .eq a b, h, r => by
    simp only [atomUnsat, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · simp [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
    · simp [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
  | .gt a b, h, r => by
    simp only [atomUnsat, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl
    · cases b.eval r <;> simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
    · cases a.eval r with
      | scalar s => cases s <;> simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
      | array _ | record _ | map _ => simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
    · cases hv : (a.eval r).compare? (a.eval r) with
      | none => simp [test, Pred.eval, Cell.sqlGt, hv, Truth.accept]
      | some ord =>
        cases ord with
        | lt | eq => simp [test, Pred.eval, Cell.sqlGt, hv, Truth.accept]
        | gt => exact absurd hv (cell_compare?_self_ne_gt _)
  | .neg p, h, r => by
    cases p with
    | const b =>
      cases b
      · simp [atomUnsat] at h
      · rfl
    | notDistinct a b =>
      have hab : a = b := eq_of_beq h
      subst hab
      simp [test, Pred.eval, Truth.neg, Truth.accept]
    | isNull e =>
      have he : e = .lit .null := eq_of_beq h
      subst he
      rfl
    | _ => simp [atomUnsat] at h
  | .or a b, h, r => by
    simp only [atomUnsat, Bool.and_eq_true] at h
    have ha := atomUnsat_sound a h.1 r
    have hb := atomUnsat_sound b h.2 r
    cases hva : a.eval r <;> cases hvb : b.eval r <;>
      simp_all [test, Pred.eval, Truth.or, Truth.accept]
  | .and a b, h, r => by
    simp only [atomUnsat, Bool.or_eq_true] at h
    simp only [test_and]
    rcases h with ha | hb
    · rw [atomUnsat_sound a ha r]; rfl
    · rw [atomUnsat_sound b hb r, Bool.and_false]
  | .const true, h, _ => by simp [atomUnsat] at h
  | .isNull _, h, _ => by simp [atomUnsat] at h
  | .notDistinct _ _, h, _ => by simp [atomUnsat] at h

/-- Sound unsatisfiability check for relational edge and label predicates. -/
def predUnsatisfiable (p : Pred) : Bool :=
  let s := p.simplify
  let cs := Pred.conjuncts s
  let pairs := eqPairsOf cs
  let known := propagateBindings pairs pairs.length (seedBindings cs)
  cs.any atomUnsat || pairwiseContradiction cs || knownContradiction cs known

theorem predUnsatisfiable_sound (p : Pred) (h : predUnsatisfiable p = true) (r : Row) :
    test p r = false := by
  cases ht : test p r with
  | false => rfl
  | true =>
    exfalso
    have htr : test p.simplify r = true := by simpa [test, Pred.sound] using ht
    have hcs : ∀ c ∈ Pred.conjuncts p.simplify, test c r = true :=
      List.all_eq_true.mp ((Pred.test_conjuncts _ _).trans htr)
    unfold predUnsatisfiable at h
    simp only [Bool.or_eq_true] at h
    rcases h with (hatom | hpair) | hknown
    · rcases List.any_eq_true.mp hatom with ⟨c, hc, hu⟩
      have := atomUnsat_sound c hu r
      rw [hcs c hc] at this
      cases this
    · exact pairwiseContradiction_sound _ r hcs hpair
    · have hpairs := eqPairsOf_sound _ r hcs
      have hseed := seedBindings_sound _ r hcs
      have hprop := propagateBindings_sound _ r hpairs
        (eqPairsOf (Pred.conjuncts p.simplify)).length _ hseed
      exact knownContradiction_sound _ _ r hcs hprop hknown

end SummonDB.Rules.Graph.Reachability
