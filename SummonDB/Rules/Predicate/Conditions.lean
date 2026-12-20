import SummonDB.Rules.Predicate.Range
import SummonDB.Rules.Expression.Simplify

namespace SummonDB


private def eqPairsOf (cs : List Pred) : List (Expr × Expr) :=
  cs.flatMap fun
    | .eq a b | .notDistinct a b => [(a, b), (b, a)]
    | _ => []

private def seedBindings (cs : List Pred) : List (Expr × Cell) :=
  cs.flatMap fun c =>
    match c with
    | .isNull e => [(e, .null)]
    | _ => match c.eqLit? with
      | some (e, v) => [(e, v), (.lit v, v)]
      | none => []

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
    have heq := (Pred.eq_spec r a b).mp ((testTrue_iff _ r).mp htr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl
    · exact heq.2
    · exact heq.2.symm
  | notDistinct a b =>
    have heq : a.eval r = b.eval r := by simpa [Pred.eval] using (testTrue_iff _ r).mp htr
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
  split at hmem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [Pred.eval] using (testTrue_iff _ r).mp htr
  · split at hmem
    · next e v hql =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Pred.eqLit?_sound hql htr
      · rfl
    · simp at hmem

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
      have hspec := (Pred.eq_spec r a b).mp ((testTrue_iff _ r).mp htr)
      rcases hmatch with rfl | rfl
      · exact hspec.1 he
      · exact hspec.1 (hspec.2.trans he)
    | gt a b =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
      have hspec := (Pred.gt_spec r a b).mp ((testTrue_iff _ r).mp htr)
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
      have hgt := (testTrue_iff _ r).mp htr
      simp only [Pred.eval, hva, hvb] at hgt
      exact hne hgt
    | neg p =>
      cases p with
      | eq a b =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at href
        rcases href with ⟨⟨ea, va⟩, ha, ⟨rfl, hnn⟩, ⟨eb, vb⟩, hb, rfl, rfl⟩
        have hva := hknown (ea, va) ha
        have hvb := hknown (eb, va) hb
        have hfalse := (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp htr)
        simp [Pred.eval, Cell.sqlEq, hva, hvb, hnn] at hfalse
      | notDistinct a b =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at href
        rcases href with ⟨⟨ea, va⟩, ha, rfl, ⟨eb, vb⟩, hb, rfl, rfl⟩
        have hva := hknown (ea, va) ha
        have hvb := hknown (eb, va) hb
        have hfalse := (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp htr)
        simp [Pred.eval, hva, hvb] at hfalse
      | isNull e =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at href
        rcases href with ⟨⟨e', v⟩, he', rfl, rfl⟩
        have hv := hknown (e', .null) he'
        have hfalse := (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp htr)
        simp [Pred.eval, hv] at hfalse
      | _ => simp at href
    | _ => simp at href

def Pred.unsatisfiable (s : Pred) : Bool :=
  let cs := s.conjuncts
  let pairs := eqPairsOf cs
  let known := propagateBindings pairs pairs.length (seedBindings cs)
  s.isContradiction || knownContradiction cs known ||
    Pred.rangeContradiction cs || Pred.gtChainContradiction cs

theorem Pred.unsatisfiable_sound (s : Pred) (h : s.unsatisfiable = true) (r : Row) :
    test s r = false := by
  unfold unsatisfiable at h
  simp only [Bool.or_eq_true] at h
  by_contra hn
  have ht := Bool.eq_true_of_not_eq_false hn
  have hc := List.all_eq_true.mp ((test_conjuncts s r).trans ht)
  rcases h with ((h | h) | h) | h
  · exact hn (isContradiction_sound s r h)
  · exact knownContradiction_sound _ _ r hc (propagateBindings_sound _ r
      (eqPairsOf_sound _ r hc) _ _ (seedBindings_sound _ r hc)) h
  · exact Pred.rangeContradiction_sound _ r hc h
  · exact Pred.gtChainContradiction_sound _ _ r hc h

def predUnsatisfiable (p : Pred) := p.simplify.unsatisfiable

theorem predUnsatisfiable_sound (p : Pred) (h : predUnsatisfiable p = true) (r : Row) :
    test p r = false := by
  simpa only [test, Pred.sound] using Pred.unsatisfiable_sound p.simplify h r

end SummonDB
