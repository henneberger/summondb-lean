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

/-! ## Transitive Inequality Inference

Derives implied column-vs-literal bounds from chains of strict (`>`) and non-strict (`≥`)
inequalities across top-level conjuncts (e.g., `a < b ∧ b < c ∧ c < lit ⇒ a < lit ∧ b < lit`).
-/

/-- An ordered inequality edge `lhs ≻ rhs`: strict (`strict = true` means `lhs > rhs`)
    or non-strict (`strict = false` means `¬(rhs > lhs)`, i.e. `lhs ≥ rhs`). -/
private structure IneqEdge where
  lhs : Expr
  rhs : Expr
  strict : Bool
  deriving DecidableEq

private def IneqEdge.toPred (e : IneqEdge) : Pred :=
  if e.strict then .gt e.lhs e.rhs else .neg (.gt e.rhs e.lhs)

private def IneqEdge.holds (e : IneqEdge) (r : Row) : Prop :=
  if e.strict then (e.lhs.eval r).sqlGt (e.rhs.eval r) = some true
  else (e.rhs.eval r).sqlGt (e.lhs.eval r) = some false

private theorem IneqEdge.holds_iff_test (e : IneqEdge) (r : Row) :
    e.holds r ↔ test e.toPred r = true := by
  cases hs : e.strict with
  | true =>
    simp [IneqEdge.holds, IneqEdge.toPred, hs, testTrue_iff, Pred.eval]
  | false =>
    simp [IneqEdge.holds, IneqEdge.toPred, hs, testTrue_iff, Pred.eval]
    cases (e.rhs.eval r).sqlGt (e.lhs.eval r) with
    | none => simp [Truth.neg]
    | some b => cases b <;> simp [Truth.neg]

private def IneqEdge.compose (e1 e2 : IneqEdge) : Option IneqEdge :=
  if e1.rhs == e2.lhs && e1.lhs != e2.rhs then
    some ⟨e1.lhs, e2.rhs, e1.strict || e2.strict⟩
  else
    none

private theorem IneqEdge.compose_sound {e1 e2 e3 : IneqEdge} {r : Row}
    (hc : e1.compose e2 = some e3) (h1 : e1.holds r) (h2 : e2.holds r) :
    e3.holds r := by
  unfold IneqEdge.compose at hc
  split at hc
  · next hcond =>
    cases hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    have hmid : e1.rhs = e2.lhs := hcond.1
    cases hs1 : e1.strict <;> cases hs2 : e2.strict
    · simp only [IneqEdge.holds, hs1, hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [hmid] at h1
      exact Cell.sqlGe_trans h1 h2
    · simp only [IneqEdge.holds, hs1, hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [hmid] at h1
      exact Cell.sqlGe_trans_gt h1 h2
    · simp only [IneqEdge.holds, hs1, hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [hmid] at h1
      exact Cell.gt_trans_sqlGe h1 h2
    · simp only [IneqEdge.holds, hs1, hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [hmid] at h1
      exact Cell.sqlGt_trans h1 h2
  · cases hc

private def ineqEdgesOf : List Pred → List IneqEdge
  | [] => []
  | .gt a b :: rest => ⟨a, b, true⟩ :: ineqEdgesOf rest
  | .neg (.gt b a) :: rest => ⟨a, b, false⟩ :: ineqEdgesOf rest
  | _ :: rest => ineqEdgesOf rest

private theorem ineqEdgesOf_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true) :
    ∀ e ∈ ineqEdgesOf cs, e.holds r := by
  induction cs with
  | nil =>
    intro _ h; cases h
  | cons c rest ih =>
    have hr := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    have hc := hcs c (List.mem_cons_self ..)
    cases c with
    | gt a b =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact (IneqEdge.holds_iff_test _ r).mpr hc
      · exact hr e hmem
    | neg q =>
      cases q with
      | gt b a =>
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact (IneqEdge.holds_iff_test _ r).mpr hc
        · exact hr e hmem
      | _ => exact hr
    | _ => exact hr

private def stepIneqClosure (edges : List IneqEdge) : List IneqEdge :=
  let extra := edges.flatMap fun e1 =>
    edges.filterMap fun e2 =>
      match e1.compose e2 with
      | some e3 => if edges.contains e3 then none else some e3
      | none => none
  edges ++ extra.eraseDups

private def closeIneq : Nat → List IneqEdge → List IneqEdge
  | 0, edges => edges
  | n + 1, edges =>
    let next := stepIneqClosure edges
    if next.length == edges.length then edges else closeIneq n next

private theorem mem_of_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs acc : List α) {x : α}, x ∈ List.eraseDups.loop xs acc → x ∈ xs ∨ x ∈ acc
  | [], acc, _, hx => Or.inr (List.mem_reverse.mp hx)
  | a :: xs, acc, x, hx => by
    unfold List.eraseDups.loop at hx
    split at hx
    · rcases mem_of_eraseDups_loop xs acc hx with h | h
      · exact Or.inl (List.mem_cons_of_mem a h)
      · exact Or.inr h
    · rcases mem_of_eraseDups_loop xs (a :: acc) hx with h | h
      · exact Or.inl (List.mem_cons_of_mem a h)
      · rcases List.mem_cons.mp h with rfl | hacc
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr hacc

private theorem mem_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {x : α}, x ∈ xs.eraseDups → x ∈ xs := by
  intro xs x hx
  unfold List.eraseDups at hx
  rcases mem_of_eraseDups_loop xs [] hx with h | h
  · exact h
  · cases h

private theorem stepIneqClosure_sound (edges : List IneqEdge) (r : Row)
    (he : ∀ e ∈ edges, e.holds r) :
    ∀ e ∈ stepIneqClosure edges, e.holds r := by
  intro e hm
  simp only [stepIneqClosure, List.mem_append] at hm
  rcases hm with h | h
  · exact he e h
  · have h' := mem_of_eraseDups h
    simp only [List.mem_flatMap, List.mem_filterMap] at h'
    rcases h' with ⟨e1, h1, e2, h2, hs⟩
    cases hc : e1.compose e2 with
    | none => simp [hc] at hs
    | some e3 =>
      simp only [hc] at hs
      split at hs
      · cases hs
      · cases hs
        exact IneqEdge.compose_sound hc (he e1 h1) (he e2 h2)

private theorem closeIneq_sound (r : Row) :
    ∀ (n : Nat) (edges : List IneqEdge),
      (∀ e ∈ edges, e.holds r) →
      ∀ e ∈ closeIneq n edges, e.holds r
  | 0, _, he => he
  | n + 1, edges, he => by
    unfold closeIneq
    dsimp only
    split
    · exact he
    · exact closeIneq_sound r n _ (stepIneqClosure_sound edges r he)

private def isColLitBound (e : IneqEdge) : Bool :=
  match e.lhs, e.rhs with
  | .col _, .lit _ => true
  | .lit _, .col _ => true
  | _, _ => false

/-- Derive implied column-vs-literal inequality bounds from transitive chains of strict (`>`)
    and non-strict (`≥`) inequalities in `p.conjuncts` (excluding bounds already present). -/
def Pred.deriveTransitiveBounds (p : Pred) (fuel : Nat := 4) : List Pred :=
  let cs := p.conjuncts
  let init := ineqEdgesOf cs
  let closed := closeIneq fuel init
  let derived := closed.filter fun e => isColLitBound e && !init.contains e
  (derived.map IneqEdge.toPred).eraseDups

theorem Pred.deriveTransitiveBounds_sound (p : Pred) (fuel : Nat) (r : Row)
    (hp : test p r = true) :
    ∀ q ∈ p.deriveTransitiveBounds fuel, test q r = true := by
  have hcs : ∀ c ∈ p.conjuncts, test c r = true := by
    rw [← Pred.test_conjuncts] at hp
    exact fun c hc => List.all_eq_true.mp hp c hc
  have hinit := ineqEdgesOf_sound p.conjuncts r hcs
  have hclosed := closeIneq_sound r fuel (ineqEdgesOf p.conjuncts) hinit
  intro q hq
  unfold deriveTransitiveBounds at hq
  dsimp only at hq
  have hq' := mem_of_eraseDups hq
  rcases List.mem_map.mp hq' with ⟨e, he, rfl⟩
  exact (IneqEdge.holds_iff_test e r).mp (hclosed e (List.mem_filter.mp he).1)

/-- Conjoin any newly derived transitive column-vs-literal bounds onto `p`,
    preserving exact filter acceptance on every row. -/
def Pred.addTransitiveBounds (p : Pred) (fuel : Nat := 4) : Pred :=
  (p.deriveTransitiveBounds fuel).foldr Pred.and p

theorem Pred.addTransitiveBounds_test (p : Pred) (fuel : Nat) (r : Row) :
    test (p.addTransitiveBounds fuel) r = test p r := by
  unfold addTransitiveBounds
  have hsound := Pred.deriveTransitiveBounds_sound p fuel r
  generalize p.deriveTransitiveBounds fuel = qs at hsound ⊢
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldr_cons, test_and]
    rw [ih (fun hp x hx => hsound hp x (List.mem_cons_of_mem q hx))]
    cases hp : test p r with
    | false => simp
    | true => simp [hsound hp q (List.mem_cons_self ..)]

/-- Transitive filter-context implication check: falls back to `Pred.implies` after
    augmenting the premise with derived transitive column-vs-literal bounds. -/
def Pred.transitiveImplies (p q : Pred) (fuel : Nat := 4) : Bool :=
  (p.addTransitiveBounds fuel).implies q

theorem Pred.transitiveImplies_sound (p q : Pred) (fuel : Nat) (r : Row)
    (hi : p.transitiveImplies q fuel = true) (hp : test p r = true) :
    test q r = true := by
  apply Pred.implies_sound (p.addTransitiveBounds fuel) q r hi
  rwa [Pred.addTransitiveBounds_test]

end SummonDB
