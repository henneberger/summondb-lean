import SummonDB.Metadata.Properties.Keys

namespace SummonDB.DAG

/-!
# Certified Equality Classes and Functional Dependencies

Derives:
1. `EqClasses` (`List (Nat × Nat)`): column-index pairs `(a, b)` guaranteed equal on every row
   (`Row.atCol r a = Row.atCol r b`), together with a certified transitive/symmetric closure
   query `EqClasses.equiv`.
2. `FDSet` (`List FunctionalDep`): functional dependencies `lhs → rhs` guaranteed to hold across
   all rows of a node's output table, integrating supplied `TableConstraints.fds`, equality
   classes, constant-column predicates, projections, and aggregate keys.
-/

/-! ## Equality Classes -/

/-- Certified list of column-index pairs `(a, b)` where `Row.atCol r a = Row.atCol r b` for every row. -/
abbrev EqClasses := List (Nat × Nat)

def EqClasses.holds (eqs : EqClasses) (t : Table) : Prop :=
  ∀ p ∈ eqs, ∀ r ∈ t, Row.atCol r p.1 = Row.atCol r p.2

/-- Extract column-to-column equalities from a predicate (handles both `=` and `IS NOT DISTINCT FROM`). -/
def predEqPairs : Pred → EqClasses
  | .eq (.col a) (.col b) | .notDistinct (.col a) (.col b) =>
    if a == b then [] else if a < b then [(a, b)] else [(b, a)]
  | .and p q => (predEqPairs p ++ predEqPairs q).eraseDups
  | _ => []

/-- Bounded BFS/fixed-point reachability for reflexive-symmetric-transitive equality closure. -/
def EqClasses.expandOnce (eqs : EqClasses) (reached : List Nat) : List Nat :=
  let next := eqs.filterMap fun (a, b) =>
    if reached.contains a && !reached.contains b then some b
    else if reached.contains b && !reached.contains a then some a
    else none
  (reached ++ next).eraseDups

def EqClasses.closureGo (eqs : EqClasses) : Nat → List Nat → List Nat
  | 0, reached => reached
  | n + 1, reached => closureGo eqs n (expandOnce eqs reached)

/-- Computable test for whether `a` and `b` are provably equal in the reflexive-symmetric-transitive
closure of `eqs`. -/
def EqClasses.equiv (eqs : EqClasses) (a b : Nat) : Bool :=
  (closureGo eqs eqs.length [a]).contains b

/-- Project equality pairs through a projection list `es`, also discovering identical projected
expressions `(i, j)` where `es[i] = es[j]`. -/
def projectEqPairs (es : List Expr) (eqs : EqClasses) : EqClasses :=
  let indexed := es.zipIdx
  let fromEqs := eqs.filterMap fun (a, b) => do
    let a' ← findProjectedCol es a
    let b' ← findProjectedCol es b
    if a' == b' then none else some (if a' < b' then (a', b') else (b', a'))
  let fromDupExprs := indexed.flatMap fun (e1, i) =>
    indexed.filterMap fun (e2, j) =>
      if i < j && e1 == e2 then some (i, j) else none
  (fromEqs ++ fromDupExprs).eraseDups

/-- Single-node equality-class transfer, consuming certified input widths and equality classes. -/
def eqClassStep (getW : Nat → Option Nat) (getE : Nat → EqClasses) : Node → EqClasses
  | .filter p i => (getE i ++ predEqPairs p).eraseDups
  | .project es i => projectEqPairs es (getE i)
  | .calc p es i => projectEqPairs es ((getE i ++ predEqPairs p).eraseDups)
  | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
  | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => getE i
  | .join k p i j | .correlate k p _ i j => match k with
    | .semi | .anti => getE i
    | .inner =>
      let leftEqs := match getW i with
        | some wl => (getE i).filter fun (a, b) => a < wl && b < wl
        | none => []
      let rightEqs := match getW i with
        | some wl => (getE j).map fun (a, b) => (wl + a, wl + b)
        | none => []
      (leftEqs ++ rightEqs ++ predEqPairs p).eraseDups
    | .left _ =>
      match getW i with
      | some wl => (getE i).filter fun (a, b) => a < wl && b < wl
      | none => []
    | .right lw =>
      match getW i with
      | some wl => if wl == lw then (getE j).map fun (a, b) => (wl + a, wl + b) else []
      | none => []
    | .full _ _ => []
  | _ => []

/-! ## Equality-Class Soundness Proofs -/

private theorem eval_eq_true_of_test' {p : Pred} {r : Row} (h : test p r = true) :
    p.eval r = some true := by
  cases hp : p.eval r with
  | none => simp [test, Truth.accept, hp] at h
  | some b => cases b <;> simp [test, Truth.accept, hp] at h; rfl

theorem predEqPairs_sound (p : Pred) {r : Row} (hp : test p r = true) :
    ∀ pair ∈ predEqPairs p, Row.atCol r pair.1 = Row.atCol r pair.2 := by
  induction p with
  | eq e1 e2 =>
    have heq := ((Pred.eq_spec r e1 e2).mp (eval_eq_true_of_test' hp)).2
    cases e1 <;> cases e2 <;> intro pair hpair <;> simp only [predEqPairs] at hpair
    all_goals try cases hpair
    rename_i a b
    split at hpair
    · cases hpair
    · split at hpair
      · simp only [List.mem_singleton] at hpair; subst hpair; exact heq
      · simp only [List.mem_singleton] at hpair; subst hpair; exact heq.symm
  | notDistinct e1 e2 =>
    have hnd := eval_eq_true_of_test' hp
    simp only [Pred.eval, Option.some.injEq, decide_eq_true_eq] at hnd
    cases e1 <;> cases e2 <;> intro pair hpair <;> simp only [predEqPairs] at hpair
    all_goals try cases hpair
    rename_i a b
    split at hpair
    · cases hpair
    · split at hpair
      · simp only [List.mem_singleton] at hpair; subst hpair; exact hnd
      · simp only [List.mem_singleton] at hpair; subst hpair; exact hnd.symm
  | and a b iha ihb =>
    simp only [test_and, Bool.and_eq_true] at hp
    intro pair hpair
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hpair) with ha | hb
    · exact iha hp.1 pair ha
    · exact ihb hp.2 pair hb
  | _ => intro pair hpair; simp [predEqPairs] at hpair

theorem EqClasses.equiv_sound {eqs : EqClasses} {t : Table} (h : eqs.holds t)
    {a b : Nat} (heq : eqs.equiv a b = true) :
    ∀ r ∈ t, Row.atCol r a = Row.atCol r b := by
  intro r hr
  have hexpand : ∀ (xs : List Nat), (∀ c ∈ xs, Row.atCol r a = Row.atCol r c) →
      ∀ c ∈ expandOnce eqs xs, Row.atCol r a = Row.atCol r c := by
    intro xs hxs c hc
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hc) with h1 | h2
    · exact hxs c h1
    · rcases List.mem_filterMap.mp h2 with ⟨⟨u, v⟩, huv, hsome⟩
      by_cases hc1 : (xs.contains u && !xs.contains v) = true
      · simp only [hc1, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
        have hu : u ∈ xs := List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp hc1).1
        exact (hxs u hu).trans (h (u, v) huv r hr)
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hsome
        by_cases hc2 : (xs.contains v && !xs.contains u) = true
        · simp only [hc2, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
          have hv : v ∈ xs := List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp hc2).1
          exact (hxs v hv).trans (h (u, v) huv r hr).symm
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hsome; cases hsome
  have hgo : ∀ (n : Nat) (xs : List Nat), (∀ c ∈ xs, Row.atCol r a = Row.atCol r c) →
      ∀ c ∈ closureGo eqs n xs, Row.atCol r a = Row.atCol r c := by
    intro n
    induction n with
    | zero => intro xs hxs; exact hxs
    | succ n ih => intro xs hxs; exact ih _ (hexpand xs hxs)
  exact hgo eqs.length [a] (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; rfl) b
    (List.contains_iff_mem.mp heq)

theorem projectEqPairs_sound {es : List Expr} {eqs : EqClasses} {t : Table}
    (h : eqs.holds t) : (projectEqPairs es eqs).holds (t.map (SummonDB.project es)) := by
  intro pair hpair r hr
  rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
  rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hpair) with h1 | h2
  · rcases List.mem_filterMap.mp h1 with ⟨⟨a, b⟩, hab, hsome⟩
    simp only [Option.bind_eq_bind] at hsome
    cases ha' : findProjectedCol es a with
    | none => simp [ha'] at hsome
    | some i =>
      cases hb' : findProjectedCol es b with
      | none => simp [ha', hb'] at hsome
      | some j =>
        rw [ha', hb'] at hsome
        dsimp only [Option.bind] at hsome
        by_cases hij : (i == j) = true
        · simp [hij] at hsome
        · simp only [hij, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
          have hhi := findProjectedCol_sound ha' x
          have hhj := findProjectedCol_sound hb' x
          have hxy := h (a, b) hab x hx
          by_cases hlt : i < j
          · simp only [hlt, ↓reduceIte] at hsome; subst hsome
            exact hhi.trans (hxy.trans hhj.symm)
          · simp only [hlt, ↓reduceIte] at hsome; subst hsome
            exact hhj.trans (hxy.symm.trans hhi.symm)
  · rcases List.mem_flatMap.mp h2 with ⟨⟨e1, i⟩, hi, hfm⟩
    rcases List.mem_filterMap.mp hfm with ⟨⟨e2, j⟩, hj, hsome⟩
    by_cases hcond : (decide (i < j) && (e1 == e2)) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
      have he12 : e1 = e2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcond).2
      have hget1 : es[i]? = some e1 := by simpa using (mem_zipIdx_getElem es 0 hi).2
      have hget2 : es[j]? = some e2 := by simpa using (mem_zipIdx_getElem es 0 hj).2
      simp [Row.atCol, SummonDB.project, List.getElem?_map, hget1, hget2, he12]
    · simp [hcond] at hsome

private theorem atCol_append_left_eq {x y : Row} {c : Nat} (h : c < x.length) :
    Row.atCol (x ++ y) c = Row.atCol x c := by
  simp [Row.atCol, List.getElem?_append_left h]

private theorem atCol_append_right_eq {x y : Row} {c : Nat} :
    Row.atCol (x ++ y) (x.length + c) = Row.atCol y c := by
  simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem eqClassStep_sound (db : DB)
    (getW : Nat → Option Nat) (getE : Nat → EqClasses) (getT : Nat → Table)
    (hW : ∀ i w, getW i = some w → ∀ r ∈ getT i, r.length = w)
    (hE : ∀ i, (getE i).holds (getT i))
    (n : Node) :
    (eqClassStep getW getE n).holds (n.exec db getT) := by
  cases n with
  | filter p i =>
    intro pair hpair r hr
    rcases List.mem_filter.mp hr with ⟨hmem, hp⟩
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hpair) with he | hpe
    · exact hE i pair he r hmem
    · exact predEqPairs_sound p hp pair hpe
  | project es i => exact projectEqPairs_sound (hE i)
  | «calc» p es i =>
    refine projectEqPairs_sound (t := (getT i).filter (test p)) ?_
    intro pair hpair r hr
    rcases List.mem_filter.mp hr with ⟨hmem, hp⟩
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hpair) with he | hpe
    · exact hE i pair he r hmem
    · exact predEqPairs_sound p hp pair hpe
  | sort keys offset fetch i =>
    intro pair hpair r hr
    have h1 : r ∈ (orderRows keys (getT i)).drop offset := by
      cases fetch with
      | none => exact hr
      | some _ => exact List.mem_of_mem_take hr
    exact hE i pair hpair r ((orderRows_perm keys (getT i)).subset (List.mem_of_mem_drop h1))
  | exchange _ i | tableSpool i => exact hE i
  | sortExchange _ keys i =>
    intro pair hpair r hr
    exact hE i pair hpair r ((orderRows_perm keys (getT i)).subset hr)
  | snapshot _ _ _ i =>
    intro pair hpair r hr
    exact hE i pair hpair r (List.mem_filter.mp hr).1
  | intersect all i _ | minus all i _ =>
    intro pair hpair r hr
    have hm := matchBag_mem_left _ _ _ hr
    have hm' : r ∈ getT i := by cases all; exact SetEq.mem_eraseDups.mp hm; exact hm
    exact hE i pair hpair r hm'
  | join k p i j | correlate k p _ i j =>
    all_goals
    cases k with
    | semi | anti =>
      intro pair hpair r hr
      exact hE i pair hpair r (List.mem_filter.mp hr).1
    | inner =>
      intro pair hpair r hr
      have hxy : ∃ x ∈ getT i, ∃ y ∈ getT j, r = x ++ y ∧ test p (x ++ y) = true := by
        simp only [Node.exec, joinRows] at hr
        first
        | (simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hr
           rcases hr with ⟨⟨x, hx, y, hy, rfl⟩, hp⟩
           exact ⟨x, hx, y, hy, rfl, hp⟩)
        | (rename_i fetch
           cases fetch with
           | none =>
             simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hr
             rcases hr with ⟨⟨x, hx, y, hy, rfl⟩, hp⟩
             exact ⟨x, hx, y, hy, rfl, hp⟩
           | some _ =>
             simp only [List.mem_flatMap] at hr
             rcases hr with ⟨x, hx, hxt⟩
             rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
             have hy' := List.mem_filter.mp (List.mem_of_mem_take hy)
             exact ⟨x, hx, y, hy'.1, rfl, hy'.2⟩)
      rcases hxy with ⟨x, hx, y, hy, rfl, hp⟩
      rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hpair) with hlr | hpred
      · rcases List.mem_append.mp hlr with hl | hr'
        · cases hwi : getW i with
          | none => simp [hwi] at hl
          | some wl =>
            simp only [hwi, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hl
            have hxlen : x.length = wl := hW i wl hwi x hx
            rw [atCol_append_left_eq (hxlen ▸ hl.2.1), atCol_append_left_eq (hxlen ▸ hl.2.2)]
            exact hE i pair hl.1 x hx
        · cases hwi : getW i with
          | none => simp [hwi] at hr'
          | some wl =>
            simp only [hwi, List.mem_map] at hr'
            rcases hr' with ⟨⟨a, b⟩, hab, rfl⟩
            have hxlen : x.length = wl := hW i wl hwi x hx
            rw [← hxlen, atCol_append_right_eq, atCol_append_right_eq]
            exact hE j (a, b) hab y hy
      · exact predEqPairs_sound p hp pair hpred
    | left rw =>
      intro pair hpair r hr
      simp only [eqClassStep] at hpair
      cases hwi : getW i with
      | none => simp [hwi] at hpair
      | some wl =>
        simp only [hwi, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hpair
        simp only [Node.exec, joinRows, List.mem_flatMap] at hr
        rcases hr with ⟨x, hx, hxt⟩
        have hxlen : x.length = wl := hW i wl hwi x hx
        unfold extend at hxt
        split at hxt
        · simp only [List.mem_singleton] at hxt; subst hxt
          rw [atCol_append_left_eq (hxlen ▸ hpair.2.1), atCol_append_left_eq (hxlen ▸ hpair.2.2)]
          exact hE i pair hpair.1 x hx
        · rcases List.mem_map.mp hxt with ⟨y, _, rfl⟩
          rw [atCol_append_left_eq (hxlen ▸ hpair.2.1), atCol_append_left_eq (hxlen ▸ hpair.2.2)]
          exact hE i pair hpair.1 x hx
    | right lw =>
      intro pair hpair r hr
      have hlimit_sub : ∀ (fetch : Option Nat) (xs : Table) (y : Row),
          y ∈ limitRows fetch xs → y ∈ xs := by
        intro fetch xs y hy
        cases fetch with
        | none => exact hy
        | some _ => exact List.mem_of_mem_take hy
      simp only [eqClassStep] at hpair
      cases hwi : getW i with
      | none => simp [hwi] at hpair
      | some wl =>
        simp only [hwi] at hpair
        split at hpair
        · rename_i heqw
          have hwl : wl = lw := eq_of_beq heqw; subst hwl
          rcases List.mem_map.mp hpair with ⟨⟨a, b⟩, hab, rfl⟩
          simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap] at hr
          rcases hr with ⟨x, hx, hxt⟩ | hright
          · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
            have hy' : y ∈ getT j := (List.mem_filter.mp (hlimit_sub _ _ y hy)).1
            have hxlen : x.length = wl := hW i wl hwi x hx
            rw [← hxlen, atCol_append_right_eq, atCol_append_right_eq]
            exact hE j (a, b) hab y hy'
          · rcases List.mem_map.mp hright with ⟨y, hy, rfl⟩
            have hy' : y ∈ getT j := (List.mem_filter.mp hy).1
            have ha := atCol_append_right_eq (x := List.replicate wl Cell.null) (y := y) (c := a)
            have hb := atCol_append_right_eq (x := List.replicate wl Cell.null) (y := y) (c := b)
            simp only [List.length_replicate] at ha hb
            rw [ha, hb]
            exact hE j (a, b) hab y hy'
        · nomatch hpair
    | full _ _ => intro pair hpair; nomatch hpair
  | _ => intro pair hpair; nomatch hpair

/-- Standalone certified equality-class property (without width coupling). -/
def eqClassProperty : Property EqClasses where
  derive get := eqClassStep (fun _ => none) get
  holds := EqClasses.holds
  empty := fun _ h => nomatch h
  sound db _ a b hab n :=
    eqClassStep_sound db (fun _ => none) a b (fun _ _ h => nomatch h) hab n

/-! ## Functional Dependencies -/

/-- Certified list of functional dependencies `lhs → rhs`. -/
abbrev FDSet := List FunctionalDep

def FDSet.holds (fds : FDSet) (t : Table) : Prop :=
  ∀ fd ∈ fds, fd.holds t

/-- Extract constant-column FDs `[] → c` and equality FDs `[a] → b, [b] → a` from a predicate. -/
def predFDs : Pred → FDSet
  | .eq (.col c) (.lit _) | .eq (.lit _) (.col c)
  | .notDistinct (.col c) (.lit _) | .notDistinct (.lit _) (.col c)
  | .isNull (.col c) => [⟨[], c⟩]
  | .eq (.col a) (.col b) | .notDistinct (.col a) (.col b) =>
    if a == b then [] else [⟨[a], b⟩, ⟨[b], a⟩]
  | .and p q => (predFDs p ++ predFDs q).eraseDups
  | _ => []

/-- Project functional dependencies through a projection list `es`, plus constant FDs `[] → i`
for projected literals. -/
def projectFDs (es : List Expr) (fds : FDSet) : FDSet :=
  let fromFDs := fds.filterMap fun fd => do
    let lhs' ← projectKey? es fd.lhs
    let rhs' ← findProjectedCol es fd.rhs
    some ⟨lhs', rhs'⟩
  let fromLits := es.zipIdx.filterMap fun (e, i) =>
    match e with
    | .lit _ => some ⟨[], i⟩
    | _ => none
  (fromFDs ++ fromLits).eraseDups

/-- Single-node functional-dependency transfer. -/
def fdStep (cs : TableConstraints)
    (getW : Nat → Option Nat) (getF : Nat → FDSet) : Node → FDSet
  | .scan name => cs.fds name
  | .values _ rows => match rows with
    | [] => []
    | r :: rs =>
      (List.range r.length).filterMap fun c =>
        let v := Row.atCol r c
        if rs.all (fun row => Row.atCol row c == v) then some ⟨[], c⟩ else none
  | .filter p i => (getF i ++ predFDs p).eraseDups
  | .project es i => projectFDs es (getF i)
  | .calc p es i => projectFDs es ((getF i ++ predFDs p).eraseDups)
  | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
  | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => getF i
  | .aggregate spec _ =>
    match spec.sets with
    | none | some [_] =>
      let lhs := List.range spec.keys.length
      (List.range (spec.keys.length + spec.calls.length)).map fun c => ⟨lhs, c⟩
    | some [] | some (_ :: _ :: _) => []
  | .join k p i j | .correlate k p _ i j => match k with
    | .semi | .anti => getF i
    | .inner =>
      let leftFDs := match getW i with
        | some wl => (getF i).filter fun fd => fd.lhs.all (· < wl) && fd.rhs < wl
        | none => []
      let rightFDs := match getW i with
        | some wl => (getF j).map fun fd => ⟨fd.lhs.map (· + wl), fd.rhs + wl⟩
        | none => []
      (leftFDs ++ rightFDs ++ predFDs p).eraseDups
    | .left _ =>
      match getW i with
      | some wl => (getF i).filter fun fd => fd.lhs.all (· < wl) && fd.rhs < wl
      | none => []
    | .right lw =>
      match getW i with
      | some wl => if wl == lw then (getF j).map fun fd => ⟨fd.lhs.map (· + wl), fd.rhs + wl⟩ else []
      | none => []
    | .full _ _ => []
  | _ => []

/-! ## Functional-Dependency Soundness Proofs -/

theorem predFDs_sound (p : Pred) {t : Table} (hp : ∀ r ∈ t, test p r = true) :
    (predFDs p).holds t := by
  induction p with
  | isNull e =>
    cases e <;> intro fd hfd <;> simp only [predFDs] at hfd
    all_goals try exact False.elim (List.not_mem_nil hfd)
    rename_i c
    simp only [List.mem_singleton] at hfd; subst hfd
    intro r₁ h₁ r₂ h₂ _
    have hn1 := eval_eq_true_of_test' (hp r₁ h₁)
    have hn2 := eval_eq_true_of_test' (hp r₂ h₂)
    simp only [Pred.eval, Expr.eval, Option.some.injEq, decide_eq_true_eq] at hn1 hn2
    exact hn1.trans hn2.symm
  | eq e1 e2 =>
    cases e1 <;> cases e2 <;> intro fd hfd <;> simp only [predFDs] at hfd
    all_goals try exact False.elim (List.not_mem_nil hfd)
    · rename_i v c
      simp only [List.mem_singleton] at hfd; subst hfd
      intro r₁ h₁ r₂ h₂ _
      have he1 := ((Pred.eq_spec r₁ (.lit v) (.col c)).mp (eval_eq_true_of_test' (hp r₁ h₁))).2
      have he2 := ((Pred.eq_spec r₂ (.lit v) (.col c)).mp (eval_eq_true_of_test' (hp r₂ h₂))).2
      exact he1.symm.trans he2
    · rename_i c v
      simp only [List.mem_singleton] at hfd; subst hfd
      intro r₁ h₁ r₂ h₂ _
      have he1 := ((Pred.eq_spec r₁ (.col c) (.lit v)).mp (eval_eq_true_of_test' (hp r₁ h₁))).2
      have he2 := ((Pred.eq_spec r₂ (.col c) (.lit v)).mp (eval_eq_true_of_test' (hp r₂ h₂))).2
      exact he1.trans he2.symm
    · rename_i a b
      split at hfd
      · cases hfd
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hfd
        rcases hfd with rfl | rfl
        · intro r₁ h₁ r₂ h₂ heq
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
          have h1 := ((Pred.eq_spec r₁ (.col a) (.col b)).mp (eval_eq_true_of_test' (hp r₁ h₁))).2
          have h2 := ((Pred.eq_spec r₂ (.col a) (.col b)).mp (eval_eq_true_of_test' (hp r₂ h₂))).2
          exact h1.symm.trans (heq.trans h2)
        · intro r₁ h₁ r₂ h₂ heq
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
          have h1 := ((Pred.eq_spec r₁ (.col a) (.col b)).mp (eval_eq_true_of_test' (hp r₁ h₁))).2
          have h2 := ((Pred.eq_spec r₂ (.col a) (.col b)).mp (eval_eq_true_of_test' (hp r₂ h₂))).2
          exact h1.trans (heq.trans h2.symm)
  | notDistinct e1 e2 =>
    have hnd : ∀ r ∈ t, e1.eval r = e2.eval r := by
      intro r hr
      have h1 := eval_eq_true_of_test' (hp r hr)
      simp only [Pred.eval, Option.some.injEq, decide_eq_true_eq] at h1
      exact h1
    cases e1 <;> cases e2 <;> intro fd hfd <;> simp only [predFDs] at hfd
    all_goals try exact False.elim (List.not_mem_nil hfd)
    · rename_i v c
      simp only [List.mem_singleton] at hfd; subst hfd
      intro r₁ h₁ r₂ h₂ _
      exact (hnd r₁ h₁).symm.trans (hnd r₂ h₂)
    · rename_i c v
      simp only [List.mem_singleton] at hfd; subst hfd
      intro r₁ h₁ r₂ h₂ _
      exact (hnd r₁ h₁).trans (hnd r₂ h₂).symm
    · rename_i a b
      split at hfd
      · cases hfd
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hfd
        rcases hfd with rfl | rfl
        · intro r₁ h₁ r₂ h₂ heq
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
          exact (hnd r₁ h₁).symm.trans (heq.trans (hnd r₂ h₂))
        · intro r₁ h₁ r₂ h₂ heq
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
          exact (hnd r₁ h₁).trans (heq.trans (hnd r₂ h₂).symm)
  | and a b iha ihb =>
    intro fd hfd
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hfd) with ha | hb
    · exact iha (fun r hr => (Bool.and_eq_true _ _ |>.mp (by simpa [test_and] using hp r hr)).1) fd ha
    · exact ihb (fun r hr => (Bool.and_eq_true _ _ |>.mp (by simpa [test_and] using hp r hr)).2) fd hb
  | _ => intro fd hfd; simp [predFDs] at hfd

theorem projectFDs_sound {es : List Expr} {fds : FDSet} {t : Table}
    (h : fds.holds t) : (projectFDs es fds).holds (t.map (SummonDB.project es)) := by
  intro fd hfd r₁ h₁ r₂ h₂ heq
  rcases List.mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
  rcases List.mem_map.mp h₂ with ⟨x₂, hx₂, rfl⟩
  rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hfd) with hfrom | hlit
  · rcases List.mem_filterMap.mp hfrom with ⟨src, hsrc, hsome⟩
    simp only [Option.bind_eq_bind] at hsome
    cases hl : projectKey? es src.lhs with
    | none => simp [hl] at hsome
    | some lhs' =>
      cases hr : findProjectedCol es src.rhs with
      | none => simp [hl, hr] at hsome
      | some rhs' =>
        rw [hl, hr] at hsome; cases hsome
        have hl1 := projectKey?_sound hl x₁
        have hl2 := projectKey?_sound hl x₂
        have hr1 := findProjectedCol_sound hr x₁
        have hr2 := findProjectedCol_sound hr x₂
        rw [hr1, hr2]
        exact h src hsrc x₁ hx₁ x₂ hx₂ (hl1.symm.trans (heq.trans hl2))
  · rcases List.mem_filterMap.mp hlit with ⟨⟨e, i⟩, hi, hsome⟩
    cases e with
    | lit v =>
      simp only [Option.some.injEq] at hsome; subst hsome
      have hget : es[i]? = some (.lit v) := by simpa using (mem_zipIdx_getElem es 0 hi).2
      simp [Row.atCol, SummonDB.project, List.getElem?_map, hget, Expr.eval]
    | _ => cases hsome

theorem fdStep_sound (cs : TableConstraints) (db : DB) (hcs : cs.holds db)
    (getW : Nat → Option Nat) (getF : Nat → FDSet) (getT : Nat → Table)
    (hW : ∀ i w, getW i = some w → ∀ r ∈ getT i, r.length = w)
    (hF : ∀ i, (getF i).holds (getT i))
    (n : Node) :
    (fdStep cs getW getF n).holds (n.exec db getT) := by
  cases n with
  | scan name => exact hcs.2.2.2 name
  | values _ rows =>
    cases rows with
    | nil => intro fd hfd; nomatch hfd
    | cons hd tl =>
      intro fd hfd r₁ h₁ r₂ h₂ _
      rcases List.mem_filterMap.mp hfd with ⟨c, _, hsome⟩
      dsimp only at hsome
      split at hsome
      · rename_i hall
        simp only [Option.some.injEq] at hsome; subst hsome
        have hc1 : Row.atCol r₁ c = Row.atCol hd c := by
          rcases List.mem_cons.mp h₁ with rfl | ht1
          · rfl
          · exact eq_of_beq (List.all_eq_true.mp hall r₁ ht1)
        have hc2 : Row.atCol r₂ c = Row.atCol hd c := by
          rcases List.mem_cons.mp h₂ with rfl | ht2
          · rfl
          · exact eq_of_beq (List.all_eq_true.mp hall r₂ ht2)
        exact hc1.trans hc2.symm
      · cases hsome
  | filter p i =>
    intro fd hfd
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hfd) with hf | hpf
    · exact FunctionalDep.of_subset (fun r hr => (List.mem_filter.mp hr).1) (hF i fd hf)
    · exact predFDs_sound p (fun r hr => (List.mem_filter.mp hr).2) fd hpf
  | project es i => exact projectFDs_sound (hF i)
  | «calc» p es i =>
    refine projectFDs_sound (t := (getT i).filter (test p)) ?_
    intro fd hfd
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hfd) with hf | hpf
    · exact FunctionalDep.of_subset (fun r hr => (List.mem_filter.mp hr).1) (hF i fd hf)
    · exact predFDs_sound p (fun r hr => (List.mem_filter.mp hr).2) fd hpf
  | sort keys offset fetch i =>
    intro fd hfd
    refine FunctionalDep.of_subset (fun r hr => ?_) (hF i fd hfd)
    have h1 : r ∈ (orderRows keys (getT i)).drop offset := by
      cases fetch with
      | none => exact hr
      | some _ => exact List.mem_of_mem_take hr
    exact (orderRows_perm keys (getT i)).subset (List.mem_of_mem_drop h1)
  | exchange _ i | tableSpool i => exact hF i
  | sortExchange _ keys i =>
    intro fd hfd
    exact FunctionalDep.of_subset (fun r hr => (orderRows_perm keys (getT i)).subset hr) (hF i fd hfd)
  | snapshot _ _ _ i =>
    intro fd hfd
    exact FunctionalDep.of_subset (fun r hr => (List.mem_filter.mp hr).1) (hF i fd hfd)
  | intersect all i _ | minus all i _ =>
    intro fd hfd
    refine FunctionalDep.of_subset (fun r hr => ?_) (hF i fd hfd)
    have hm := matchBag_mem_left _ _ _ hr
    cases all; exact SetEq.mem_eraseDups.mp hm; exact hm
  | aggregate spec i =>
    intro fd hfd
    simp only [fdStep] at hfd
    cases hsets : spec.sets with
    | some sets =>
      cases sets with
      | nil => simp [hsets] at hfd
      | cons idxs rest =>
        cases rest with
        | cons _ _ => simp [hsets] at hfd
        | nil =>
          simp only [hsets, List.mem_map] at hfd
          rcases hfd with ⟨c, _, rfl⟩
          have hkey : StrictKey ((Node.aggregate spec i).exec db getT) (List.range spec.keys.length) := by
            have hk := keysStep_sound cs db hcs getW (fun _ => []) (fun _ => []) getT
              hW (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (.aggregate spec i)
            exact hk (List.range spec.keys.length) (by simp [keysStep, hsets])
          exact hkey.toFunctionalDep c
    | none =>
      simp only [hsets, List.mem_map] at hfd
      rcases hfd with ⟨c, _, rfl⟩
      have hkey : StrictKey ((Node.aggregate spec i).exec db getT) (List.range spec.keys.length) := by
        have hk := keysStep_sound cs db hcs getW (fun _ => []) (fun _ => []) getT
          hW (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (.aggregate spec i)
        exact hk (List.range spec.keys.length) (by simp [keysStep, hsets])
      exact hkey.toFunctionalDep c
  | join k p i j | correlate k p _ i j =>
    all_goals
    cases k with
    | semi | anti =>
      intro fd hfd
      exact FunctionalDep.of_subset (fun r hr => (List.mem_filter.mp hr).1) (hF i fd hfd)
    | inner =>
      intro fd hfd
      have hmem_row : ∀ {fetch : Option Nat} {r : Row}, r ∈ joinRows .inner p (getT i) (getT j) fetch →
          ∃ x ∈ getT i, ∃ y ∈ getT j, r = x ++ y ∧ test p (x ++ y) = true := by
        intro fetch r hr
        rw [joinRows_inner_eq_flatMap] at hr
        rcases List.mem_flatMap.mp hr with ⟨x, hx, hxt⟩
        rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
        have hy' : y ∈ (getT j).filter fun y => test p (x ++ y) := by
          cases fetch with
          | none => exact hy
          | some _ => exact List.mem_of_mem_take hy
        have hfy := List.mem_filter.mp hy'
        exact ⟨x, hx, y, hfy.1, rfl, hfy.2⟩
      rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hfd) with hlr | hpred
      · rcases List.mem_append.mp hlr with hl | hr'
        · cases hwi : getW i with
          | none => simp [hwi] at hl
          | some wl =>
            simp only [hwi, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hl
            intro r₁ h₁ r₂ h₂ heq
            rcases hmem_row (by simpa [Node.exec] using h₁) with ⟨x₁, hx₁, y₁, _, rfl, _⟩
            rcases hmem_row (by simpa [Node.exec] using h₂) with ⟨x₂, hx₂, y₂, _, rfl, _⟩
            have hlen1 := hW i wl hwi x₁ hx₁
            have hlen2 := hW i wl hwi x₂ hx₂
            have hlhs1 : fd.lhs.map (Row.atCol (x₁ ++ y₁)) = fd.lhs.map (Row.atCol x₁) :=
              List.map_congr_left fun c hc =>
                atCol_append_left_eq (hlen1 ▸ of_decide_eq_true (List.all_eq_true.mp hl.2.1 c hc))
            have hlhs2 : fd.lhs.map (Row.atCol (x₂ ++ y₂)) = fd.lhs.map (Row.atCol x₂) :=
              List.map_congr_left fun c hc =>
                atCol_append_left_eq (hlen2 ▸ of_decide_eq_true (List.all_eq_true.mp hl.2.1 c hc))
            rw [atCol_append_left_eq (hlen1 ▸ hl.2.2), atCol_append_left_eq (hlen2 ▸ hl.2.2)]
            exact hF i fd hl.1 x₁ hx₁ x₂ hx₂ (hlhs1.symm.trans (heq.trans hlhs2))
        · cases hwi : getW i with
          | none => simp [hwi] at hr'
          | some wl =>
            simp only [hwi, List.mem_map] at hr'
            rcases hr' with ⟨src, hsrc, rfl⟩
            intro r₁ h₁ r₂ h₂ heq
            rcases hmem_row (by simpa [Node.exec] using h₁) with ⟨x₁, hx₁, y₁, hy₁, rfl, _⟩
            rcases hmem_row (by simpa [Node.exec] using h₂) with ⟨x₂, hx₂, y₂, hy₂, rfl, _⟩
            have hlen1 := hW i wl hwi x₁ hx₁
            have hlen2 := hW i wl hwi x₂ hx₂
            have hlhs1 : (src.lhs.map (· + wl)).map (Row.atCol (x₁ ++ y₁)) = src.lhs.map (Row.atCol y₁) := by
              rw [List.map_map]
              refine List.map_congr_left fun c _ => ?_
              simp only [Function.comp_def]
              rw [Nat.add_comm, ← hlen1, atCol_append_right_eq]
            have hlhs2 : (src.lhs.map (· + wl)).map (Row.atCol (x₂ ++ y₂)) = src.lhs.map (Row.atCol y₂) := by
              rw [List.map_map]
              refine List.map_congr_left fun c _ => ?_
              simp only [Function.comp_def]
              rw [Nat.add_comm, ← hlen2, atCol_append_right_eq]
            have hr1 := atCol_append_right_eq (x := x₁) (y := y₁) (c := src.rhs)
            have hr2 := atCol_append_right_eq (x := x₂) (y := y₂) (c := src.rhs)
            rw [hlen1, Nat.add_comm] at hr1
            rw [hlen2, Nat.add_comm] at hr2
            dsimp only
            rw [hr1, hr2]
            exact hF j src hsrc y₁ hy₁ y₂ hy₂ (hlhs1.symm.trans (heq.trans hlhs2))
      · refine predFDs_sound p ?_ fd hpred
        intro r hr
        rcases hmem_row (by simpa [Node.exec] using hr) with ⟨x, _, y, _, rfl, hp⟩
        exact hp
    | left rw =>
      intro fd hfd
      simp only [fdStep] at hfd
      cases hwi : getW i with
      | none => simp [hwi] at hfd
      | some wl =>
        simp only [hwi, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hfd
        have hmem_left : ∀ {fetch : Option Nat} {r : Row}, r ∈ joinRows (.left rw) p (getT i) (getT j) fetch →
            ∃ x ∈ getT i, ∃ pad : Row, r = x ++ pad := by
          intro fetch r hr
          simp only [joinRows, List.mem_flatMap] at hr
          rcases hr with ⟨x, hx, hxt⟩
          unfold extend at hxt
          split at hxt
          · simp only [List.mem_singleton] at hxt; subst hxt
            exact ⟨x, hx, _, rfl⟩
          · rcases List.mem_map.mp hxt with ⟨y, _, rfl⟩
            exact ⟨x, hx, y, rfl⟩
        intro r₁ h₁ r₂ h₂ heq
        rcases hmem_left (by simpa [Node.exec] using h₁) with ⟨x₁, hx₁, pad₁, rfl⟩
        rcases hmem_left (by simpa [Node.exec] using h₂) with ⟨x₂, hx₂, pad₂, rfl⟩
        have hlen1 := hW i wl hwi x₁ hx₁
        have hlen2 := hW i wl hwi x₂ hx₂
        have hlhs1 : fd.lhs.map (Row.atCol (x₁ ++ pad₁)) = fd.lhs.map (Row.atCol x₁) :=
          List.map_congr_left fun c hc =>
            atCol_append_left_eq (hlen1 ▸ of_decide_eq_true (List.all_eq_true.mp hfd.2.1 c hc))
        have hlhs2 : fd.lhs.map (Row.atCol (x₂ ++ pad₂)) = fd.lhs.map (Row.atCol x₂) :=
          List.map_congr_left fun c hc =>
            atCol_append_left_eq (hlen2 ▸ of_decide_eq_true (List.all_eq_true.mp hfd.2.1 c hc))
        rw [atCol_append_left_eq (hlen1 ▸ hfd.2.2), atCol_append_left_eq (hlen2 ▸ hfd.2.2)]
        exact hF i fd hfd.1 x₁ hx₁ x₂ hx₂ (hlhs1.symm.trans (heq.trans hlhs2))
    | right lw =>
      intro fd hfd
      have hlimit_sub : ∀ (fetch : Option Nat) (xs : Table) (y : Row),
          y ∈ limitRows fetch xs → y ∈ xs := by
        intro fetch xs y hy
        cases fetch with
        | none => exact hy
        | some _ => exact List.mem_of_mem_take hy
      simp only [fdStep] at hfd
      cases hwi : getW i with
      | none => simp [hwi] at hfd
      | some wl =>
        simp only [hwi] at hfd
        split at hfd
        · rename_i heqw
          have hwl : wl = lw := eq_of_beq heqw; subst hwl
          rcases List.mem_map.mp hfd with ⟨src, hsrc, rfl⟩
          have hmem_right : ∀ {fetch : Option Nat} {r : Row}, r ∈ joinRows (.right wl) p (getT i) (getT j) fetch →
              ∃ pref : Row, pref.length = wl ∧ ∃ y ∈ getT j, r = pref ++ y := by
            intro fetch r hr
            simp only [joinRows, List.mem_append, List.mem_flatMap] at hr
            rcases hr with ⟨x, hx, hxt⟩ | hright
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ getT j := (List.mem_filter.mp (hlimit_sub fetch _ y hy)).1
              exact ⟨x, hW i wl hwi x hx, y, hy', rfl⟩
            · rcases List.mem_map.mp hright with ⟨y, hy, rfl⟩
              have hy' : y ∈ getT j := (List.mem_filter.mp hy).1
              exact ⟨List.replicate wl Cell.null, List.length_replicate, y, hy', rfl⟩
          intro r₁ h₁ r₂ h₂ heq
          rcases hmem_right (by simpa [Node.exec] using h₁) with ⟨p₁, hp₁, y₁, hy₁, rfl⟩
          rcases hmem_right (by simpa [Node.exec] using h₂) with ⟨p₂, hp₂, y₂, hy₂, rfl⟩
          have hlhs1 : (src.lhs.map (· + wl)).map (Row.atCol (p₁ ++ y₁)) = src.lhs.map (Row.atCol y₁) := by
            rw [List.map_map]
            refine List.map_congr_left fun c _ => ?_
            simp only [Function.comp_def]
            rw [Nat.add_comm, ← hp₁, atCol_append_right_eq]
          have hlhs2 : (src.lhs.map (· + wl)).map (Row.atCol (p₂ ++ y₂)) = src.lhs.map (Row.atCol y₂) := by
            rw [List.map_map]
            refine List.map_congr_left fun c _ => ?_
            simp only [Function.comp_def]
            rw [Nat.add_comm, ← hp₂, atCol_append_right_eq]
          have hr1 := atCol_append_right_eq (x := p₁) (y := y₁) (c := src.rhs)
          have hr2 := atCol_append_right_eq (x := p₂) (y := y₂) (c := src.rhs)
          rw [hp₁, Nat.add_comm] at hr1
          rw [hp₂, Nat.add_comm] at hr2
          dsimp only
          rw [hr1, hr2]
          exact hF j src hsrc y₁ hy₁ y₂ hy₂ (hlhs1.symm.trans (heq.trans hlhs2))
        · nomatch hfd
    | full _ _ => intro fd hfd; nomatch hfd
  | _ => intro fd hfd; nomatch hfd

/-- Standalone certified functional-dependency property (without width coupling). -/
def fdProperty (cs : TableConstraints := TableConstraints.none) : Property FDSet where
  derive get := fdStep cs (fun _ => none) get
  requires := cs.holds
  holds := FDSet.holds
  empty := fun _ h => nomatch h
  sound db hcs a b hab n :=
    fdStep_sound cs db hcs (fun _ => none) a b (fun _ _ h => nomatch h) hab n

end SummonDB.DAG
