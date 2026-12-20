import SummonDB.Metadata.Constraints.Catalog
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Joins

namespace SummonDB.DAG

/-!
# Certified Join Match Bounds and Multiplicity Evidence

Provides certified at-most-one match bounds for equi-joins and correlates against a right-side
`StrictKey` (or `fetch ≤ 1`), together with multiplicity and key-preservation theorems for
downstream join optimization rules (owner 09).
-/

/-- Extract top-level conjuncts from a predicate. -/
def splitConjuncts : Pred → List Pred
  | .and a b => splitConjuncts a ++ splitConjuncts b
  | p => [p]

theorem test_of_mem_splitConjuncts {p q : Pred} {r : Row}
    (hp : test p r = true) (hq : q ∈ splitConjuncts p) : test q r = true := by
  induction p with
  | and a b iha ihb =>
    simp only [test_and, Bool.and_eq_true] at hp
    rcases List.mem_append.mp hq with ha | hb
    · exact iha hp.1 ha
    · exact ihb hp.2 hb
  | _ =>
    simp only [splitConjuncts, List.mem_singleton] at hq
    subst hq; exact hp

/-- Check if a single conjunct binds right column `wl + rc` to a left column `< wl`
(via `=` or `IS NOT DISTINCT FROM`). -/
def bindsRightCol (wl rc : Nat) : Pred → Option Nat
  | .eq (.col a) (.col b) | .notDistinct (.col a) (.col b) =>
    if a < wl && b == wl + rc then some a
    else if b < wl && a == wl + rc then some b
    else none
  | _ => none

/-- Check whether `p` binds every column of right-side key `rks` to some left column `< wl`. -/
def bindsRightKey (wl : Nat) (p : Pred) (rks : List Nat) : Bool :=
  let cs := splitConjuncts p
  rks.all fun rc => cs.any fun c => (bindsRightCol wl rc c).isSome

/-- Certified upper bound on right-side matches per left row in a join or correlate. -/
inductive MatchBound where
  | atMostOne
  | unbounded
  deriving Repr, DecidableEq, Inhabited

/-- Compute a certified `MatchBound` for joining a left table of width `wl?` with a right table
whose certified strict keys are `rightKeys`, under predicate `p` and optional `fetch` cap. -/
def joinMatchBound (wl? : Option Nat) (p : Pred) (rightKeys : List (List Nat))
    (fetch : Option Nat := none) : MatchBound :=
  if fetch.any (· ≤ 1) then
    .atMostOne
  else
    match wl? with
    | some wl =>
      if rightKeys.any (bindsRightKey wl p) then .atMostOne else .unbounded
    | none => .unbounded

/-! ## Soundness Proofs -/

private theorem atCol_append_left' {x y : Row} {c : Nat} (h : c < x.length) :
    Row.atCol (x ++ y) c = Row.atCol x c := by
  simp [Row.atCol, List.getElem?_append_left h]

private theorem atCol_append_right' {x y : Row} {c : Nat} :
    Row.atCol (x ++ y) (x.length + c) = Row.atCol y c := by
  simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem eval_eq_true_of_test {p : Pred} {r : Row} (h : test p r = true) :
    p.eval r = some true := by
  cases hp : p.eval r with
  | none => simp [test, Truth.accept, hp] at h
  | some b => cases b <;> simp [test, Truth.accept, hp] at h; rfl

theorem bindsRightCol_sound {wl rc l : Nat} {c : Pred}
    (hb : bindsRightCol wl rc c = some l)
    {x y : Row} (hx : x.length = wl) (ht : test c (x ++ y) = true) :
    Row.atCol y rc = Row.atCol x l := by
  have heq : ∀ a b : Nat, test (.eq (.col a) (.col b)) (x ++ y) = true →
      Row.atCol (x ++ y) a = Row.atCol (x ++ y) b := by
    intro a b h
    exact ((Pred.eq_spec (x ++ y) (.col a) (.col b)).mp (eval_eq_true_of_test h)).2
  have hnd : ∀ a b : Nat, test (.notDistinct (.col a) (.col b)) (x ++ y) = true →
      Row.atCol (x ++ y) a = Row.atCol (x ++ y) b := by
    intro a b h
    have h1 := eval_eq_true_of_test h
    simp only [Pred.eval, Expr.eval, Option.some.injEq, decide_eq_true_eq] at h1
    exact h1
  cases c with
  | eq e1 e2 =>
    cases e1 <;> cases e2 <;> simp only [bindsRightCol] at hb
    all_goals try cases hb
    rename_i a b
    have hrow := heq a b ht
    split at hb
    · rename_i hcond
      simp only [Option.some.injEq] at hb; subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      have hl : a < x.length := hx ▸ hcond.1
      rw [hcond.2, ← hx, atCol_append_left' hl, atCol_append_right'] at hrow
      exact hrow.symm
    · split at hb
      · rename_i hcond
        simp only [Option.some.injEq] at hb; subst hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        have hl : b < x.length := hx ▸ hcond.1
        rw [hcond.2, ← hx, atCol_append_left' hl, atCol_append_right'] at hrow
        exact hrow
      · cases hb
  | notDistinct e1 e2 =>
    cases e1 <;> cases e2 <;> simp only [bindsRightCol] at hb
    all_goals try cases hb
    rename_i a b
    have hrow := hnd a b ht
    split at hb
    · rename_i hcond
      simp only [Option.some.injEq] at hb; subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      have hl : a < x.length := hx ▸ hcond.1
      rw [hcond.2, ← hx, atCol_append_left' hl, atCol_append_right'] at hrow
      exact hrow.symm
    · split at hb
      · rename_i hcond
        simp only [Option.some.injEq] at hb; subst hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        have hl : b < x.length := hx ▸ hcond.1
        rw [hcond.2, ← hx, atCol_append_left' hl, atCol_append_right'] at hrow
        exact hrow
      · cases hb
  | _ => simp [bindsRightCol] at hb

theorem bindsRightKey_atMostOne {wl : Nat} {p : Pred} {rks : List Nat} {r : Table}
    (hk : StrictKey r rks) (hbind : bindsRightKey wl p rks = true)
    {x : Row} (hx : x.length = wl) :
    (r.filter fun y => test p (x ++ y)).length ≤ 1 := by
  have hfilt_key : StrictKey (r.filter fun y => test p (x ++ y)) rks := hk.filter _
  cases h : r.filter (fun y => test p (x ++ y)) with
  | nil => simp
  | cons y1 rest =>
    cases rest with
    | nil => simp
    | cons y2 tl =>
      exfalso
      have hy1 : y1 ∈ r.filter (fun y => test p (x ++ y)) := by rw [h]; exact List.mem_cons_self ..
      have hy2 : y2 ∈ r.filter (fun y => test p (x ++ y)) := by
        rw [h]; exact List.mem_cons_of_mem y1 (List.mem_cons_self ..)
      have ht1 : test p (x ++ y1) = true := (List.mem_filter.mp hy1).2
      have ht2 : test p (x ++ y2) = true := (List.mem_filter.mp hy2).2
      have hkeq : rks.map (Row.atCol y1) = rks.map (Row.atCol y2) := by
        apply List.map_congr_left
        intro rc hrc
        have hany := List.all_eq_true.mp hbind rc hrc
        rcases List.any_eq_true.mp hany with ⟨c, hc, hsome⟩
        cases hbc : bindsRightCol wl rc c with
        | none => simp [hbc] at hsome
        | some l =>
          have h1 := bindsRightCol_sound hbc hx (test_of_mem_splitConjuncts ht1 hc)
          have h2 := bindsRightCol_sound hbc hx (test_of_mem_splitConjuncts ht2 hc)
          exact h1.trans h2.symm
      rw [h, StrictKey, List.map_cons, List.nodup_cons] at hfilt_key
      exact hfilt_key.1 (by simp [hkeq])

theorem joinMatchBound_sound {wl? : Option Nat} {p : Pred} {rightKeys : List (List Nat)}
    {fetch : Option Nat} {l r : Table}
    (hW : ∀ wl, wl? = some wl → ∀ x ∈ l, x.length = wl)
    (hK : ∀ rks ∈ rightKeys, StrictKey r rks)
    (hb : joinMatchBound wl? p rightKeys fetch = .atMostOne) :
    ∀ x ∈ l, (limitRows fetch (r.filter fun y => test p (x ++ y))).length ≤ 1 := by
  intro x hx
  unfold joinMatchBound at hb
  split at hb
  · rename_i hfetch
    cases fetch with
    | none => simp at hfetch
    | some n =>
      simp only [Option.any_some, decide_eq_true_eq] at hfetch
      simp only [limitRows, List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) hfetch
  · cases hwl : wl? with
    | none => simp [hwl] at hb
    | some wl =>
      simp only [hwl] at hb
      split at hb
      · rename_i hany
        rcases List.any_eq_true.mp hany with ⟨rks, hrks, hbind⟩
        have h1 := bindsRightKey_atMostOne (hK rks hrks) hbind (hW wl hwl x hx)
        cases fetch with
        | none => exact h1
        | some n =>
          simp only [limitRows, List.length_take]
          exact Nat.le_trans (Nat.min_le_right _ _) h1
      · cases hb

/-! ## Multiplicity and Key Preservation Theorems for Consumers (Owner 09) -/

theorem joinRows_inner_eq_flatMap (p : Pred) (l r : Table) (fetch : Option Nat) :
    joinRows .inner p l r fetch =
      l.flatMap fun x => (limitRows fetch (r.filter fun y => test p (x ++ y))).map (x ++ ·) := by
  cases fetch with
  | some _ => rfl
  | none =>
    simp only [joinRows, limitRows]
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.filter_append, List.filter_map]
      rw [ih]
      rfl

/-- When each left row matches at most 1 right row, an inner join emits at most `l.length` rows. -/
theorem innerJoin_length_le_of_atMostOne {p : Pred} {l r : Table} {fetch : Option Nat}
    (hone : ∀ x ∈ l, (limitRows fetch (r.filter fun y => test p (x ++ y))).length ≤ 1) :
    (joinRows .inner p l r fetch).length ≤ l.length := by
  rw [joinRows_inner_eq_flatMap]
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have h1 := hone a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hone x (List.mem_cons_of_mem a hx))
    omega

/-- When each left row matches at most 1 right row, a left outer join preserves exact left
cardinality: `(joinRows (.left rw) p l r fetch).length = l.length`. -/
theorem leftJoin_length_eq_of_atMostOne {rw : Nat} {p : Pred} {l r : Table} {fetch : Option Nat}
    (hone : ∀ x ∈ l, (limitRows fetch (r.filter fun y => test p (x ++ y))).length ≤ 1) :
    (joinRows (.left rw) p l r fetch).length = l.length := by
  simp only [joinRows]
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hone a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hone x (List.mem_cons_of_mem a hx))
    have hext : (extend a (some rw) (limitRows fetch (r.filter fun y => test p (a ++ y)))).length = 1 := by
      cases hm : limitRows fetch (r.filter fun y => test p (a ++ y)) with
      | nil => simp [extend]
      | cons y ys =>
        rw [hm, List.length_cons] at h1
        have hys : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hys
        simp [extend]
    omega

/-- When each left row matches at most 1 right row and every left key column is in-bounds (`< x.length`),
both inner and left outer joins preserve every left `StrictKey`. -/
theorem join_preserves_leftKey_of_atMostOne {l : Table} {cols : List Nat}
    (hk : StrictKey l cols)
    (hbounds : ∀ x ∈ l, ∀ c ∈ cols, c < x.length)
    {probe : Row → Table}
    (hone : ∀ x ∈ l, (probe x).length ≤ 1)
    (hretain : ∀ x ∈ l, ∀ z ∈ probe x, cols.map (Row.atCol z) = cols.map (Row.atCol x)) :
    StrictKey (l.flatMap probe) cols := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [StrictKey, List.map_cons, List.nodup_cons] at hk
    have htail := ih hk.2
      (fun a ha => hbounds a (List.mem_cons_of_mem x ha))
      (fun a ha => hone a (List.mem_cons_of_mem x ha))
      (fun a ha => hretain a (List.mem_cons_of_mem x ha))
    have hhead := hone x (List.mem_cons_self ..)
    rw [List.flatMap_cons]
    cases hp : probe x with
    | nil => exact htail
    | cons z zs =>
      rw [hp, List.length_cons] at hhead
      have hzs : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hzs
      rw [StrictKey, List.singleton_append, List.map_cons, List.nodup_cons]
      refine ⟨?_, htail⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨w, hw, heq⟩
      rcases List.mem_flatMap.mp hw with ⟨a, ha, hwa⟩
      rw [hretain a (List.mem_cons_of_mem x ha) w hwa,
          hretain x (List.mem_cons_self ..) z (by rw [hp]; exact List.mem_cons_self ..)] at heq
      exact hk.1 (List.mem_map.mpr ⟨a, ha, heq⟩)

end SummonDB.DAG
