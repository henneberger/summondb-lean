import SummonDB.Rewrite.Expansion
import SummonDB.Rewrite.Pattern
import SummonDB.Rules.Aggregate.UnionPushdown
import SummonDB.Semantics.Refinement.Sets

namespace SummonDB

/-! ## Core exact-sequence laws for `matchBag` and `setRows` -/

theorem matchBag_nil_right (keep : Bool) (l : Table) :
    matchBag keep l [] = if keep then [] else l := by
  induction l with
  | nil => cases keep <;> rfl
  | cons x xs ih =>
    cases keep <;> simp [matchBag, ih]

theorem matchBag_self (keep : Bool) (xs : Table) :
    matchBag keep xs xs = if keep then xs else [] := by
  induction xs with
  | nil => cases keep <;> rfl
  | cons x xs ih =>
    cases keep <;> simp [matchBag, List.erase_cons_head, ih]

private theorem matchBag_nodup_eq_filter (keep : Bool) {l : Table} (hnd : l.Nodup) (r : Table) :
    matchBag keep l r = l.filter (fun x => r.contains x == keep) := by
  induction l generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    have hrest : xs.filter (fun y => (r.erase x).contains y == keep) =
                 xs.filter (fun y => r.contains y == keep) := by
      apply List.filter_congr
      intro y hy
      have hne : y ≠ x := fun h => hx (h ▸ hy)
      have hcont : (r.erase x).contains y = r.contains y := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem]
        exact List.mem_erase_of_ne hne
      rw [hcont]
    unfold matchBag
    simp only [List.filter_cons, ih hxs (r.erase x), hrest]

theorem matchBag_distinct_self_minus (xs : Table) :
    matchBag false xs.eraseDups xs = [] := by
  rw [matchBag_nodup_eq_filter false (SetEq.nodup_eraseDups xs) xs]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  have hmem : x ∈ xs := SetEq.mem_eraseDups.mp hx
  simp [List.contains_iff_mem, hmem]

theorem matchBag_distinct_right_set_eq (keep : Bool) (l : Table) {r₁ r₂ : Table}
    (h : SetEq r₁ r₂) :
    matchBag keep l.eraseDups r₁ = matchBag keep l.eraseDups r₂ := by
  rw [matchBag_nodup_eq_filter keep (SetEq.nodup_eraseDups l) r₁,
      matchBag_nodup_eq_filter keep (SetEq.nodup_eraseDups l) r₂]
  apply List.filter_congr
  intro x _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  exact h x

theorem setRows_false_append_left (xs ys : Table) :
    (xs.eraseDups ++ ys).eraseDups = (xs ++ ys).eraseDups := by
  rw [eraseDups_append, eraseDups_append, eraseDups_idem]
  congr 2
  apply List.filter_congr
  intro y _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.elem_iff, SetEq.mem_eraseDups]

theorem setRows_false_append_right (xs ys : Table) :
    (xs ++ ys.eraseDups).eraseDups = (xs ++ ys).eraseDups := by
  rw [← eraseDups_append_eraseDups, eraseDups_idem, eraseDups_append_eraseDups]

private theorem filter_erase_of_true (p : Row → Bool) (r : Table) (x : Row) (hx : p x = true) :
    (r.erase x).filter p = (r.filter p).erase x := by
  induction r with
  | nil => rfl
  | cons a as ih =>
    simp only [List.erase_cons, List.filter_cons]
    by_cases hax : a == x
    · have heq : a = x := beq_iff_eq.mp hax
      subst heq
      simp [hx, List.erase_cons_head]
    · have hfalse : (a == x) = false := Bool.eq_false_iff.mpr hax
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      cases hpa : p a
      · simp [List.filter_cons, hpa, ih]
      · simp [List.filter_cons, hpa, List.erase_cons, hfalse, ih]

private theorem filter_erase_of_false (p : Row → Bool) (r : Table) (x : Row) (hx : p x = false) :
    (r.erase x).filter p = r.filter p := by
  induction r with
  | nil => rfl
  | cons a as ih =>
    simp only [List.erase_cons, List.filter_cons]
    by_cases hax : a == x
    · have heq : a = x := beq_iff_eq.mp hax
      subst heq
      simp [hx]
    · have hfalse : (a == x) = false := Bool.eq_false_iff.mpr hax
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]

theorem matchBag_filter (keep : Bool) (p : Row → Bool) (l r : Table) :
    (matchBag keep l r).filter p = matchBag keep (l.filter p) (r.filter p) := by
  induction l generalizing r with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x with
    | true =>
      have hcont : (r.filter p).contains x = r.contains x := by
        apply Bool.eq_iff_iff.mpr
        simp [List.contains_iff_mem, List.mem_filter, hpx]
      simp only [List.filter_cons, hpx, ↓reduceIte, matchBag, hcont, ← filter_erase_of_true p r x hpx]
      cases (r.contains x == keep)
      · simp [ih]
      · simp [List.filter_cons, hpx, ih]
    | false =>
      conv => lhs; unfold matchBag
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      cases (r.contains x == keep)
      · simp only [Bool.false_eq_true, ↓reduceIte, ih, filter_erase_of_false p r x hpx]
      · simp only [↓reduceIte, List.filter_cons, hpx, Bool.false_eq_true, ih,
          filter_erase_of_false p r x hpx]

theorem matchBag_true_filter_same (p q : Pred) (t : Table) :
    matchBag true (t.filter (test p)) (t.filter (test q)) = t.filter (test (.and p q)) := by
  have h : matchBag true (t.filter (test p)) (t.filter (test q)) =
      (matchBag true (t.filter (test p)) (t.filter (test p))).filter (test q) := by
    rw [matchBag_filter true (test q) (t.filter (test p)) (t.filter (test p))]
    have hsymm : (t.filter (test p)).filter (test q) = (t.filter (test q)).filter (test p) :=
      FilterLaws.filter_comm p q t
    have h1 : matchBag true (t.filter (test p)) (t.filter (test q)) =
        matchBag true ((t.filter (test p)).filter (test q)) (t.filter (test q)) := by
      have := matchBag_filter true (test q) (t.filter (test p)) (t.filter (test q))
      have hidem : (t.filter (test q)).filter (test q) = t.filter (test q) := FilterLaws.filter_idem q t
      rw [hidem] at this
      have hall : ∀ x ∈ matchBag true (t.filter (test p)) (t.filter (test q)), test q x = true := by
        intro x hx
        have hmem := (mem_matchBag_true _ _ x).mp hx
        exact (List.mem_filter.mp hmem.2).2
      rw [← List.filter_eq_self.mpr hall, this]
    rw [h1, hsymm]
    have h2 := matchBag_filter true (test p) ((t.filter (test q)).filter (test p)) (t.filter (test q))
    have hall2 : ∀ x ∈ matchBag true ((t.filter (test q)).filter (test p)) (t.filter (test q)),
        test p x = true := by
      intro x hx
      have hmem := (mem_matchBag_true _ _ x).mp hx
      exact (List.mem_filter.mp hmem.1).2
    have hidem_p : ((t.filter (test q)).filter (test p)).filter (test p) =
        (t.filter (test q)).filter (test p) := FilterLaws.filter_idem p _
    rw [hidem_p] at h2
    rw [← List.filter_eq_self.mpr hall2, h2]
  rw [h, matchBag_self true, if_pos rfl, FilterLaws.filter_and]

namespace DAG

private def isEmptyValues : Node → Bool
  | .values _ [] => true
  | _ => false

private theorem read_eq_nil_of_isEmptyValues (db : DB) (g : Graph) (i : Nat)
    (h : isEmptyValues (prior g i) = true) : read (tables db g) i = [] := by
  have he := prior_exec db g i
  cases hp : prior g i with
  | values s rows =>
    cases rows with
    | nil => rw [hp] at he; exact he.symm
    | cons _ _ => simp [isEmptyValues, hp] at h
  | _ => simp [isEmptyValues, hp] at h

private def asUnionDistinct : Node → Option (Nat × Nat)
  | .union false a b => some (a, b)
  | _ => none

private theorem read_of_asUnionDistinct (db : DB) (g : Graph) (i a b : Nat)
    (h : asUnionDistinct (prior g i) = some (a, b)) :
    read (tables db g) i = (read (tables db g) a ++ read (tables db g) b).eraseDups := by
  have he := prior_exec db g i
  cases hp : prior g i with
  | union all l r =>
    cases all with
    | true => simp [asUnionDistinct, hp] at h
    | false =>
      simp only [asUnionDistinct, hp, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [hp] at he
      simpa [Node.exec, setRows] using he.symm
  | _ => simp [asUnionDistinct, hp] at h

private def asFilter : Node → Option (Pred × Nat)
  | .filter p k => some (p, k)
  | _ => none

private theorem read_of_asFilter (db : DB) (g : Graph) (i : Nat) (p : Pred) (k : Nat)
    (h : asFilter (prior g i) = some (p, k)) :
    read (tables db g) i = (read (tables db g) k).filter (test p) := by
  have he := prior_exec db g i
  cases hp : prior g i with
  | filter p' k' =>
    simp only [asFilter, hp, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [hp] at he
    exact he.symm
  | _ => simp [asFilter, hp] at h

/-! ## 1. Empty-branch & self-operation simplification (`setop.merge`) -/

def setOpSimplifyRule : Expansion where
  apply g n := match n with
    | .union true i j =>
      if isEmptyValues (prior g i) then .bypass j
      else if isEmptyValues (prior g j) then .bypass i
      else .keep n
    | .intersect all i j =>
      if all && i == j then .bypass i
      else if isEmptyValues (prior g i) then .bypass i
      else if isEmptyValues (prior g j) then .bypass j
      else .keep n
    | .minus all i j =>
      if i == j then .keep (.sort [] 0 (some 0) i)
      else if isEmptyValues (prior g i) then .bypass i
      else if all && isEmptyValues (prior g j) then .bypass i
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | union all i j =>
      cases all with
      | false => rfl
      | true =>
        dsimp only
        split
        · next hi =>
          have h0 := read_eq_nil_of_isEmptyValues db g i hi
          simp [Replacement.result, Replacement.bypass, Node.exec, setRows, h0]
        · split
          · next hj =>
            have h0 := read_eq_nil_of_isEmptyValues db g j hj
            simp [Replacement.result, Replacement.bypass, Node.exec, setRows, h0]
          · rfl
    | intersect all i j =>
      dsimp only
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [Replacement.result, Replacement.bypass, Node.exec, setRows, matchBag_self]
      · split
        · next hi =>
          have h0 := read_eq_nil_of_isEmptyValues db g i hi
          cases all <;> simp [Replacement.result, Replacement.bypass, Node.exec, setRows, h0,
            matchBag, List.eraseDups, List.eraseDups.loop]
        · split
          · next hj =>
            have h0 := read_eq_nil_of_isEmptyValues db g j hj
            simp [Replacement.result, Replacement.bypass, Node.exec, h0, matchBag_nil_right]
          · rfl
    | minus all i j =>
      dsimp only
      split
      · next h =>
        have hij : i = j := beq_iff_eq.mp h
        subst hij
        have hsort : (Replacement.keep (.sort [] 0 (some 0) i)).result db g = [] := by
          change limitRows (some 0) ((read (tables db g) i).drop 0) = []
          simp [limitRows]
        rw [hsort]
        cases all
        · simp [Node.exec, setRows, matchBag_distinct_self_minus]
        · simp [Node.exec, setRows, matchBag_self]
      · split
        · next hi =>
          have h0 := read_eq_nil_of_isEmptyValues db g i hi
          cases all <;> simp [Replacement.result, Replacement.bypass, Node.exec, setRows, h0,
            matchBag, List.eraseDups, List.eraseDups.loop]
        · split
          · next hcond =>
            simp only [Bool.and_eq_true] at hcond
            rcases hcond with ⟨rfl, hj⟩
            have h0 := read_eq_nil_of_isEmptyValues db g j hj
            simp [Replacement.result, Replacement.bypass, Node.exec, setRows, h0, matchBag_nil_right]
          · rfl
    | _ => rfl

/-! ## 2. Distinct absorption (`setop.distinct-absorption`) -/

/-- Absorb redundant branch `UNION DISTINCT` into an enclosing `UNION DISTINCT`,
`INTERSECT DISTINCT`, or `MINUS DISTINCT`, replacing the inner `UNION false` with `UNION true`. -/
def setOpDistinctAbsorptionRule : Expansion where
  apply g n := match n with
    | .union false i j =>
      match asUnionDistinct (prior g i) with
      | some (a, b) => { nodes := [.union false 0 (j + 1), .union true a b], output := 0 }
      | none =>
        match asUnionDistinct (prior g j) with
        | some (a, b) => { nodes := [.union false (i + 1) 0, .union true a b], output := 0 }
        | none => .keep n
    | .intersect false i j =>
      match asUnionDistinct (prior g i) with
      | some (a, b) => { nodes := [.intersect false 0 (j + 1), .union true a b], output := 0 }
      | none =>
        match asUnionDistinct (prior g j) with
        | some (a, b) => { nodes := [.intersect false (i + 1) 0, .union true a b], output := 0 }
        | none => .keep n
    | .minus false i j =>
      match asUnionDistinct (prior g i) with
      | some (a, b) => { nodes := [.minus false 0 (j + 1), .union true a b], output := 0 }
      | none =>
        match asUnionDistinct (prior g j) with
        | some (a, b) => { nodes := [.minus false (i + 1) 0, .union true a b], output := 0 }
        | none => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | union all i j =>
      cases all with
      | true => rfl
      | false =>
        dsimp only
        cases hi : asUnionDistinct (prior g i) with
        | some ab =>
          rcases ab with ⟨a, b⟩
          have h0 := read_of_asUnionDistinct db g i a b hi
          change ((read (tables db g) a ++ read (tables db g) b) ++ read (tables db g) j).eraseDups =
            (read (tables db g) i ++ read (tables db g) j).eraseDups
          rw [h0, setRows_false_append_left]
        | none =>
          cases hj : asUnionDistinct (prior g j) with
          | some ab =>
            rcases ab with ⟨a, b⟩
            have h0 := read_of_asUnionDistinct db g j a b hj
            change (read (tables db g) i ++ (read (tables db g) a ++ read (tables db g) b)).eraseDups =
              (read (tables db g) i ++ read (tables db g) j).eraseDups
            rw [h0, setRows_false_append_right]
          | none => rfl
    | intersect all i j =>
      cases all with
      | true => rfl
      | false =>
        dsimp only
        cases hi : asUnionDistinct (prior g i) with
        | some ab =>
          rcases ab with ⟨a, b⟩
          have h0 := read_of_asUnionDistinct db g i a b hi
          change matchBag true (read (tables db g) a ++ read (tables db g) b).eraseDups (read (tables db g) j) =
            matchBag true (read (tables db g) i).eraseDups (read (tables db g) j)
          rw [h0, eraseDups_idem]
        | none =>
          cases hj : asUnionDistinct (prior g j) with
          | some ab =>
            rcases ab with ⟨a, b⟩
            have h0 := read_of_asUnionDistinct db g j a b hj
            change matchBag true (read (tables db g) i).eraseDups (read (tables db g) a ++ read (tables db g) b) =
              matchBag true (read (tables db g) i).eraseDups (read (tables db g) j)
            rw [h0]
            exact matchBag_distinct_right_set_eq true _ (fun x => SetEq.mem_eraseDups.symm)
          | none => rfl
    | minus all i j =>
      cases all with
      | true => rfl
      | false =>
        dsimp only
        cases hi : asUnionDistinct (prior g i) with
        | some ab =>
          rcases ab with ⟨a, b⟩
          have h0 := read_of_asUnionDistinct db g i a b hi
          change matchBag false (read (tables db g) a ++ read (tables db g) b).eraseDups (read (tables db g) j) =
            matchBag false (read (tables db g) i).eraseDups (read (tables db g) j)
          rw [h0, eraseDups_idem]
        | none =>
          cases hj : asUnionDistinct (prior g j) with
          | some ab =>
            rcases ab with ⟨a, b⟩
            have h0 := read_of_asUnionDistinct db g j a b hj
            change matchBag false (read (tables db g) i).eraseDups (read (tables db g) a ++ read (tables db g) b) =
              matchBag false (read (tables db g) i).eraseDups (read (tables db g) j)
            rw [h0]
            exact matchBag_distinct_right_set_eq false _ (fun x => SetEq.mem_eraseDups.symm)
          | none => rfl
    | _ => rfl

/-! ## 3. Same-source filter intersection to single filter (`setop.to-filter`) -/

def setOpToFilterRule : Expansion where
  apply g n := match n with
    | .intersect true i j =>
      match asFilter (prior g i), asFilter (prior g j) with
      | some (p, k₁), some (q, k₂) =>
        if k₁ == k₂ then .keep (.filter (.and p q) k₁) else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | intersect all i j =>
      cases all with
      | false => rfl
      | true =>
        dsimp only
        cases hi : asFilter (prior g i) with
        | none => rfl
        | some pk₁ =>
          rcases pk₁ with ⟨p, k₁⟩
          cases hj : asFilter (prior g j) with
          | none => rfl
          | some qk₂ =>
            rcases qk₂ with ⟨q, k₂⟩
            dsimp only
            split
            · next h =>
              have hk : k₁ = k₂ := beq_iff_eq.mp h
              subst hk
              have h1 := read_of_asFilter db g i p k₁ hi
              have h2 := read_of_asFilter db g j q k₁ hj
              change (read (tables db g) k₁).filter (test (.and p q)) =
                matchBag true (read (tables db g) i) (read (tables db g) j)
              rw [h1, h2, matchBag_true_filter_same]
            · rfl
    | _ => rfl

/-! ## 4. Filter pushdown through all set operations (`setop.merge`) -/

def filterThroughSetOp : FilterRule where
  match? p
    | .union all i j => some [.union all 0 1, .filter p (i + 1), .filter p j]
    | .intersect all i j => some [.intersect all 0 1, .filter p (i + 1), .filter p j]
    | .minus all i j => some [.minus all 0 1, .filter p (i + 1), .filter p j]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case union all i j =>
      subst out
      cases all
      · change ((read (tables db g) i).filter (test p) ++ (read (tables db g) j).filter (test p)).eraseDups =
          ((read (tables db g) i ++ read (tables db g) j).eraseDups).filter (test p)
        rw [FilterLaws.filter_eraseDups, List.filter_append]
      · change (read (tables db g) i).filter (test p) ++ (read (tables db g) j).filter (test p) =
          (read (tables db g) i ++ read (tables db g) j).filter (test p)
        rw [List.filter_append]
    case intersect all i j =>
      subst out
      cases all
      · change matchBag true ((read (tables db g) i).filter (test p)).eraseDups ((read (tables db g) j).filter (test p)) =
          (matchBag true (read (tables db g) i).eraseDups (read (tables db g) j)).filter (test p)
        rw [matchBag_filter, FilterLaws.filter_eraseDups]
      · change matchBag true ((read (tables db g) i).filter (test p)) ((read (tables db g) j).filter (test p)) =
          (matchBag true (read (tables db g) i) (read (tables db g) j)).filter (test p)
        rw [matchBag_filter]
    case minus all i j =>
      subst out
      cases all
      · change matchBag false ((read (tables db g) i).filter (test p)).eraseDups ((read (tables db g) j).filter (test p)) =
          (matchBag false (read (tables db g) i).eraseDups (read (tables db g) j)).filter (test p)
        rw [matchBag_filter, FilterLaws.filter_eraseDups]
      · change matchBag false ((read (tables db g) i).filter (test p)) ((read (tables db g) j).filter (test p)) =
          (matchBag false (read (tables db g) i) (read (tables db g) j)).filter (test p)
        rw [matchBag_filter]

end DAG
end SummonDB
