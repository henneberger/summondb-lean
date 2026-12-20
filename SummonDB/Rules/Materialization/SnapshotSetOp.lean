import SummonDB.Metadata.Constraints.Empty
import SummonDB.Metadata.Facts
import SummonDB.Rules.Predicate.Conditions
import SummonDB.Rules.Recursion.Laws
import SummonDB.DAG.Inputs
import SummonDB.Rewrite.Schema

namespace SummonDB.Rules.Materialization
open SummonDB.DAG

/-!
# Certified Snapshot Validity and Set-Operation Flattening / Reuse Rules

1. `snapshotSimplifyRule` (`materialize.snapshot`):
   - Collapses idempotent nested snapshots `snapshot a b t (snapshot a b t i)` → `.bypass inner`.
   - Eliminates degenerate empty-interval snapshots `snapshot a a t i` → `.filter (.const false) i`.
   - Bypasses snapshots over provably empty producers (`refinedCardProperty`).
   - Preserves distinct timestamps (`t₁ ≠ t₂`) across roots (stale-view safety).
2. `setOpReuseRule` (`merge.setop-reuse`):
   - `intersect true i i` → `.bypass i` (unconditionally exact on all bags with duplicates/NULLs).
   - `intersect false i i` → `.bypass i` when `i` is `Nodup`.
   - `union false i i` → `.bypass i` when `i` is `Nodup`.
   - `minus _ i i` → `.filter (.const false) i` (always empty, preserves schema).
   - Empty-operand elimination for `union`, `minus`, and `intersect`.
   - `merge.setop-flatten`: strips redundant inner `eraseDups` in `union false (union false a b) c`
     and `union false a (union false b c)` using exact-order `eraseDups_append_left/right`.
-/

private def cardBounds := refinedCardProperty predUnsatisfiable predUnsatisfiable_sound
private def facts := cardBounds.prod nodupTableProperty

/-! ## Core Exact-Order Lemmas for `snapshot` and `matchBag` -/

private def snapPred (a b : Nat) (t : Cell) (r : Row) : Bool :=
  (Row.atCol r a |>.compare? t).any (· != .gt) &&
  ((Row.atCol r b == .null) || (Row.atCol r b |>.compare? t) == some .gt)

theorem snapPred_same_col_false (a : Nat) (t : Cell) (r : Row) :
    snapPred a a t r = false := by
  unfold snapPred
  cases hc : (Row.atCol r a).compare? t with
  | none => simp
  | some ord =>
    cases hnull : (Row.atCol r a == .null) with
    | true =>
      have heq : Row.atCol r a = .null := eq_of_beq hnull
      rw [heq] at hc
      cases t with
      | scalar x => cases x <;> simp [Cell.compare?, Cell.null] at hc
      | array _ | record _ | map _ => simp [Cell.compare?, Cell.null] at hc
    | false =>
      cases ord <;> simp

theorem filter_idempotent {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).filter p = xs.filter p := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  cases p x <;> rfl

theorem matchBag_true_self : ∀ (xs : Table), matchBag true xs xs = xs
  | [] => rfl
  | x :: xs => by
    simp only [matchBag, List.contains_cons, beq_self_eq_true, Bool.true_or,
      List.erase_cons_head, ↓reduceIte]
    exact congrArg (x :: ·) (matchBag_true_self xs)

theorem matchBag_false_self : ∀ (xs : Table), matchBag false xs xs = []
  | [] => rfl
  | x :: xs => by
    simp only [matchBag, List.contains_cons, beq_self_eq_true, Bool.true_or,
      List.erase_cons_head, Bool.true_eq_false, ↓reduceIte]
    exact matchBag_false_self xs

private theorem matchBag_false_of_nodup_subset :
    ∀ (xs ys : Table), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → matchBag false xs ys = []
  | [], _, _, _ => rfl
  | x :: xs, ys, hnd, hsub => by
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have hcont : ys.contains x = true := List.contains_iff_mem.mpr hx
    simp only [matchBag, hcont, Bool.true_eq_false, ↓reduceIte]
    apply matchBag_false_of_nodup_subset xs (ys.erase x) hnd'.2
    intro z hz
    have hzx : z ≠ x := fun h => hnd'.1 (h ▸ hz)
    exact (List.mem_erase_of_ne hzx).mpr (hsub z (List.mem_cons_of_mem x hz))

theorem matchBag_false_eraseDups_self (t : Table) :
    matchBag false t.eraseDups t = [] :=
  matchBag_false_of_nodup_subset t.eraseDups t
    (SetEq.nodup_eraseDups t) (fun _ hx => SetEq.mem_eraseDups.mp hx)

theorem matchBag_true_nil_right : ∀ (xs : Table), matchBag true xs [] = []
  | [] => rfl
  | x :: xs => by simp [matchBag, matchBag_true_nil_right xs]

theorem matchBag_false_nil_right : ∀ (xs : Table), matchBag false xs [] = xs
  | [] => rfl
  | x :: xs => by simp [matchBag, matchBag_false_nil_right xs]

private theorem prior_valid_refs_lt :
    ∀ (g : Graph) (k : Nat), valid g = true → k < g.length →
      (prior g k).refs.all (· < g.length) = true
  | [], _, _, hk => by cases hk
  | _ :: g, 0, hv, _ => by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
      Function.comp_apply, decide_eq_true_eq]
    intro i hi
    exact Nat.succ_lt_succ (hv.1 i hi)
  | _ :: g, k + 1, hv, hk => by
    simp only [valid, Bool.and_eq_true] at hv
    have ih := prior_valid_refs_lt g k hv.2 (Nat.lt_of_succ_lt_succ hk)
    simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
      Function.comp_apply, decide_eq_true_eq] at ih ⊢
    intro i hi
    exact Nat.succ_lt_succ (ih i hi)

private theorem prior_schema_lt (src : Schemas) :
    ∀ (g : Graph) (k : Nat), k < g.length →
      (prior g k).schema src (DAG.read (tabulate (Node.schema src) g)) =
        DAG.read (tabulate (Node.schema src) g) k
  | [], _, hk => by cases hk
  | _ :: g, 0, _ => by
    simp only [prior, Node.shift, node_schema_mapRefs, tabulate, DAG.read,
      List.getElem?_cons_zero, Option.getD_some]
    rfl
  | _ :: g, k + 1, hk => by
    simp only [prior, Node.shift, node_schema_mapRefs, tabulate, read_cons]
    exact prior_schema_lt src g k (Nat.lt_of_succ_lt_succ hk)

/-! ## 1. Snapshot Simplification (`materialize.snapshot`) -/

/-- Simplify redundant, degenerate, or empty-input `snapshot` nodes while preserving
    distinct timestamps across roots (preventing stale-view merging). -/
def snapshotSimplifyRule : Expansion where
  apply g n := match n with
    | .snapshot a b t k =>
      if (DAG.read (tabulate cardBounds.derive g) k).isEmpty then .bypass k
      else if a == b then .keep (.filter (.const false) k)
      else match prior g k with
        | .snapshot a' b' t' _ =>
          if a == a' && b == b' && t == t' then .bypass k else .keep n
        | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | snapshot a b t k =>
      dsimp only
      split
      · next hempty =>
        have hnil := CardBound.eq_nil_of_isEmpty hempty (cardBounds.correct db trivial g k)
        simp [Replacement.result, Replacement.bypass, Node.exec, hnil]
      · split
        · next _ hab =>
          have heq : a = b := eq_of_beq hab
          subst heq
          change (DAG.read (tables db g) k).filter (test (.const false)) =
            (DAG.read (tables db g) k).filter (snapPred a a t)
          have h1 : (DAG.read (tables db g) k).filter (test (.const false)) = [] := by
            simp [test, Pred.eval, Truth.accept]
          have h2 : (DAG.read (tables db g) k).filter (snapPred a a t) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro r _
            simp [snapPred_same_col_false]
          rw [h1, h2]
        · cases hpr : prior g k with
          | snapshot a' b' t' inner =>
            simp only [hpr]
            split
            · next hsame =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hsame
              rcases hsame with ⟨⟨rfl, rfl⟩, rfl⟩
              have hpk : DAG.read (tables db g) k =
                  (DAG.read (tables db g) inner).filter (snapPred a b t) := by
                rw [← prior_exec db g k, hpr]
                rfl
              change DAG.read (tables db g) k = (DAG.read (tables db g) k).filter (snapPred a b t)
              rw [hpk, filter_idempotent]
            · rfl
          | _ => simp only [hpr]; rfl
    | _ => rfl

private theorem snapshot_schema_eq_input (src : Schemas) (get : Nat → Option Schema)
    (a b : Nat) (t : Cell) (k : Nat)
    (h : ((Node.snapshot a b t k).schema src get).isSome = true) :
    get k = (Node.snapshot a b t k).schema src get := by
  cases hsk : get k with
  | none => simp [Node.schema, hsk] at h
  | some s =>
    cases hsa : s[a]? with
    | none => simp [Node.schema, hsk, hsa] at h
    | some ty =>
      simp only [Node.schema, hsk, hsa, Option.bind_some, bind, Option.bind] at h ⊢
      by_cases hg : (ty.ordered && ty.accepts t && (s[b]? == some ty) && (t != .null)) = true
      · simp [guard, hg]
      · simp [guard, hg] at h

theorem snapshotSimplify_typed : snapshotSimplifyRule.Typed := by
  intro src g n hv hs
  cases n with
  | snapshot a b t k =>
    have hv' := hv
    have hs' := hs
    simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq] at hv'
    rw [tabulate, List.all_cons, Bool.and_eq_true] at hs'
    have hsk := snapshot_schema_eq_input src _ a b t k hs'.1
    simp only [snapshotSimplifyRule]
    split
    · exact ⟨hv'.2, hv'.1, hs'.2, hsk⟩
    · split
      · have hfilt : (Node.filter (.const false) k).schema src (DAG.read (tabulate (Node.schema src) g)) =
            (Node.snapshot a b t k).schema src (DAG.read (tabulate (Node.schema src) g)) := by
          rw [← hsk]
          cases h : DAG.read (tabulate (Node.schema src) g) k with
          | none => simp [Node.schema, h]
          | some s => simp [Node.schema, Pred.validFor, guard, h]
        refine ⟨?_, Nat.zero_lt_succ _, ?_, hfilt⟩
        · simp [Replacement.keep, valid, Node.refs, hv'.1, hv'.2]
        · simp only [Replacement.keep, List.cons_append, List.nil_append, tabulate,
            List.all_cons, Bool.and_eq_true, hfilt]
          exact hs'
      · cases hpr : prior g k with
        | snapshot a' b' t' inner =>
          simp only [hpr]
          split
          · exact ⟨hv'.2, hv'.1, hs'.2, hsk⟩
          · exact Replacement.keep_typed _ _ _ hv hs
        | _ =>
          simp only [hpr]
          exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs

def snapshotSimplify : Pass := snapshotSimplifyRule.toPass "materialize.snapshot"

theorem snapshotSimplify_equivalent (g : Graph) : Equivalent (snapshotSimplify.apply g) g :=
  fun db => snapshotSimplify.sound db g

theorem snapshotSimplify_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (snapshotSimplify.apply g) = some s :=
  snapshotSimplify_typed.validate_apply "materialize.snapshot" none sources g s h

/-! ## 2. Set-Operation Idempotence, Empty Elimination & Flattening (`merge.setop-flatten`) -/

/-- Certified set-operation simplification and flattening:
    - `intersect true i i` → `.bypass i`
    - `intersect false i i` / `union false i i` → `.bypass i` when `i` is `Nodup`
    - `minus _ i i` → `.filter (.const false) i`
    - Empty-operand elimination for `union`, `intersect`, `minus`
    - Strips redundant inner `eraseDups` in `union false (union false a b) j` and
      `union false i (union false a b)` (exact order preserved). -/
def setOpReuseRule : Expansion where
  apply g n :=
    let cache := tabulate facts.derive g
    match n with
    | .intersect all i j =>
      let fi := DAG.read cache i
      let fj := DAG.read cache j
      if fi.1.isEmpty then .bypass i
      else if fj.1.isEmpty then .bypass j
      else if i == j && (all || fi.2) then .bypass i
      else .keep n
    | .minus all i j =>
      let fi := DAG.read cache i
      let fj := DAG.read cache j
      if fi.1.isEmpty then .bypass i
      else if i == j then .keep (.filter (.const false) i)
      else if fj.1.isEmpty && (all || fi.2) then .bypass i
      else .keep n
    | .union all i j =>
      let fi := DAG.read cache i
      let fj := DAG.read cache j
      if fi.1.isEmpty && (all || fj.2) then .bypass j
      else if fj.1.isEmpty && (all || fi.2) then .bypass i
      else if !all && i == j && fi.2 then .bypass i
      else if !all then
        match prior g i with
        | .union false a b =>
          { nodes := [.union false 0 (j + 1), .union true a b], output := 0 }
        | _ =>
          match prior g j with
          | .union false a b =>
            { nodes := [.union false (i + 1) 0, .union true a b], output := 0 }
          | _ => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    have hcard := fun k => cardBounds.correct db trivial g k
    have hnd := fun k => nodupTableProperty.correct db trivial g k
    cases n with
    | intersect all i j =>
      simp only [facts, Property.read_prod]
      split
      · next hei =>
        have hnil := CardBound.eq_nil_of_isEmpty hei (hcard i)
        cases all <;> simp [Replacement.result, Replacement.bypass, Node.exec, hnil, setRows, matchBag, eraseDups_nil]
      · split
        · next _ hej =>
          have hnil := CardBound.eq_nil_of_isEmpty hej (hcard j)
          simp [Replacement.result, Replacement.bypass, Node.exec, hnil, matchBag_true_nil_right]
        · split
          · next _ _ hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨rfl, hok⟩
            simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, setRows]
            cases all with
            | true => exact (matchBag_true_self _).symm
            | false =>
              simp only [Bool.false_or] at hok
              simp only [Bool.false_eq_true, ↓reduceIte, eraseDups_eq_self_of_nodup (hnd i hok)]
              exact (matchBag_true_self _).symm
          · rfl
    | minus all i j =>
      simp only [facts, Property.read_prod]
      split
      · next hei =>
        have hnil := CardBound.eq_nil_of_isEmpty hei (hcard i)
        cases all <;> simp [Replacement.result, Replacement.bypass, Node.exec, hnil, setRows, matchBag, eraseDups_nil]
      · split
        · next _ hij =>
          have heq : i = j := eq_of_beq hij
          subst heq
          change (DAG.read (tables db g) i).filter (test (.const false)) =
            matchBag false (setRows all (DAG.read (tables db g) i)) (DAG.read (tables db g) i)
          have hfilt : (DAG.read (tables db g) i).filter (test (.const false)) = [] := by
            simp [test, Pred.eval, Truth.accept]
          rw [hfilt]
          cases all with
          | true => exact (matchBag_false_self _).symm
          | false => exact (matchBag_false_eraseDups_self _).symm
        · split
          · next _ _ hcond =>
            simp only [Bool.and_eq_true] at hcond
            have hnil := CardBound.eq_nil_of_isEmpty hcond.1 (hcard j)
            simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, hnil,
              matchBag_false_nil_right, setRows]
            cases all with
            | true => rfl
            | false =>
              simp only [Bool.false_or] at hcond
              simp only [Bool.false_eq_true, ↓reduceIte, eraseDups_eq_self_of_nodup (hnd i hcond.2)]
          · rfl
    | union all i j =>
      simp only [facts, Property.read_prod]
      split
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        have hnil := CardBound.eq_nil_of_isEmpty hcond.1 (hcard i)
        simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, hnil,
          List.nil_append, setRows]
        cases all with
        | true => rfl
        | false =>
          simp only [Bool.false_or] at hcond
          simp only [Bool.false_eq_true, ↓reduceIte, eraseDups_eq_self_of_nodup (hnd j hcond.2)]
      · split
        · next _ hcond =>
          simp only [Bool.and_eq_true] at hcond
          have hnil := CardBound.eq_nil_of_isEmpty hcond.1 (hcard j)
          simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, hnil,
            List.append_nil, setRows]
          cases all with
          | true => rfl
          | false =>
            simp only [Bool.false_or] at hcond
            simp only [Bool.false_eq_true, ↓reduceIte, eraseDups_eq_self_of_nodup (hnd i hcond.2)]
        · split
          · next _ _ hcond =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
            rcases hcond with ⟨⟨rfl, rfl⟩, hndi⟩
            simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, setRows,
              Bool.false_eq_true, ↓reduceIte]
            rw [eraseDups_append_self, eraseDups_eq_self_of_nodup (hnd i hndi)]
          · split
            · next _ _ _ hnotall =>
              have hf : all = false := by cases all <;> simp_all
              subst hf
              cases hpi : prior g i with
              | union uall a b =>
                cases uall with
                | false =>
                  simp only [hpi]
                  have hi_eq : DAG.read (tables db g) i =
                      (DAG.read (tables db g) a ++ DAG.read (tables db g) b).eraseDups := by
                    rw [← prior_exec db g i, hpi]
                    rfl
                  change ((DAG.read (tables db g) a ++ DAG.read (tables db g) b) ++
                      DAG.read (tables db g) j).eraseDups =
                    (DAG.read (tables db g) i ++ DAG.read (tables db g) j).eraseDups
                  rw [hi_eq, Rules.Recursion.eraseDups_append_left]
                | true =>
                  simp only [hpi]
                  cases hpj : prior g j with
                  | union uall2 a2 b2 =>
                    cases uall2 with
                    | false =>
                      simp only [hpj]
                      have hj_eq : DAG.read (tables db g) j =
                          (DAG.read (tables db g) a2 ++ DAG.read (tables db g) b2).eraseDups := by
                        rw [← prior_exec db g j, hpj]
                        rfl
                      change (DAG.read (tables db g) i ++
                          (DAG.read (tables db g) a2 ++ DAG.read (tables db g) b2)).eraseDups =
                        (DAG.read (tables db g) i ++ DAG.read (tables db g) j).eraseDups
                      rw [hj_eq, Rules.Recursion.eraseDups_append_right]
                    | true => simp only [hpj]; rfl
                  | _ => simp only [hpj]; rfl
              | _ =>
                simp only [hpi]
                cases hpj : prior g j with
                | union uall2 a2 b2 =>
                  cases uall2 with
                  | false =>
                    simp only [hpj]
                    have hj_eq : DAG.read (tables db g) j =
                        (DAG.read (tables db g) a2 ++ DAG.read (tables db g) b2).eraseDups := by
                      rw [← prior_exec db g j, hpj]
                      rfl
                    change (DAG.read (tables db g) i ++
                        (DAG.read (tables db g) a2 ++ DAG.read (tables db g) b2)).eraseDups =
                      (DAG.read (tables db g) i ++ DAG.read (tables db g) j).eraseDups
                    rw [hj_eq, Rules.Recursion.eraseDups_append_right]
                  | true => simp only [hpj]; rfl
                | _ => simp only [hpj]; rfl
            · rfl
    | _ => rfl

private theorem setop_schemas_eq (src : Schemas) (get : Nat → Option Schema)
    {n : Node} {i j : Nat}
    (hn : n = .union all i j ∨ n = .intersect all i j ∨ n = .minus all i j)
    (h : (n.schema src get).isSome = true) :
    get i = n.schema src get ∧ get j = n.schema src get := by
  rcases hn with rfl | rfl | rfl <;> (
    cases hsi : get i with
    | none => simp [Node.schema, hsi] at h
    | some si =>
      cases hsj : get j with
      | none => simp [Node.schema, hsi, hsj] at h
      | some sj =>
        simp only [Node.schema, hsi, hsj, Option.bind_some, bind, Option.bind] at h ⊢
        by_cases heq : (si == sj) = true
        · have hs : si = sj := eq_of_beq heq
          subst hs
          simp [guard]
        · simp [guard, heq] at h)

theorem setOpReuse_typed : setOpReuseRule.Typed := by
  intro src g n hv hs
  have hv' := hv
  have hs' := hs
  cases n with
  | intersect all i j =>
    simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq] at hv'
    rw [tabulate, List.all_cons, Bool.and_eq_true] at hs'
    have ⟨hsi, hsj⟩ := setop_schemas_eq src _ (Or.inr (Or.inl rfl)) hs'.1
    simp only [setOpReuseRule]
    split
    · exact ⟨hv'.2, hv'.1.1, hs'.2, hsi⟩
    · split
      · exact ⟨hv'.2, hv'.1.2, hs'.2, hsj⟩
      · split
        · exact ⟨hv'.2, hv'.1.1, hs'.2, hsi⟩
        · exact Replacement.keep_typed _ _ _ hv hs
  | minus all i j =>
    simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq] at hv'
    rw [tabulate, List.all_cons, Bool.and_eq_true] at hs'
    have ⟨hsi, _⟩ := setop_schemas_eq src _ (Or.inr (Or.inr rfl)) hs'.1
    simp only [setOpReuseRule]
    split
    · exact ⟨hv'.2, hv'.1.1, hs'.2, hsi⟩
    · split
      · have hfilt : (Node.filter (.const false) i).schema src (DAG.read (tabulate (Node.schema src) g)) =
            (Node.minus all i j).schema src (DAG.read (tabulate (Node.schema src) g)) := by
          rw [← hsi]
          cases h : DAG.read (tabulate (Node.schema src) g) i with
          | none => simp [Node.schema, h]
          | some s => simp [Node.schema, Pred.validFor, guard, h]
        refine ⟨?_, Nat.zero_lt_succ _, ?_, hfilt⟩
        · simp [Replacement.keep, valid, Node.refs, hv'.1.1, hv'.2]
        · simp only [Replacement.keep, List.cons_append, List.nil_append, tabulate,
            List.all_cons, Bool.and_eq_true, hfilt]
          exact hs'
      · split
        · exact ⟨hv'.2, hv'.1.1, hs'.2, hsi⟩
        · exact Replacement.keep_typed _ _ _ hv hs
  | union all i j =>
    simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq] at hv'
    rw [tabulate, List.all_cons, Bool.and_eq_true] at hs'
    have ⟨hsi, hsj⟩ := setop_schemas_eq src _ (Or.inl rfl) hs'.1
    have hflatLeft : ∀ (a b : Nat), all = false → prior g i = .union false a b →
        ({ nodes := [.union false 0 (j + 1), .union true a b], output := 0 } : Replacement).Typed
          src g (.union all i j) := by
      intro a b hall hpi
      subst hall
      have hrefs := prior_valid_refs_lt g i hv'.2 hv'.1.1
      rw [hpi] at hrefs
      simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hrefs
      have hps := prior_schema_lt src g i hv'.1.1
      rw [hpi] at hps
      have hinner_eq : (Node.union true a b).schema src (DAG.read (tabulate (Node.schema src) g)) =
          (Node.union false a b).schema src (DAG.read (tabulate (Node.schema src) g)) := rfl
      have hinner : (Node.union true a b).schema src (DAG.read (tabulate (Node.schema src) g)) =
          (Node.union false i j).schema src (DAG.read (tabulate (Node.schema src) g)) := by
        rw [hinner_eq, hps, hsi]
      have houter : (Node.union false 0 (j + 1)).schema src
          (DAG.read (tabulate (Node.schema src) (.union true a b :: g))) =
          (Node.union false i j).schema src (DAG.read (tabulate (Node.schema src) g)) := by
        cases hu : (Node.union false i j).schema src (DAG.read (tabulate (Node.schema src) g)) with
        | none => simp [hu] at hs'
        | some s =>
          have h0 : DAG.read (tabulate (Node.schema src) (.union true a b :: g)) 0 = some s := by
            change (Node.union true a b).schema src (DAG.read (tabulate (Node.schema src) g)) = some s
            rw [hinner, hu]
          have hj1 : DAG.read (tabulate (Node.schema src) (.union true a b :: g)) (j + 1) = some s := by
            change DAG.read (tabulate (Node.schema src) g) j = some s
            rw [hsj, hu]
          simp [Node.schema, h0, hj1, guard]
      refine ⟨?_, Nat.zero_lt_succ _, ?_, ?_⟩
      · simp [valid, Node.refs, hrefs.1, hrefs.2, hv'.1.2, hv'.2]
      · simp only [List.cons_append, List.nil_append, tabulate, List.all_cons, Bool.and_eq_true]
        refine ⟨?_, ?_, hs'.2⟩
        · change ((Node.union false 0 (j + 1)).schema src
            (DAG.read (tabulate (Node.schema src) (.union true a b :: g)))).isSome = true
          rw [houter]; exact hs'.1
        · rw [hinner]; exact hs'.1
      · exact houter
    have hflatRight : ∀ (a b : Nat), all = false → prior g j = .union false a b →
        ({ nodes := [.union false (i + 1) 0, .union true a b], output := 0 } : Replacement).Typed
          src g (.union all i j) := by
      intro a b hall hpj
      subst hall
      have hrefs := prior_valid_refs_lt g j hv'.2 hv'.1.2
      rw [hpj] at hrefs
      simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hrefs
      have hps := prior_schema_lt src g j hv'.1.2
      rw [hpj] at hps
      have hinner_eq : (Node.union true a b).schema src (DAG.read (tabulate (Node.schema src) g)) =
          (Node.union false a b).schema src (DAG.read (tabulate (Node.schema src) g)) := rfl
      have hinner : (Node.union true a b).schema src (DAG.read (tabulate (Node.schema src) g)) =
          (Node.union false i j).schema src (DAG.read (tabulate (Node.schema src) g)) := by
        rw [hinner_eq, hps, hsj]
      have houter : (Node.union false (i + 1) 0).schema src
          (DAG.read (tabulate (Node.schema src) (.union true a b :: g))) =
          (Node.union false i j).schema src (DAG.read (tabulate (Node.schema src) g)) := by
        cases hu : (Node.union false i j).schema src (DAG.read (tabulate (Node.schema src) g)) with
        | none => simp [hu] at hs'
        | some s =>
          have h0 : DAG.read (tabulate (Node.schema src) (.union true a b :: g)) 0 = some s := by
            change (Node.union true a b).schema src (DAG.read (tabulate (Node.schema src) g)) = some s
            rw [hinner, hu]
          have hi1 : DAG.read (tabulate (Node.schema src) (.union true a b :: g)) (i + 1) = some s := by
            change DAG.read (tabulate (Node.schema src) g) i = some s
            rw [hsi, hu]
          simp [Node.schema, h0, hi1, guard]
      refine ⟨?_, Nat.zero_lt_succ _, ?_, ?_⟩
      · simp [valid, Node.refs, hrefs.1, hrefs.2, hv'.1.1, hv'.2]
      · simp only [List.cons_append, List.nil_append, tabulate, List.all_cons, Bool.and_eq_true]
        refine ⟨?_, ?_, hs'.2⟩
        · change ((Node.union false (i + 1) 0).schema src
            (DAG.read (tabulate (Node.schema src) (.union true a b :: g)))).isSome = true
          rw [houter]; exact hs'.1
        · rw [hinner]; exact hs'.1
      · exact houter
    simp only [setOpReuseRule]
    split
    · exact ⟨hv'.2, hv'.1.2, hs'.2, hsj⟩
    · split
      · exact ⟨hv'.2, hv'.1.1, hs'.2, hsi⟩
      · split
        · exact ⟨hv'.2, hv'.1.1, hs'.2, hsi⟩
        · split
          · next _ _ _ hnotall =>
            have hf : all = false := by cases all <;> simp_all
            cases hpi : prior g i with
            | union uall a b =>
              cases uall with
              | false =>
                simp only [hpi]
                exact hflatLeft a b hf hpi
              | true =>
                simp only [hpi]
                cases hpj : prior g j with
                | union uall2 a2 b2 =>
                  cases uall2 with
                  | false => simp only [hpj]; exact hflatRight a2 b2 hf hpj
                  | true => simp only [hpj]; exact Replacement.keep_typed _ _ _ hv hs
                | _ => simp only [hpj]; exact Replacement.keep_typed _ _ _ hv hs
            | _ =>
              simp only [hpi]
              cases hpj : prior g j with
              | union uall2 a2 b2 =>
                cases uall2 with
                | false => simp only [hpj]; exact hflatRight a2 b2 hf hpj
                | true => simp only [hpj]; exact Replacement.keep_typed _ _ _ hv hs
              | _ => simp only [hpj]; exact Replacement.keep_typed _ _ _ hv hs
          · exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs

def setOpReuse : Pass := setOpReuseRule.toPass "merge.setopReuse"

theorem setOpReuse_equivalent (g : Graph) : Equivalent (setOpReuse.apply g) g :=
  fun db => setOpReuse.sound db g

theorem setOpReuse_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (setOpReuse.apply g) = some s :=
  setOpReuse_typed.validate_apply "merge.setopReuse" none sources g s h

/-! ## Adversarial Counterexamples to Missing Premises -/

/-- Counterexample (stale view): two snapshots with different `asOf` timestamps
    produce different tables and MUST NOT be merged. -/
theorem snapshot_stale_view_counterexample :
    let rows : Table := [[1, 5], [6, 10]]
    rows.filter (snapPred 0 1 3) ≠ rows.filter (snapPred 0 1 7) := by
  decide

/-- Counterexample: `union false i i` cannot bypass `i` when `i` has duplicates. -/
theorem union_distinct_dup_not_bypass_counterexample :
    setRows false (([[1], [1]] : Table) ++ [[1], [1]]) ≠ [[1], [1]] := by
  decide

/-- Counterexample: `union true` is NOT commutative under exact ordered semantics. -/
theorem union_comm_not_exact_counterexample :
    setRows true (([[1]] : Table) ++ [[2]]) ≠ setRows true (([[2]] : Table) ++ [[1]]) := by
  decide

end SummonDB.Rules.Materialization
