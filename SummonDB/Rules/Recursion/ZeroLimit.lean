import SummonDB.Rewrite.Schema
import SummonDB.Semantics.Observation

namespace SummonDB.DAG

theorem iterateRows_zero (all : Bool) (seed : Table) (advance : Table → Table) :
    iterateRows all 0 seed advance = setRows all seed := by
  cases all <;> rfl

theorem Iteration.run_zero (spec : Iteration) (h : spec.limit = 0) (seed links : Table) :
    spec.run seed links = setRows spec.all seed := by
  unfold Iteration.run
  rw [h]
  exact iterateRows_zero spec.all seed _

theorem matchBag_true_of_nodup_subset :
    ∀ (xs ys : Table), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → matchBag true xs ys = xs
  | [], _, _, _ => rfl
  | x :: xs, ys, hnd, hsub => by
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hnd' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd
    have hcontains : ys.contains x = true :=
      List.contains_iff_exists_mem_beq.mpr ⟨x, hx, beq_self_eq_true x⟩
    simp only [matchBag, hcontains, beq_self_eq_true, ↓reduceIte]
    congr 1
    apply matchBag_true_of_nodup_subset xs (ys.erase x) hnd'.2
    intro z hz
    have hzx : z ≠ x := fun h => hnd'.1 (h ▸ hz)
    have hzys : z ∈ ys := hsub z (List.mem_cons_of_mem x hz)
    exact (List.mem_erase_of_ne hzx).mpr hzys

theorem matchBag_eraseDups_self (t : Table) :
    matchBag true t.eraseDups t = t.eraseDups :=
  matchBag_true_of_nodup_subset t.eraseDups t
    (SetEq.nodup_eraseDups t)
    (fun _ hx => SetEq.mem_eraseDups.mp hx)

/-- Reduce a `repeatUnion` whose iteration limit is zero.
    When `spec.all` is true, bypass directly to the seed producer `i` so shared seeds stay intact.
    When `spec.all` is false (DISTINCT semantics), emit `.intersect false i i`, which computes
    `seed.eraseDups` without mutating the shared seed, preserves the seed schema and cardinality
    upper bound, and drops the unused links input `j`. -/
def zeroLimitRule : Expansion where
  apply _ n := match n with
    | .repeatUnion spec i _ =>
      if spec.limit == 0 then
        if spec.all then .bypass i
        else .keep (.intersect false i i)
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · next hlim =>
        have h0 : spec.limit = 0 := eq_of_beq hlim
        split
        · next hall =>
          simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec,
            Iteration.run_zero spec h0, hall, setRows, ↓reduceIte]
        · next hall =>
          have hf : spec.all = false := Bool.eq_false_iff.mpr hall
          simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, read, List.getElem?_cons_zero, Option.getD_some,
            Node.exec, Iteration.run_zero spec h0, hf, setRows, Bool.false_eq_true, ↓reduceIte]
          exact matchBag_eraseDups_self (read (tables db g) i)
      · rfl
    | _ => rfl

/-- Graph-wide pass eliminating every zero-limit `repeatUnion`. -/
def zeroLimit : Pass := zeroLimitRule.toPass "zeroLimit"

/-- Targeted pass eliminating a zero-limit `repeatUnion` at one producer index (from oldest). -/
def zeroLimitAt (id : Nat) : Pass := zeroLimitRule.toPass s!"zeroLimit[{id}]" (some id)

theorem zeroLimitRule_preserves_all (db : DB) (atId : Option Nat) (g : Graph) (i : Nat) :
    let b := zeroLimitRule.rebuild atId g
    read (tables db b.graph) (b.translate i) = read (tables db g) i :=
  zeroLimitRule.correct db atId g i

theorem zeroLimit_equivalent (g : Graph) : Equivalent (zeroLimit.apply g) g :=
  fun db => zeroLimit.sound db g

theorem step_zeroLimit_equivalent (g : Graph) : Equivalent (step zeroLimit g) g :=
  fun db => step_sound zeroLimit g db

private theorem repeatUnion_schema_eq_seed (sources : Schemas) (get : Nat → Option Schema)
    (spec : Iteration) (i j : Nat)
    (h : ((Node.repeatUnion spec i j).schema sources get).isSome = true) :
    get i = (Node.repeatUnion spec i j).schema sources get := by
  cases hsi : get i with
  | none =>
    simp [Node.schema, hsi] at h
  | some s =>
    cases hsj : get j with
    | none =>
      simp [Node.schema, hsi, hsj] at h
    | some sj =>
      simp only [Node.schema, hsi, hsj, Option.bind_some, bind, Option.bind] at h ⊢
      by_cases hg : (spec.condition.validFor (s ++ sj) &&
          (spec.project.mapM (Expr.type? (s ++ sj)) == some s)) = true
      · simp [guard, hg]
      · simp [guard, hg] at h


theorem zeroLimit_typed : zeroLimitRule.Typed := by
  intro src g n hv hs
  cases n with
  | repeatUnion spec i j =>
    simp only [zeroLimitRule]
    split
    · simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
        Bool.and_true, decide_eq_true_eq] at hv
      rw [tabulate, List.all_cons, Bool.and_eq_true] at hs
      have eq := repeatUnion_schema_eq_seed src _ spec i j hs.1
      split
      · exact ⟨hv.2, hv.1.1, hs.2, eq⟩
      · have he : (Node.intersect false i i).schema src (read (tabulate (Node.schema src) g)) =
            (Node.repeatUnion spec i j).schema src (read (tabulate (Node.schema src) g)) := by
          rw [← eq]
          cases h : read (tabulate (Node.schema src) g) i <;> simp [Node.schema, h]
        refine ⟨?_, Nat.zero_lt_succ _, ?_, he⟩
        · simp [Replacement.keep, valid, Node.refs, hv.2, hv.1.1]
        · simp only [Replacement.keep, List.cons_append, List.nil_append, tabulate,
            List.all_cons, Bool.and_eq_true, he]
          exact hs
    · exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs

theorem zeroLimit_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (zeroLimit.apply g) = some s :=
  zeroLimit_typed.validate_apply "zeroLimit" none sources g s h

theorem step_zeroLimit_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (step zeroLimit g) = some s :=
  step_validate _ _ _ _ (zeroLimit_validate _ _ _ h)

theorem zeroLimitAt_validate (id : Nat) (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) :
    validate sources ((zeroLimitAt id).apply g) = some s :=
  zeroLimit_typed.validate_apply s!"zeroLimit[{id}]" (some id) sources g s h

theorem step_zeroLimitAt_validate (id : Nat) (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) :
    validate sources (step (zeroLimitAt id) g) = some s :=
  step_validate _ _ _ _ (zeroLimitAt_validate id _ _ _ h)

end SummonDB.DAG
