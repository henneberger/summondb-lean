import SummonDB.Metadata.Constraints.Empty
import SummonDB.Rules.Predicate.Conditions
import SummonDB.Rules.Recursion.Laws
import SummonDB.DAG.Inputs
import SummonDB.Rewrite.Schema

namespace SummonDB.Rules.Recursion
open SummonDB.DAG

/-!
# Certified Recursive Simplification Rules

1. `emptySeedRule` (`rec.empty-seed`): eliminates `repeatUnion spec i j` when `seed` is
   provably empty via `refinedCardProperty`, bypassing directly to `i` and pruning `j`.
2. `unrollOneRule` (`rec.unroll`): unrolls any 1-step `repeatUnion` (`spec.limit = 1`,
   both `ALL` and `DISTINCT`) into `.union spec.all i (.project spec.project (.join .inner spec.condition i j))`,
   preserving exact order, multiplicities, NULLs, and schemas.
3. `predPushdownRule` (`rec.pred-pushdown`): pushes a step-invariant outer filter `.filter p k`
   across a `.repeatUnion` fixed-point boundary into the seed while leaving the original
   `repeatUnion` intact for any unrelated sibling consumers.
-/

private def cardBounds := refinedCardProperty predUnsatisfiable predUnsatisfiable_sound

private theorem repeatUnion_schema_eq_seed (sources : Schemas) (get : Nat → Option Schema)
    (spec : Iteration) (i j : Nat)
    (h : ((Node.repeatUnion spec i j).schema sources get).isSome = true) :
    get i = (Node.repeatUnion spec i j).schema sources get := by
  cases hsi : get i with
  | none => simp [Node.schema, hsi] at h
  | some s =>
    cases hsj : get j with
    | none => simp [Node.schema, hsi, hsj] at h
    | some sj =>
      simp only [Node.schema, hsi, hsj, Option.bind_some, bind, Option.bind] at h ⊢
      by_cases hg : (spec.condition.validFor (s ++ sj) &&
          (spec.project.mapM (Expr.type? (s ++ sj)) == some s)) = true
      · simp [guard, hg]
      · simp [guard, hg] at h

/-! ## 1. Empty-Seed Recursion Elimination -/

/-- Bypass `repeatUnion spec i j` directly to `i` for nonzero limits when `i` is provably empty. -/
def emptySeedRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i _ =>
      if spec.limit != 0 && (DAG.read (tabulate cardBounds.derive g) i).isEmpty then .bypass i
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · next hempty =>
        simp only [Bool.and_eq_true] at hempty
        have hnil := CardBound.eq_nil_of_isEmpty hempty.2 (cardBounds.correct db trivial g i)
        simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec,
          Iteration.run, hnil, iterateRows_nil_seed]
      · rfl
    | _ => rfl

theorem emptySeed_typed : emptySeedRule.Typed := by
  intro src g n hv hs
  cases n with
  | repeatUnion spec i j =>
    simp only [emptySeedRule]
    split
    · simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
        Bool.and_true, decide_eq_true_eq] at hv
      rw [tabulate, List.all_cons, Bool.and_eq_true] at hs
      exact ⟨hv.2, hv.1.1, hs.2, repeatUnion_schema_eq_seed src _ spec i j hs.1⟩
    · exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs

def emptySeed : Pass := emptySeedRule.toPass "recursive.emptySeed"

theorem emptySeed_equivalent (g : Graph) : Equivalent (emptySeed.apply g) g :=
  fun db => emptySeed.sound db g

theorem emptySeed_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (emptySeed.apply g) = some s :=
  emptySeed_typed.validate_apply "recursive.emptySeed" none sources g s h

/-! ## 2. 1-Step Bounded Unrolling (`rec.unroll`) -/

/-- Unroll a `repeatUnion` with `spec.limit = 1` into `union spec.all seed (project (join seed links))`. -/
def unrollOneRule : Expansion where
  apply _ n := match n with
    | .repeatUnion spec i j =>
      if spec.limit == 1 then
        { nodes := [.union spec.all (i + 2) 0,
                    .project spec.project 0,
                    .join .inner spec.condition i j],
          output := 0 }
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · next hlim =>
        have h1 : spec.limit = 1 := eq_of_beq hlim
        simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
          DAG.read, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Node.exec]
        exact (Iteration.run_one spec h1 (DAG.read (tables db g) i) (DAG.read (tables db g) j)).symm
      · rfl
    | _ => rfl

theorem unrollOne_typed : unrollOneRule.Typed := by
  intro src g n hv hs
  cases n with
  | repeatUnion spec i j =>
    simp only [unrollOneRule]
    split
    · simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
        Bool.and_true, decide_eq_true_eq] at hv
      rw [tabulate, List.all_cons, Bool.and_eq_true] at hs
      cases hsi : DAG.read (tabulate (Node.schema src) g) i with
      | none => simp [Node.schema, hsi] at hs
      | some si =>
        cases hsj : DAG.read (tabulate (Node.schema src) g) j with
        | none => simp [Node.schema, hsi, hsj] at hs
        | some sj =>
          have hcond : spec.condition.validFor (si ++ sj) = true ∧
              spec.project.mapM (Expr.type? (si ++ sj)) = some si := by
            have h1 := hs.1
            simp only [Node.schema, hsi, hsj, Option.bind_some, bind, Option.bind] at h1
            by_cases hg : (spec.condition.validFor (si ++ sj) &&
                (spec.project.mapM (Expr.type? (si ++ sj)) == some si)) = true
            · simp only [Bool.and_eq_true, beq_iff_eq] at hg
              exact hg
            · simp [guard, hg] at h1
          have hjoinS : (Node.join .inner spec.condition i j).schema src
              (DAG.read (tabulate (Node.schema src) g)) = some (si ++ sj) := by
            simp [Node.schema, JoinKind.output?, hsi, hsj, guard, hcond.1]
          have hprojS : (Node.project spec.project 0).schema src
              (DAG.read (tabulate (Node.schema src) (.join .inner spec.condition i j :: g))) = some si := by
            change (DAG.read (tabulate (Node.schema src) (.join .inner spec.condition i j :: g)) 0).bind
              (fun s => spec.project.mapM (Expr.type? s)) = some si
            have h0 : DAG.read (tabulate (Node.schema src) (.join .inner spec.condition i j :: g)) 0 =
                some (si ++ sj) := hjoinS
            rw [h0]; exact hcond.2
          have hunionS : (Node.union spec.all (i + 2) 0).schema src
              (DAG.read (tabulate (Node.schema src)
                (.project spec.project 0 :: .join .inner spec.condition i j :: g))) = some si := by
            have h0 : DAG.read (tabulate (Node.schema src)
                (.project spec.project 0 :: .join .inner spec.condition i j :: g)) 0 = some si := hprojS
            have hi2 : DAG.read (tabulate (Node.schema src)
                (.project spec.project 0 :: .join .inner spec.condition i j :: g)) (i + 2) = some si := hsi
            simp [Node.schema, h0, hi2, guard]
          have hruS : (Node.repeatUnion spec i j).schema src
              (DAG.read (tabulate (Node.schema src) g)) = some si := by
            simp [Node.schema, hsi, hsj, guard, hcond.1, hcond.2]
          refine ⟨?_, Nat.zero_lt_succ _, ?_, ?_⟩
          · simp [valid, Node.refs, hv.1.1, hv.1.2, hv.2]
          · simp only [List.cons_append, List.nil_append, tabulate, List.all_cons,
              Bool.and_eq_true]
            exact ⟨by change (Node.schema src (DAG.read (tabulate (Node.schema src)
                        (.project spec.project 0 :: .join .inner spec.condition i j :: g)))
                        (.union spec.all (i + 2) 0)).isSome = true
                      rw [hunionS]; rfl,
                   by change (Node.schema src (DAG.read (tabulate (Node.schema src)
                        (.join .inner spec.condition i j :: g)))
                        (.project spec.project 0)).isSome = true
                      rw [hprojS]; rfl,
                   by rw [hjoinS]; rfl,
                   hs.2⟩
          · change (Node.union spec.all (i + 2) 0).schema src
                (DAG.read (tabulate (Node.schema src)
                  (.project spec.project 0 :: .join .inner spec.condition i j :: g))) =
              (Node.repeatUnion spec i j).schema src (DAG.read (tabulate (Node.schema src) g))
            rw [hunionS, hruS]
    · exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs

def unrollOne : Pass := unrollOneRule.toPass "recursive.unrollOne"

theorem unrollOne_equivalent (g : Graph) : Equivalent (unrollOne.apply g) g :=
  fun db => unrollOne.sound db g

theorem unrollOne_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (unrollOne.apply g) = some s :=
  unrollOne_typed.validate_apply "recursive.unrollOne" none sources g s h

/-! ## 3. Step-Invariant Recursive Predicate Pushdown (`rec.pred-pushdown`) -/

private theorem prior_valid_refs :
    ∀ (g : Graph) (k : Nat), valid g = true → k < g.length →
      (prior g k).refs.all (· < g.length) = true
  | [], _, _, hk => by cases hk
  | n :: g, 0, hv, _ => by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
      Function.comp_apply, decide_eq_true_eq]
    intro i hi
    exact Nat.succ_lt_succ (hv.1 i hi)
  | _ :: g, k + 1, hv, hk => by
    simp only [valid, Bool.and_eq_true] at hv
    have ih := prior_valid_refs g k hv.2 (Nat.lt_of_succ_lt_succ hk)
    simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
      Function.comp_apply, decide_eq_true_eq] at ih ⊢
    intro i hi
    exact Nat.succ_lt_succ (ih i hi)

private theorem prior_schema (src : Schemas) :
    ∀ (g : Graph) (k : Nat), k < g.length →
      (prior g k).schema src (DAG.read (tabulate (Node.schema src) g)) =
        DAG.read (tabulate (Node.schema src) g) k
  | [], _, hk => by cases hk
  | n :: g, 0, _ => by
    simp only [prior, Node.shift, node_schema_mapRefs, tabulate, DAG.read,
      List.getElem?_cons_zero, Option.getD_some]
    rfl
  | _ :: g, k + 1, hk => by
    simp only [prior, Node.shift, node_schema_mapRefs, tabulate, read_cons]
    exact prior_schema src g k (Nat.lt_of_succ_lt_succ hk)

/-- Push a step-invariant filter `.filter p k` into the seed of `.repeatUnion spec si sj`.
    Leaves the original `repeatUnion` at `k` untouched for any unrelated sibling consumers. -/
def predPushdownRule : Expansion where
  apply g n := match n with
    | .filter p k =>
      match prior g k with
      | .repeatUnion spec si sj =>
        match DAG.read (tabulate rowWidthProperty.derive g) si with
        | some w =>
          if spec.project.length == w && predStepInvariant w spec.project p then
            { nodes := [.repeatUnion spec 0 (sj + 1), .filter p si], output := 0 }
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p k =>
      dsimp only
      cases hpr : prior g k with
      | repeatUnion spec si sj =>
        cases hw : DAG.read (tabulate rowWidthProperty.derive g) si with
        | none => simp only [hpr, hw]; rfl
        | some w =>
          simp only [hpr, hw]
          split
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hseedW : ∀ r ∈ DAG.read (tables db g) si, r.length = w :=
              rowWidthProperty.correct db trivial g si w hw
            have hpk : DAG.read (tables db g) k =
                spec.run (DAG.read (tables db g) si) (DAG.read (tables db g) sj) := by
              rw [← prior_exec db g k, hpr]
              rfl
            change spec.run ((DAG.read (tables db g) si).filter (test p)) (DAG.read (tables db g) sj) =
              (DAG.read (tables db g) k).filter (test p)
            rw [hpk]
            exact (Iteration.run_filter_invariant spec p w hcond.1 hcond.2 _ _ hseedW).symm
          · rfl
      | _ => simp only [hpr]; rfl
    | _ => rfl

theorem predPushdown_typed : predPushdownRule.Typed := by
  intro src g n hv hs
  cases n with
  | filter p k =>
    simp only [predPushdownRule]
    cases hpr : prior g k with
    | repeatUnion spec si sj =>
      cases hw : DAG.read (tabulate rowWidthProperty.derive g) si with
      | none =>
        simp only [hpr, hw]
        exact Replacement.keep_typed _ _ _ hv hs
      | some w =>
        simp only [hpr, hw]
        split
        · simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
            Bool.and_true, decide_eq_true_eq] at hv
          rw [tabulate, List.all_cons, Bool.and_eq_true] at hs
          have hrefs := prior_valid_refs g k hv.2 hv.1
          rw [hpr] at hrefs
          simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true, decide_eq_true_eq] at hrefs
          have hps := prior_schema src g k hv.1
          rw [hpr] at hps
          cases hsk : DAG.read (tabulate (Node.schema src) g) k with
          | none => simp [Node.schema, hsk] at hs
          | some sk =>
            have hpvalid : p.validFor sk = true := by
              have h1 := hs.1
              simp only [Node.schema, hsk, Option.bind_some, bind, Option.bind] at h1
              by_cases hpv : p.validFor sk = true
              · exact hpv
              · simp [guard, hpv] at h1
            have hru_some : ((Node.repeatUnion spec si sj).schema src
                (DAG.read (tabulate (Node.schema src) g))).isSome = true := by
              rw [hps, hsk]; rfl
            have hsi : DAG.read (tabulate (Node.schema src) g) si = some sk := by
              rw [repeatUnion_schema_eq_seed src _ spec si sj hru_some, hps, hsk]
            have hfiltS : (Node.filter p si).schema src
                (DAG.read (tabulate (Node.schema src) g)) = some sk := by
              simp [Node.schema, hsi, guard, hpvalid]
            have hruNew : (Node.repeatUnion spec 0 (sj + 1)).schema src
                (DAG.read (tabulate (Node.schema src) (.filter p si :: g))) = some sk := by
              have hsame : (Node.repeatUnion spec 0 (sj + 1)).schema src
                  (DAG.read (tabulate (Node.schema src) (.filter p si :: g))) =
                  (Node.repeatUnion spec si sj).schema src
                  (DAG.read (tabulate (Node.schema src) g)) := by
                apply node_schema_congr_pair
                · exact hfiltS.trans hsi.symm
                · rfl
              rw [hsame, hps, hsk]
            refine ⟨?_, Nat.zero_lt_succ _, ?_, ?_⟩
            · simp [valid, Node.refs, hrefs.1, hrefs.2, hv.2]
            · simp only [List.cons_append, List.nil_append, tabulate, List.all_cons,
                Bool.and_eq_true]
              exact ⟨by change (Node.schema src (DAG.read (tabulate (Node.schema src) (.filter p si :: g)))
                          (.repeatUnion spec 0 (sj + 1))).isSome = true
                        rw [hruNew]; rfl,
                     by rw [hfiltS]; rfl, hs.2⟩
            · change (Node.repeatUnion spec 0 (sj + 1)).schema src
                  (DAG.read (tabulate (Node.schema src) (.filter p si :: g))) =
                (Node.filter p k).schema src (DAG.read (tabulate (Node.schema src) g))
              rw [hruNew]
              simp [Node.schema, hsk, guard, hpvalid]
        · exact Replacement.keep_typed _ _ _ hv hs
    | _ =>
      simp only [hpr]
      exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs
where
  node_schema_congr_pair {src : Schemas} {spec : Iteration} {a b : Nat → Option Schema}
      {i₁ j₁ i₂ j₂ : Nat} (hi : a i₁ = b i₂) (hj : a j₁ = b j₂) :
      (Node.repeatUnion spec i₁ j₁).schema src a = (Node.repeatUnion spec i₂ j₂).schema src b := by
    simp [Node.schema, hi, hj]

def predPushdown : Pass := predPushdownRule.toPass "recursive.predPushdown"

theorem predPushdown_equivalent (g : Graph) : Equivalent (predPushdown.apply g) g :=
  fun db => predPushdown.sound db g

theorem predPushdown_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (predPushdown.apply g) = some s :=
  predPushdown_typed.validate_apply "recursive.predPushdown" none sources g s h

/-! ## Adversarial Counterexamples to Missing Premises -/

/-- Counterexample: pushing a non-invariant filter (`col 0 = 3`, which changes along edges)
    into the seed drops reachable target nodes. -/
theorem predPushdown_nonInvariant_counterexample :
    let spec : Iteration :=
      { condition := .eq (.col 0) (.col 1), project := [.col 2], all := false, limit := 4 }
    let seed : Table := [[1]]
    let edges : Table := [[1, 2], [2, 3]]
    let p : Pred := .eq (.col 0) (.lit 3)
    (spec.run seed edges).filter (test p) ≠ spec.run (seed.filter (test p)) edges := by
  decide

/-- Counterexample: unrolling a `limit = 2` recursion as 1 step misses 2-hop nodes. -/
theorem unrollOne_limit_two_counterexample :
    let spec2 : Iteration :=
      { condition := .eq (.col 0) (.col 1), project := [.col 2], all := false, limit := 2 }
    let spec1 : Iteration := { spec2 with limit := 1 }
    let seed : Table := [[1]]
    let edges : Table := [[1, 2], [2, 3]]
    spec2.run seed edges ≠ spec1.run seed edges := by
  decide

end SummonDB.Rules.Recursion
