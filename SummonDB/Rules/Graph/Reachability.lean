import SummonDB.Metadata.Constraints.Empty
import SummonDB.Rules.Predicate.Conditions
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rewrite.Expansion
import SummonDB.Metadata.Facts

namespace SummonDB.Rules.Graph.Reachability
open SummonDB.DAG

/-! ## Impossible-Edge Reachability Specialization -/

private def combineStepPred (cond : Pred) (seedPred linksPred : Option Pred) : Pred :=
  let withSeed := match seedPred with
    | none => cond
    | some ps => .and cond ps
  match linksPred with
  | none => withSeed
  | some pl => .and withSeed pl

private def bounds := refinedCardProperty predUnsatisfiable predUnsatisfiable_sound

private def facts := bounds.prod (rowWidthProperty.prod (rowPredProperty.prod nodupTableProperty))

private def analyze (g : Graph) (spec : Iteration) (seedIdx edgeIdx : Nat) : Bool × Bool :=
  let cache := tabulate facts.derive g
  let seed := DAG.read cache seedIdx
  let edge := DAG.read cache edgeIdx
  let impossible := edge.1.isEmpty || predUnsatisfiable spec.condition ||
    match seed.2.1 with
    | none => false
    | some w =>
      let pSeed := seed.2.2.1.map (predKeepColsBelow w)
      let pLinks := edge.2.2.1.map (predShiftCols w)
      predUnsatisfiable (combineStepPred spec.condition pSeed pLinks)
  (impossible, seed.2.2.2)

def isImpossibleEdge (g : Graph) (spec : Iteration) (seedIdx edgeIdx : Nat) : Bool :=
  (analyze g spec seedIdx edgeIdx).1

theorem isImpossibleEdge_sound (db : DB) (g : Graph) (spec : Iteration) (seedIdx edgeIdx : Nat)
    (h : isImpossibleEdge g spec seedIdx edgeIdx = true) :
    ∀ a ∈ DAG.read (tables db g) seedIdx, ∀ b ∈ DAG.read (tables db g) edgeIdx,
      test spec.condition (a ++ b) = false := by
  simp only [isImpossibleEdge, analyze, facts, Property.read_prod, Bool.or_eq_true] at h
  rcases h with (hempty | hcond) | hcross
  · intro a _ b hb
    have hnil := CardBound.eq_nil_of_isEmpty hempty (bounds.correct db trivial g edgeIdx)
    rw [hnil] at hb
    nomatch hb
  · intro a _ b _
    exact predUnsatisfiable_sound spec.condition hcond (a ++ b)
  · cases hw : DAG.read (tabulate rowWidthProperty.derive g) seedIdx with
    | none => simp [hw] at hcross
    | some w =>
      simp only [hw] at hcross
      intro a ha b hb
      have hlen : a.length = w :=
        Property.correct rowWidthProperty db trivial g seedIdx w hw a ha
      have hunsat := predUnsatisfiable_sound _ hcross (a ++ b)
      cases ht : test spec.condition (a ++ b) with
      | false => rfl
      | true =>
        exfalso
        have hseedT : ∀ ps, (DAG.read (tabulate rowPredProperty.derive g) seedIdx).map
            (predKeepColsBelow w) = some ps → test ps (a ++ b) = true := by
          intro ps hps
          cases hs : DAG.read (tabulate rowPredProperty.derive g) seedIdx with
          | none => simp [hs] at hps
          | some p0 =>
            simp only [hs, Option.map, Option.some.injEq] at hps
            subst hps
            have hp0 : test p0 a = true :=
              Property.correct rowPredProperty db (show rowPredProperty.requires db from trivial)
                g seedIdx p0 hs a ha
            simpa [hlen] using pred_test_keepColsBelow_append a b p0 hp0
        have hlinksT : ∀ pl, (DAG.read (tabulate rowPredProperty.derive g) edgeIdx).map
            (predShiftCols w) = some pl → test pl (a ++ b) = true := by
          intro pl hpl
          cases hl : DAG.read (tabulate rowPredProperty.derive g) edgeIdx with
          | none => simp [hl] at hpl
          | some p1 =>
            simp only [hl, Option.map, Option.some.injEq] at hpl
            subst hpl
            have hp1 : test p1 b = true :=
              Property.correct rowPredProperty db (show rowPredProperty.requires db from trivial)
                g edgeIdx p1 hl b hb
            rw [← hlen, pred_test_shiftCols_append]
            exact hp1
        have hcomb : test (combineStepPred spec.condition
            ((DAG.read (tabulate rowPredProperty.derive g) seedIdx).map (predKeepColsBelow w))
            ((DAG.read (tabulate rowPredProperty.derive g) edgeIdx).map (predShiftCols w)))
            (a ++ b) = true := by
          unfold combineStepPred
          cases hps : (DAG.read (tabulate rowPredProperty.derive g) seedIdx).map (predKeepColsBelow w) <;>
            cases hpl : (DAG.read (tabulate rowPredProperty.derive g) edgeIdx).map (predShiftCols w)
          · exact ht
          · next pl => simp [test_and, ht, hlinksT pl hpl]
          · next ps => simp [test_and, ht, hseedT ps hps]
          · next ps pl => simp [test_and, ht, hseedT ps hps, hlinksT pl hpl]
        rw [hcomb] at hunsat
        cases hunsat

/-- Local DAG expansion that eliminates a `repeatUnion` whose edges are provably impossible.
Leaves `spec.limit = 0` untouched so zero-limit recursion stays owned by Owner 11. -/
def impossibleEdgeRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      if spec.limit == 0 then .keep n
      else
        let result := analyze g spec i j
        if result.1 then
          if spec.all || result.2 then
            .bypass i
          else
            .keep (.union false i i)
        else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · rfl
      · split
        · next _ himp =>
          have hrun : spec.run (DAG.read (tables db g) i) (DAG.read (tables db g) j) =
              if spec.all then DAG.read (tables db g) i
              else (DAG.read (tables db g) i).eraseDups :=
            iteration_run_of_impossible_edges spec _ _
              (isImpossibleEdge_sound db g spec i j himp)
          split
          · next hfast =>
            simp only [Replacement.result, Replacement.bypass, List.nil_append, Node.exec, hrun]
            cases hall : spec.all with
            | true => rfl
            | false =>
              simp only [hall, Bool.false_or, analyze, facts, Property.read_prod] at hfast
              have hnd := Property.correct nodupTableProperty db trivial g i hfast
              exact (eraseDups_eq_self_of_nodup hnd).symm
          · next hslow =>
            have hall : spec.all = false := by
              cases h : spec.all
              · rfl
              · simp [h] at hslow
            simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
              tables_cons, Node.exec, setRows, Bool.false_eq_true, ↓reduceIte]
            change (DAG.read (tables db g) i ++ DAG.read (tables db g) i).eraseDups =
              spec.run (DAG.read (tables db g) i) (DAG.read (tables db g) j)
            rw [hrun, hall]
            exact eraseDups_append_self (DAG.read (tables db g) i)
        · rfl
    | _ => rfl

/-- Guaranteed disjointness from Owner 11's zero-limit recursion rule. -/
theorem impossibleEdges_zero_limit_noop (g : Graph) (spec : Iteration) (i j : Nat)
    (h : spec.limit = 0) :
    impossibleEdgeRule.apply g (.repeatUnion spec i j) = .keep (.repeatUnion spec i j) := by
  simp [impossibleEdgeRule, h]

/-- Optimizer pass eliminating `repeatUnion` traversals with provably impossible edges. -/
def impossibleEdges : Pass := impossibleEdgeRule.toPass "graph.impossibleEdges"

theorem impossibleEdges_sound (db : DB) (g : Graph) :
    eval db (impossibleEdges.apply g) = eval db g :=
  impossibleEdges.sound db g

end SummonDB.Rules.Graph.Reachability
