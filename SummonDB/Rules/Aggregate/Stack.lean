import Mathlib.Data.Rat.Lemmas
import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs

namespace SummonDB.DAG

private theorem singleCall (a : AggCall) (t : Table) :
    Grouping.run {calls := [a]} t = [[a.run t]] := by
  simp [Grouping.run, project]

private def identityRollups : List Grouping :=
  [.sum (.col 0), .avg (.col 0), .min (.col 0), .max (.col 0)].map
    fun (f : Aggregate) => globalGroup [f]

private theorem singleRollup (outer : Grouping) (h : outer ∈ identityRollups)
    (v : Option ℚ) :
    outer.run [[(v.map Cell.num).getD .null]] = [[(v.map Cell.num).getD .null]] := by
  simp [identityRollups] at h
  rcases h with rfl | rfl | rfl | rfl <;> cases v <;>
    simp [globalGroup, singleCall, AggCall.run, orderRows, test, Pred.eval, Truth.accept,
      Aggregate.eval, avg, finishAvg, finishSum, numbers, Expr.eval, Row.atCol, Cell.number?,
      Cell.null, Cell.num, List.min?, List.max?]

theorem mergeStacked_sound (outer : Grouping) (h : outer ∈ identityRollups)
    (a : AggCall) (t : Table) :
    outer.run (Grouping.run {calls := [a]} t) = Grouping.run {calls := [a]} t := by
  rw [singleCall]
  unfold AggCall.run
  exact singleRollup outer h _

def mergeStackedRule : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      match prior g i with
      | .aggregate ⟨[], none, [a]⟩ _ =>
        if spec ∈ identityRollups then .bypass i else .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · next a j hi =>
        split
        · next h =>
          change read (tables db g) i = spec.run (read (tables db g) i)
          rw [← prior_exec db g i, hi]
          exact (mergeStacked_sound spec h a _).symm
        · rfl
      · rfl
    | _ => rfl

end SummonDB.DAG
