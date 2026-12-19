import SummonDB.Semantics.Refinement.Aggregates

namespace SummonDB

/-- Whether every grouping set in `spec` is empty (a global aggregate whose group list
is constant and independent of input row order). -/
def Grouping.isGlobal (spec : Grouping) : Bool :=
  (spec.sets.getD [List.range spec.keys.length]).all List.isEmpty

theorem Grouping.run_perm_of_isGlobal (spec : Grouping) (hg : spec.isGlobal = true)
    {t₁ t₂ : Table} (h : t₁.Perm t₂) :
    spec.run t₁ = spec.run t₂ := by
  unfold Grouping.run
  dsimp only
  simp only [Grouping.isGlobal, List.all_eq_true] at hg
  apply List.flatMap_congr
  intro indices hidx
  have hemp : indices.isEmpty = true := hg indices hidx
  simp only [hemp, ↓reduceIte, List.map_cons, List.map_nil]
  congr 1
  congr 1
  apply List.map_congr_left
  intro a _
  exact AggCall.run_bag_congr a (BagEq.filter _ h)

end SummonDB
