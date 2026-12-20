import SummonDB.Rewrite.Expansion
import SummonDB.Semantics.Equivalence.Global

namespace SummonDB

def Grouping.clearFilters (spec : Grouping) : Grouping :=
  { spec with calls := spec.calls.map fun a => { a with filter := .const true } }

theorem Grouping.extractFilter_sound (spec : Grouping) (hg : spec.isGlobal = true)
    (p : Pred) (h : ∀ a ∈ spec.calls, a.filter = p) (t : Table) :
    spec.clearFilters.run (t.filter (test p)) = spec.run t := by
  unfold Grouping.run clearFilters
  dsimp only
  simp only [Grouping.isGlobal, List.all_eq_true] at hg
  apply List.flatMap_congr
  intro indices hi
  simp only [hg indices hi, ↓reduceIte, List.map_cons, List.map_nil, List.map_map]
  congr 1
  congr 1
  apply List.map_congr_left
  intro a ha
  have ht (r : Row) : test (.const true) r = true := rfl
  simp only [Function.comp_apply, AggCall.run, h a ha, List.filter_filter, ht, Bool.true_and, Bool.and_comm]

namespace DAG

def extractAggregateFilterRule : Expansion where
  apply _ n := match n with
    | .aggregate spec i =>
      match spec.calls with
      | a :: _ =>
        if spec.isGlobal && a.filter != .const true && spec.calls.all (·.filter == a.filter)
        then ⟨[.aggregate spec.clearFilters 0, .filter a.filter i], 0⟩ else .keep n
      | [] => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · split
        · next h =>
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
          exact spec.extractFilter_sound h.1.1 _ h.2 _
        · rfl
      · rfl
    | _ => rfl

end DAG
end SummonDB
