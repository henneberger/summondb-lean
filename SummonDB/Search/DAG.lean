import SummonDB.Search.DP
import SummonDB.Rewrite.Pass

namespace SummonDB.DAG

def Reachable (rs : List Pass) := DP.Path (rs.map step)

theorem path_correct (rs : List Pass) (g u : Graph) (h : Reachable rs g u) :
    (∀ db, eval db u = eval db g) ∧ (valid g → valid u) := by
  induction rs generalizing g with
  | nil =>
    change u = g at h
    subst u
    exact ⟨fun _ => rfl, id⟩
  | cons r rs ih =>
    change Reachable rs g u ∨ Reachable rs (step r g) u at h
    rcases h with h | h
    · exact ih _ h
    obtain ⟨he, hv⟩ := ih _ h
    refine ⟨fun db => (he db).trans (step_sound r g db), fun hg => hv (step_valid r g hg)⟩

end SummonDB.DAG
