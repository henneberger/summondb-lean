import SummonDB.Search.DP
import SummonDB.Rewrite.Pass

namespace SummonDB.DAG

def Reachable (rs : List Pass) := DP.Path (rs.map MultiRoot.step)

theorem path_correct (rs : List Pass) (g u : MultiRoot) (h : Reachable rs g u) :
    (∀ db, MultiRoot.eval db u = MultiRoot.eval db g) ∧ (MultiRoot.valid g → MultiRoot.valid u) := by
  induction rs generalizing g with
  | nil =>
    change u = g at h
    subst u
    exact ⟨fun _ => rfl, id⟩
  | cons r rs ih =>
    change Reachable rs g u ∨ Reachable rs (MultiRoot.step r g) u at h
    rcases h with h | h
    · exact ih _ h
    obtain ⟨he, hv⟩ := ih _ h
    refine ⟨fun db => (he db).trans (MultiRoot.step_sound r g db), fun hg => hv (MultiRoot.step_valid r g hg)⟩

end SummonDB.DAG
