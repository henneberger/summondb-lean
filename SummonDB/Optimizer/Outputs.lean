import SummonDB.Optimizer

namespace SummonDB
open DAG

namespace DAG.MultiRoot

theorem path_correct (rs : List Pass) (m u : MultiRoot)
    (h : DP.Path (rs.map step) m u) :
    u.Equivalent m ∧ (m.valid → u.valid) := by
  induction rs generalizing m with
  | nil =>
    change u = m at h
    subst u
    exact ⟨equivalent_refl m, id⟩
  | cons r rs ih =>
    rw [List.map_cons, DP.Path] at h
    rcases h with h | h
    · exact ih _ h
    obtain ⟨he, hv⟩ := ih _ h
    obtain ⟨se, sv⟩ := step_correct r m
    exact ⟨equivalent_trans he se, hv ∘ sv⟩

end DAG.MultiRoot

namespace Optimizer

def outputs (o : Optimizer) (m : MultiRoot) (width : Option Nat := none) :=
  DP.solve (fun u : MultiRoot => o.cost [] u.graph) (o.passes.map MultiRoot.step) m width

theorem outputs_correct (o : Optimizer) (m : MultiRoot) (w : Option Nat) :
    (o.outputs m w).Equivalent m ∧ (m.valid → (o.outputs m w).valid) :=
  MultiRoot.path_correct o.passes m _ (DP.solve_mem _ _ _ _)

theorem outputs_le (o : Optimizer) (m : MultiRoot) (w : Option Nat) :
    o.cost [] (o.outputs m w).graph ≤ o.cost [] m.graph :=
  DP.solve_le (fun u : MultiRoot => o.cost [] u.graph) _ _ _

theorem outputs_optimal (o : Optimizer) (m u : MultiRoot)
    (h : DP.Path (o.passes.map MultiRoot.step) m u) :
    o.cost [] (o.outputs m).graph ≤ o.cost [] u.graph :=
  DP.optimal (fun a : MultiRoot => o.cost [] a.graph) _ _ _ h

end Optimizer
end SummonDB
