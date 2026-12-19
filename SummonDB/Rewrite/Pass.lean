import SummonDB.DAG.MultiRoot

namespace SummonDB.DAG

structure OutputAction where
  apply : MultiRoot → MultiRoot
  sound : ∀ db m, (apply m).eval db = m.eval db

structure Pass where
  name : String
  apply : Graph → Graph
  sound : ∀ db g, eval db (apply g) = eval db g
  outputs : OutputAction := ⟨id, fun _ _ => rfl⟩

def step (r : Pass) (g : Graph) : Graph :=
  let out := prune (r.apply g) [0]
  if valid out then out else g

theorem step_sound (r : Pass) (g : Graph) (db : DB) :
    eval db (step r g) = eval db g := by
  simp only [step]
  split
  · exact (prune_correct db _ _ 0 (by simp)).trans (r.sound db g)
  · rfl

theorem step_valid (r : Pass) (g : Graph) (h : valid g) : valid (step r g) := by
  simp only [step]
  split <;> assumption

namespace MultiRoot

instance : Hashable MultiRoot where
  hash m := hash (m.graph, m.roots)

def step (r : Pass) (m : MultiRoot) : MultiRoot :=
  let out := (r.outputs.apply m).prune
  if out.valid then out else m

theorem step_correct (r : Pass) (m : MultiRoot) :
    (step r m).Equivalent m ∧ (m.valid → (step r m).valid) := by
  unfold step
  dsimp only
  split
  · next h =>
    exact ⟨fun db => (prune_correct db _).trans (r.outputs.sound db m), fun _ => h⟩
  · exact ⟨equivalent_refl m, id⟩

def round (rs : List Pass) (m : MultiRoot) :=
  rs.foldl (fun acc r => step r acc) m

theorem round_correct (rs : List Pass) (m : MultiRoot) :
    (round rs m).Equivalent m ∧ (m.valid → (round rs m).valid) := by
  induction rs generalizing m with
  | nil => exact ⟨equivalent_refl m, id⟩
  | cons r rs ih =>
    obtain ⟨he, hv⟩ := ih (step r m)
    obtain ⟨se, sv⟩ := step_correct r m
    exact ⟨equivalent_trans he se, hv ∘ sv⟩

end MultiRoot
end SummonDB.DAG
