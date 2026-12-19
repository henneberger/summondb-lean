import SummonDB.DAG.MultiRoot

namespace SummonDB.DAG

structure Pass where
  name : String
  run : MultiRoot → MultiRoot
  preserves : ∀ db m, (run m).eval db = m.eval db

namespace MultiRoot

def first (m : MultiRoot) : Graph :=
  match m.roots with
  | [] => []
  | i :: _ => m.graph.drop i

theorem eval_first (db : DB) (m : MultiRoot) :
    DAG.eval db m.first = (m.eval db).headD [] := by
  cases m with
  | mk g roots =>
    cases roots with
    | nil => rfl
    | cons i _ => exact read_drop db g i

def trim (m : MultiRoot) : MultiRoot :=
  match m.roots with
  | [_] => .single m.first
  | _ => m

theorem trim_correct (db : DB) (m : MultiRoot) : m.trim.eval db = m.eval db := by
  unfold trim
  split
  · next h => rw [eval_single, eval_first]; simp [eval, evalRoots, h]
  · rfl

instance : Hashable MultiRoot where
  hash m := hash (m.graph, m.roots)

def step (r : Pass) (m : MultiRoot) : MultiRoot :=
  let out := (r.run m).trim.prune
  if out.valid then out else m

theorem step_correct (r : Pass) (m : MultiRoot) :
    (step r m).Equivalent m ∧ (m.valid → (step r m).valid) := by
  unfold step
  dsimp only
  split
  · next h =>
    exact ⟨fun db => (prune_correct db _).trans ((trim_correct db _).trans (r.preserves db m)), fun _ => h⟩
  · exact ⟨equivalent_refl m, id⟩

theorem step_sound (r : Pass) (m : MultiRoot) (db : DB) :
    eval db (step r m) = eval db m := (step_correct r m).1 db

theorem step_valid (r : Pass) (m : MultiRoot) (h : valid m) :
    valid (step r m) := (step_correct r m).2 h

end MultiRoot

def Pass.apply (r : Pass) (g : Graph) := (r.run (.single g)).first

theorem Pass.sound (r : Pass) (db : DB) (g : Graph) :
    eval db (r.apply g) = eval db g := by
  rw [apply, MultiRoot.eval_first, r.preserves]
  rfl

def step (r : Pass) (g : Graph) := (MultiRoot.step r (.single g)).first

theorem step_sound (r : Pass) (g : Graph) (db : DB) :
    eval db (step r g) = eval db g := by
  rw [step, MultiRoot.eval_first, MultiRoot.step_sound]
  rfl

theorem step_eq (r : Pass) (g : Graph) :
    step r g = if (MultiRoot.single (prune (r.apply g) [0])).valid then
      prune (r.apply g) [0] else g := by
  have he := congrArg List.length (r.preserves (fun _ => []) (.single g))
  simp only [MultiRoot.eval, evalRoots_length, MultiRoot.single] at he
  have ht : (r.run (.single g)).trim = .single (r.apply g) := by
    unfold MultiRoot.trim
    split
    · rfl
    · next h =>
        obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp he
        exact False.elim (h i hi)
  unfold step MultiRoot.step
  rw [ht]
  split <;> simp_all [MultiRoot.prune, MultiRoot.single, MultiRoot.first]

theorem step_valid (r : Pass) (g : Graph) (h : valid g) : valid (step r g) := by
  rw [step_eq]
  split
  · next hv => exact (Bool.and_eq_true_iff.mp hv).1
  · exact h

end SummonDB.DAG
