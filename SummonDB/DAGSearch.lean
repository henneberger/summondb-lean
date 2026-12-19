import SummonDB.DAGRules
import SummonDB.DP

namespace SummonDB.DAG

variable [cat : Catalog]

/-- A local pass may bypass a producer. Remove its work only when the last
consumer has disappeared. Reject dangling references from custom passes. -/
def step (r : Local) (g : Graph) : Graph :=
  let out := prune (r.visit g) [0]
  if valid out then out else g

theorem step_sound (r : Local) (g : Graph) (db : DB) :
    eval db (step r g) = eval db g := by
  simp only [step]
  split
  · unfold eval
    rw [prune_correct db _ _ 0 (by simp), r.correct]
  · rfl

def schedule : List Local := [simplify, trivial, share, swapFilters, pushDown, simplify, trivial, share]

/-- Individual pushdowns can be selected independently for each consumer. -/
def perNode (g : Graph) : List Local :=
  [simplify, trivial, share, swapFilters] ++ (List.range g.length).map pushDown.atIndex ++ [simplify, trivial, share]

def Reachable (rs : List Local) := DP.Path (rs.map step)

theorem path_correct (rs : List Local) (g u : Graph) (h : Reachable rs g u) :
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
    refine ⟨fun db => (he db).trans (step_sound r g db), fun hg => hv ?_⟩
    simp only [step]
    split <;> assumption

/-- Deterministic HEP execution uses the same checked steps as cost-based search. -/
def hep (rs : List Local) (g : Graph) : Nat → Graph
  | 0 => g
  | n+1 => (rs.foldl (fun acc r => step r acc) (hep rs g n))

theorem hep_sound (rs : List Local) (g : Graph) (n : Nat) (db : DB) :
    eval db (hep rs g n) = eval db g := by
  have pass (xs : List Local) (u : Graph) :
      eval db (xs.foldl (fun acc r => step r acc) u) = eval db u := by
    induction xs generalizing u with
    | nil => rfl
    | cons r xs ih => rw [List.foldl_cons, ih, step_sound]
  induction n with
  | zero => rfl
  | succ n ih => rw [hep, pass, ih]

def optimize (c : Graph → Nat) (g : Graph) (rs : List Local := schedule)
    (width : Option Nat := none) := DP.solve c (rs.map step) g width

theorem optimize_mem (c : Graph → Nat) (g : Graph) (rs : List Local) (w : Option Nat) :
    Reachable rs g (optimize c g rs w) := DP.solve_mem _ _ _ _

theorem optimize_sound (c : Graph → Nat) (g : Graph) (rs : List Local) (w : Option Nat)
    (db : DB) : eval db (optimize c g rs w) = eval db g :=
  (path_correct _ _ _ (optimize_mem c g rs w)).1 db

theorem optimize_valid (c : Graph → Nat) (g : Graph) (rs : List Local) (w : Option Nat)
    (h : valid g) : valid (optimize c g rs w) :=
  (path_correct _ _ _ (optimize_mem c g rs w)).2 h

theorem optimize_le (c : Graph → Nat) (g : Graph) (rs : List Local) (w : Option Nat) :
    c (optimize c g rs w) ≤ c g := DP.solve_le _ _ _ _

theorem optimal (c : Graph → Nat) (g u : Graph) (rs : List Local) (h : Reachable rs g u) :
    c (optimize c g rs) ≤ c u := DP.optimal _ _ _ _ h

end SummonDB.DAG
