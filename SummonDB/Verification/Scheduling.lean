import SummonDB.Verification.FixedPoint

namespace SummonDB.DAG

/-- Deterministic HEP execution uses the same checked steps as cost-based search,
terminating early once a full round leaves the graph unchanged. -/
def hep (rs : List Pass) (g : MultiRoot) : Nat → MultiRoot :=
  hepFixedPoint rs g

theorem hep_zero (rs : List Pass) (g : MultiRoot) :
    hep rs g 0 = g := rfl

theorem hep_one (rs : List Pass) (g : MultiRoot) :
    hep rs g 1 = hepRound rs g :=
  hepFixedPoint_one rs g

theorem hep_eq_hepFuel (rs : List Pass) (g : MultiRoot) (n : Nat) :
    hep rs g n = hepFuel rs g n :=
  hepFixedPoint_eq_hepFuel rs g n

theorem hep_succ (rs : List Pass) (g : MultiRoot) (n : Nat) :
    hep rs g (n + 1) = hepRound rs (hep rs g n) := by
  simp only [hep_eq_hepFuel, hepFuel_succ]

theorem hep_sound (rs : List Pass) (g : MultiRoot) (n : Nat) (db : DB) :
    MultiRoot.eval db (hep rs g n) = MultiRoot.eval db g :=
  hepFixedPoint_sound rs g n db

theorem hep_equivalent (rs : List Pass) (g : MultiRoot) (n : Nat) :
    MultiRoot.Equivalent (hep rs g n) g :=
  hepFixedPoint_equivalent rs g n

theorem hep_valid (rs : List Pass) (g : MultiRoot) (n : Nat) (h : MultiRoot.valid g) :
    MultiRoot.valid (hep rs g n) :=
  hepFixedPoint_valid rs g n h

theorem hep_fixed (rs : List Pass) (g : MultiRoot) (h : IsHepFixedPoint rs g) (n : Nat) :
    hep rs g n = g :=
  hepFixedPoint_fixed rs g h n

theorem hep_stable (rs : List Pass) (g : MultiRoot) {k m : Nat}
    (h : IsHepFixedPoint rs (hep rs g k)) (hkm : k ≤ m) :
    hep rs g m = hep rs g k :=
  hepFixedPoint_stable rs g h hkm

theorem hep_idempotent (rs : List Pass) (g : MultiRoot) (n m : Nat)
    (h : IsHepFixedPoint rs (hep rs g n)) :
    hep rs (hep rs g n) m = hep rs g n :=
  hepFixedPoint_idempotent rs g n m h

theorem hepRun_graph_eq_hep (rs : List Pass) (g : MultiRoot) (fuel : Nat) :
    (hepRun rs g fuel).graph = hep rs g fuel :=
  hepRun_graph_eq_hepFixedPoint rs g fuel

def hepGraph (rs : List Pass) (g : Graph) (fuel : Nat) :=
  (hep rs (.single g) fuel).first

theorem hepGraph_sound (rs : List Pass) (g : Graph) (fuel : Nat) (db : DB) :
    eval db (hepGraph rs g fuel) = eval db g := by
  rw [hepGraph, MultiRoot.eval_first, hep_sound]
  rfl

def Pass.group (name : String) (rs : List Pass) : Pass where
  name := name
  run := hepRound rs
  preserves db g := hepRound_sound rs g db

theorem Pass.group_run (name : String) (rs : List Pass) (m : MultiRoot) :
    (Pass.group name rs).run m = hepRound rs m := rfl

end SummonDB.DAG
