import SummonDB.Rewrite.FixedPoint

namespace SummonDB.DAG

/-- Deterministic HEP execution uses the same checked steps as cost-based search,
terminating early once a full round leaves the graph unchanged. -/
def hep (rs : List Pass) (g : Graph) : Nat → Graph :=
  hepFixedPoint rs g

theorem hep_zero (rs : List Pass) (g : Graph) :
    hep rs g 0 = g := rfl

theorem hep_one (rs : List Pass) (g : Graph) :
    hep rs g 1 = hepRound rs g :=
  hepFixedPoint_one rs g

theorem hep_eq_hepFuel (rs : List Pass) (g : Graph) (n : Nat) :
    hep rs g n = hepFuel rs g n :=
  hepFixedPoint_eq_hepFuel rs g n

theorem hep_succ (rs : List Pass) (g : Graph) (n : Nat) :
    hep rs g (n + 1) = hepRound rs (hep rs g n) := by
  simp only [hep_eq_hepFuel, hepFuel_succ]

theorem hep_sound (rs : List Pass) (g : Graph) (n : Nat) (db : DB) :
    eval db (hep rs g n) = eval db g :=
  hepFixedPoint_sound rs g n db

theorem hep_equivalent (rs : List Pass) (g : Graph) (n : Nat) :
    Equivalent (hep rs g n) g :=
  hepFixedPoint_equivalent rs g n

theorem hep_valid (rs : List Pass) (g : Graph) (n : Nat) (h : valid g) :
    valid (hep rs g n) :=
  hepFixedPoint_valid rs g n h

theorem hep_fixed (rs : List Pass) (g : Graph) (h : IsHepFixedPoint rs g) (n : Nat) :
    hep rs g n = g :=
  hepFixedPoint_fixed rs g h n

theorem hep_stable (rs : List Pass) (g : Graph) {k m : Nat}
    (h : IsHepFixedPoint rs (hep rs g k)) (hkm : k ≤ m) :
    hep rs g m = hep rs g k :=
  hepFixedPoint_stable rs g h hkm

theorem hep_idempotent (rs : List Pass) (g : Graph) (n m : Nat)
    (h : IsHepFixedPoint rs (hep rs g n)) :
    hep rs (hep rs g n) m = hep rs g n :=
  hepFixedPoint_idempotent rs g n m h

theorem hepRun_graph_eq_hep (rs : List Pass) (g : Graph) (fuel : Nat) :
    (hepRun rs g fuel).graph = hep rs g fuel :=
  hepRun_graph_eq_hepFixedPoint rs g fuel

def Pass.group (name : String) (rs : List Pass) : Pass where
  name := name
  outputs := ⟨MultiRoot.round rs, fun db m => (MultiRoot.round_correct rs m).1 db⟩
  apply g := hep rs g 1
  sound db g := hep_sound rs g 1 db

theorem Pass.group_apply (name : String) (rs : List Pass) (g : Graph) :
    (Pass.group name rs).apply g = hepRound rs g :=
  hep_one rs g

end SummonDB.DAG
