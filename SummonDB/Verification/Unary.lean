import SummonDB.Verification.Path
import SummonDB.Verification.Schedule

namespace SummonDB.DAG

def optimize (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass := schedule)
    (width : Option Nat := none) := DP.solve c (rs.map MultiRoot.step) g width

theorem optimize_mem (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Option Nat) :
    Reachable rs g (optimize c g rs w) := DP.solve_mem _ _ _ _

theorem optimize_sound (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Option Nat)
    (db : DB) : MultiRoot.eval db (optimize c g rs w) = MultiRoot.eval db g :=
  (path_correct _ _ _ (optimize_mem c g rs w)).1 db

theorem optimize_valid (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Option Nat)
    (h : MultiRoot.valid g) : MultiRoot.valid (optimize c g rs w) :=
  (path_correct _ _ _ (optimize_mem c g rs w)).2 h

theorem optimize_le (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Option Nat) :
    c (optimize c g rs w) ≤ c g := DP.solve_le _ _ _ _

theorem optimal (c : MultiRoot → Nat) (g u : MultiRoot) (rs : List Pass) (h : Reachable rs g u) :
    c (optimize c g rs) ≤ c u := DP.optimal _ _ _ _ h

end SummonDB.DAG
