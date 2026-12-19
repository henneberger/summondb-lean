import SummonDB.Search.DAG
import SummonDB.Rules.Schedule

namespace SummonDB.DAG

def optimize (c : Graph → Nat) (g : Graph) (rs : List Pass := schedule)
    (width : Option Nat := none) := DP.solve c (rs.map step) g width

theorem optimize_mem (c : Graph → Nat) (g : Graph) (rs : List Pass) (w : Option Nat) :
    Reachable rs g (optimize c g rs w) := DP.solve_mem _ _ _ _

theorem optimize_sound (c : Graph → Nat) (g : Graph) (rs : List Pass) (w : Option Nat)
    (db : DB) : eval db (optimize c g rs w) = eval db g :=
  (path_correct _ _ _ (optimize_mem c g rs w)).1 db

theorem optimize_valid (c : Graph → Nat) (g : Graph) (rs : List Pass) (w : Option Nat)
    (h : valid g) : valid (optimize c g rs w) :=
  (path_correct _ _ _ (optimize_mem c g rs w)).2 h

theorem optimize_le (c : Graph → Nat) (g : Graph) (rs : List Pass) (w : Option Nat) :
    c (optimize c g rs w) ≤ c g := DP.solve_le _ _ _ _

theorem optimal (c : Graph → Nat) (g u : Graph) (rs : List Pass) (h : Reachable rs g u) :
    c (optimize c g rs) ≤ c u := DP.optimal _ _ _ _ h

end SummonDB.DAG
