import SummonDB.DAG.Replacement
import SummonDB.Rewrite.Pass

namespace SummonDB.DAG

def Expansion.toPass (r : Expansion) (name : String) (atId : Option Nat := none) : Pass where
  name := name
  outputs := ⟨MultiRoot.rebuild r atId, MultiRoot.rebuild_correct r atId⟩
  apply g :=
    let b := r.rebuild atId g
    b.graph.drop (b.translate 0)
  sound db g := (read_drop db _ _).trans (r.correct db atId g 0)

end SummonDB.DAG

namespace SummonDB.DAG

def Expansion.dispatch (select : Node → Expansion) : Expansion where
  apply g n := (select n).apply g n
  sound db g n := (select n).sound db g n

end SummonDB.DAG
