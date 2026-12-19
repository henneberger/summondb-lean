import SummonDB.DAG.Replacement
import SummonDB.Rewrite.Pass

namespace SummonDB.DAG

def Expansion.toPass (r : Expansion) (name : String) (atId : Option Nat := none) : Pass where
  name := name
  run := MultiRoot.rebuild r atId
  preserves := MultiRoot.rebuild_correct r atId

end SummonDB.DAG

namespace SummonDB.DAG

def Expansion.dispatch (select : Node → Expansion) : Expansion where
  apply g n := (select n).apply g n
  sound db g n := (select n).sound db g n

end SummonDB.DAG
