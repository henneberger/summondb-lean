import SummonDB.IR.Relational.Node
import SummonDB.Semantics.Evaluation.Windows
import SummonDB.Semantics.Joins
import SummonDB.Semantics.Sets

namespace SummonDB.DAG

def Node.exec (db : DB) (get : Nat → Table) : Node → Table
  | .scan s => db s
  | .values _ t => t
  | .tableFunctionScan f => f.run
  | .filter p i => (get i).filter (test p)
  | .project es i => (get i).map (SummonDB.project es)
  | .calc p es i => ((get i).filter (test p)).map (SummonDB.project es)
  | .join k p i j => joinRows k p (get i) (get j)
  | .aggregate spec i => spec.run (get i)
  | .sort keys offset fetch i => limitRows fetch ((orderRows keys (get i)).drop offset)
  | .window spec i => spec.run (get i)
  | .union all i j => setRows all (get i ++ get j)
  | .intersect all i j => matchBag true (setRows all (get i)) (get j)
  | .minus all i j => matchBag false (setRows all (get i)) (get j)
  | .correlate k p fetch i j => joinRows k p (get i) (get j) fetch
  | .exchange _ i | .tableSpool i => get i
  | .sortExchange _ keys i => orderRows keys (get i)
  | .uncollect c b i => (get i).flatMap (unnest c b)
  | .snapshot a b t i => (get i).filter fun r =>
      (Row.atCol r a |>.compare? t).any (· != .gt) &&
      ((Row.atCol r b == .null) || (Row.atCol r b |>.compare? t) == some .gt)
  | .repeatUnion spec i j => spec.run (get i) (get j)
  | .matchRows ps i => matchSequence ps (get i)
  | .asofJoin spec i j => spec.run (get i) (get j)
  | .tableModify s op i => op.run (db s) (get i)

theorem exec_congr (db : DB) (n : Node) (a b : Nat → Table)
    (h : ∀ i ∈ n.refs, a i = b i) : n.exec db a = n.exec db b := by
  cases n <;> simp [Node.refs] at h <;> simp_all [Node.exec]

end SummonDB.DAG
