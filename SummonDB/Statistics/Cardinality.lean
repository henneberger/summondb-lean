import SummonDB.Statistics.Selectivity
import SummonDB.DAG.Core
import SummonDB.Semantics.Sets

namespace SummonDB.DAG

def joinEstimate (s : Stats) (p : Pred) (l r : Nat) (k : JoinKind) (fetch : Option Nat) :=
  let r' := fetch.elim r (min r)
  let n := s.kept p (l * r')
  match k with
  | .inner => n
  | .left _ => max l n
  | .right _ => max r n
  | .full _ _ => max (max r l) n
  | .semi => min l n
  | .anti =>
    let est := l - min l n
    if l > 0 && r' > 0 && p != .const true then
      max (max 1 (l / 4)) est
    else est

def Node.cardinality (s : Stats) (rows : Nat → Nat) : Node → Nat
  | .values _ t => t.length
  | .tableFunctionScan f => f.size
  | .scan name => s.rows name
  | .window _ i | .project _ i | .exchange _ i | .sortExchange _ _ i | .tableSpool i => rows i
  | .filter p i | .calc p _ i => s.kept p (rows i)
  | .union _ i j => rows i + rows j
  | .intersect _ i j => min (rows i) (rows j)
  | .minus _ i _ => rows i
  | .join k p i j => joinEstimate s p (rows i) (rows j) k none
  | .correlate k p f i j => joinEstimate s p (rows i) (rows j) k f
  | .aggregate spec i =>
    ((spec.sets.getD [List.range spec.keys.length]).map fun ks =>
      if ks.isEmpty then 1 else rows i).sum
  | .sort _ off fetch i => let n := rows i - off; fetch.elim n (min n)
  | .asofJoin _ i _ | .matchRows _ i | .snapshot _ _ _ i | .uncollect _ _ i => rows i
  | .repeatUnion spec i j => rows i + spec.limit * rows j
  | .tableModify name op i => match op with
    | .insert => s.rows name + rows i
    | .delete => s.rows name - rows i
    | .update _ _ => s.rows name

def Node.planStats (s : Stats) (get : Nat → PlanStats) (n : Node) : PlanStats :=
  let fallback := n.cardinality s (PlanStats.rows ∘ get)
  match s.refine with
  | none => {rows := fallback}
  | some step => step get n fallback

end SummonDB.DAG
