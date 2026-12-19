import SummonDB.Cost.Resources
import SummonDB.Cost.Operators.Scalar
import SummonDB.Statistics.Cardinality

namespace SummonDB.Cost

/-- Probe-phase work for binary join/correlate operators (probing `l` rows against `r` rows). -/
def probeWork (w : Weights) (p : Pred) (l r : Nat) : Nat :=
  l * r * (w.pair + p.work * w.scalar)

end SummonDB.Cost

namespace SummonDB.DAG

private def sorting (n keys : Nat) := n * (Nat.log2 n + 1) * keys

private def aggWork (call : AggCall) (n : Nat) :=
  n * (call.fn.work + (if call.filter == .const true then 0 else call.filter.work)) + sorting n call.order.length +
    (if call.distinct then n else 0)

def Node.work (s : Stats) (w : Weights) (rows : Nat → Nat) (out : Nat) : Node → Nat
  | .values _ _ | .tableFunctionScan _ => out * w.emitRow
  | .scan _ => out * w.scan
  | .window spec i =>
    (sorting (rows i) spec.order.length + rows i * spec.partitionBy.length +
      (spec.functions.map fun f => match f with
        | .aggregate call _ => rows i * aggWork call (rows i)
        | _ => rows i).sum) * w.scalar
  | .filter p i => rows i * p.work * w.scalar
  | .project es _ => out * (w.emitRow + (es.map Expr.work).sum * w.scalar)
  | .calc p es i =>
    rows i * p.work * w.scalar + out * (w.emitRow + (es.map Expr.work).sum * w.scalar)
  | .union all i j =>
    out * w.emitRow + if all then 0 else (rows i + rows j) * w.scalar
  | .intersect _ i j | .minus _ i j => (rows i + rows j) * w.scalar + out * w.emitRow
  | .join _ p i j | .correlate _ p _ i j => Cost.probeWork w p (rows i) (rows j)
  | .aggregate spec i =>
    let sets := spec.sets.elim 1 List.length
    sets * (rows i * (spec.keys.map Expr.work).sum +
      (spec.calls.map (aggWork · (rows i))).sum) * w.scalar + out * w.emitRow
  | .sort keys _ _ i => sorting (rows i) keys.length * w.scalar + out * w.emitRow
  | .sortExchange _ keys i => sorting (rows i) keys.length * w.scalar + out * w.emitRow
  | .exchange _ _ | .tableSpool _ => out * w.emitRow
  | .asofJoin spec i j => sorting (rows j) 1 * w.scalar +
    rows i * rows j * (w.pair + spec.condition.work * w.scalar)
  | .matchRows ps i => rows i * (ps.map Pred.work).sum * w.scalar
  | .snapshot _ _ _ i => 2 * rows i * w.scalar
  | .uncollect _ _ i => rows i * w.scalar + out * w.emitRow
  | .repeatUnion spec i j => spec.limit * rows i * rows j *
    (w.pair + (spec.condition.work + (spec.project.map Expr.work).sum) * w.scalar)
  | .tableModify name _ i => s.rows name * w.scan + rows i * w.emitRow

def Node.localCost (s : Stats) (w : Weights) (get : Nat → Estimate) (n : Node) : Estimate :=
  let rows := Estimate.rows ∘ get
  let out := n.cardinality s rows
  ⟨out, n.work s w rows out⟩

end SummonDB.DAG
