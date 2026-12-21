import SummonDB.Cost.Resources
import SummonDB.Cost.Operators.Scalar
import SummonDB.Statistics.Cardinality
import SummonDB.Metadata.Derivation

namespace SummonDB.Cost

/-- Comparison-sort work for `n` rows on `keys` sort keys. -/
def sortWork (n keys : Nat) : Nat :=
  n * (Nat.log2 n + 1) * keys

/-- Probe-phase work for binary join/correlate operators (probing `l` rows against `r` rows). -/
def probeWork (w : Weights) (p : Pred) (l r : Nat) : Nat :=
  l * r * (w.pair + p.work * w.scalar)

end SummonDB.Cost

namespace SummonDB.DAG

private def aggWork (call : AggCall) (n : Nat) :=
  n * (call.fn.work + (if call.filter == .const true then 0 else call.filter.work)) + Cost.sortWork n call.order.length +
    (if call.distinct then n else 0)

def Node.work (s : Stats) (w : Weights) (rows : Nat → Nat) (out : Nat) : Node → Nat
  | .tableFunctionScan (.search q t) =>
    out * w.emitRow + (t.length * (q.residual.work + 1) + Cost.sortWork t.length 1) * w.scalar
  | .values _ _ | .tableFunctionScan (.series ..) | .exchange _ _ | .tableSpool _ => out * w.emitRow
  | .scan _ => out * w.scan
  | .window spec i =>
    (Cost.sortWork (rows i) spec.order.length + rows i * spec.partitionBy.length +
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
    let hashTableWork :=
      if spec.keys.isEmpty then 0
      else sets * rows i * w.scalar + out * w.emitRow
    sets * (rows i * (spec.keys.map Expr.work).sum +
      (spec.calls.map (aggWork · (rows i))).sum) * w.scalar + hashTableWork + out * w.emitRow
  | .sort keys _ _ i | .sortExchange _ keys i =>
    Cost.sortWork (rows i) keys.length * w.scalar + out * w.emitRow
  | .asofJoin spec i j => Cost.sortWork (rows j) 1 * w.scalar +
    rows i * rows j * (w.pair + spec.condition.work * w.scalar)
  | .matchRows ps i => rows i * (ps.map Pred.work).sum * w.scalar
  | .snapshot _ _ _ i => 2 * rows i * w.scalar
  | .uncollect _ _ i => rows i * w.scalar + out * w.emitRow
  | .repeatUnion spec i j => spec.limit * rows i * rows j *
    (w.pair + (spec.condition.work + (spec.project.map Expr.work).sum) * w.scalar)
  | .tableModify name _ i => s.rows name * w.scan + rows i * w.emitRow

def Node.localCost (s : Stats) (w : Weights) (get : Nat → Estimate) (n : Node) : Estimate :=
  let inputs := Estimate.stats ∘ get
  let out := n.planStats s inputs
  ⟨out, n.work s w (PlanStats.rows ∘ inputs) out.rows⟩

theorem tabulate_proj_eq_stats {α : Type} [Inhabited α] (s : Stats)
    (proj : α → PlanStats) (step : Transfer α)
    (hbase : proj default = default)
    (hstep : ∀ get n, proj (step get n) = n.planStats s (proj ∘ get))
    (g : Graph) (i : Nat) :
    proj (read (tabulate step g) i) = read (tabulate (Node.planStats s) g) i := by
  apply derive_related step (Node.planStats s) (fun e n => proj e = n) hbase
  intro a b h n
  rw [hstep, show proj ∘ a = b from funext h]

theorem planStats_fallback (s : Stats) (h : s.refine = none) (g : Graph) (i : Nat) :
    (read (tabulate (Node.planStats s) g) i).rows = read (tabulate (Node.cardinality s) g) i := by
  apply derive_related (Node.planStats s) (Node.cardinality s) (fun e n => e.rows = n) rfl
  intro a b he n
  simp only [Node.planStats, h, show PlanStats.rows ∘ a = b from funext he]

end SummonDB.DAG
