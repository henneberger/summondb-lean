import SummonDB.Optimizer.Plan
import SummonDB.Rewrite.Scheduling
import SummonDB.Cost.Pricing
import SummonDB.Rules.Aggregate.Union

namespace SummonDB

structure Optimizer where
  stats : Stats
  weights : Weights := {}
  passes : List DAG.Pass := DAG.schedule
  prices : Cost.ResourceWeights := .legacy
  sizing : Cost.RowSizing := {}

def Optimizer.cost (o : Optimizer) (fs : List Aggregate) (g : DAG.Graph) : Nat :=
  if o.prices = .legacy then DAG.score o.stats o.weights fs g
  else Cost.weightedScore .allNodes o.stats o.weights o.sizing o.prices fs g

theorem Optimizer.cost_eq (o : Optimizer) (fs : List Aggregate) (g : DAG.Graph) :
    o.cost fs g = Cost.weightedScore .allNodes o.stats o.weights o.sizing o.prices fs g := by
  unfold cost
  split
  · next h => rw [h, Cost.weightedScore_legacy_eq_score]
  · rfl

def Optimizer.graph (o : Optimizer) (g : DAG.Graph) (width : Option Nat := none)
    (fs : List Aggregate := []) :=
  DAG.optimize (o.cost fs) g o.passes width

theorem Optimizer.graph_sound (o : Optimizer) (g : DAG.Graph) (db : DB) (width : Option Nat)
    (fs : List Aggregate := []) :
    DAG.eval db (o.graph g width fs) = DAG.eval db g :=
  DAG.optimize_sound _ _ _ _ db

def Optimizer.graphAggregate (o : Optimizer) (fs : List Aggregate) (g : DAG.Graph)
    (db : DB) (width : Option Nat := none) :=
  DAG.aggregateResult db (o.graph (DAG.globalAggregate fs g) width)

theorem Optimizer.graphAggregate_sound (o : Optimizer) (fs : List Aggregate)
    (g : DAG.Graph) (db : DB) (w : Option Nat) :
    o.graphAggregate fs g db w = fs.map (Aggregate.eval (DAG.eval db g)) := by
  simp only [graphAggregate, DAG.aggregateResult_sound, graph_sound, DAG.global_result]

end SummonDB
