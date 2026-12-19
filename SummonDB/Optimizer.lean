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
  Cost.weightedScore .allNodes o.stats o.weights o.sizing o.prices fs g

theorem Optimizer.cost_eq (o : Optimizer) (fs : List Aggregate) (g : DAG.Graph) :
    o.cost fs g = Cost.weightedScore .allNodes o.stats o.weights o.sizing o.prices fs g := rfl

def Optimizer.objective (o : Optimizer) (m : DAG.MultiRoot) : Nat :=
  o.cost [] m.graph

def Optimizer.outputs (o : Optimizer) (m : DAG.MultiRoot) (width : Option Nat := none) := DAG.optimize o.objective m o.passes width

def Optimizer.graph (o : Optimizer) (g : DAG.Graph) (width : Option Nat := none) := (o.outputs (.single g) width).first

theorem Optimizer.graph_eq_outputs (o : Optimizer) (g : DAG.Graph) (width : Option Nat) :
    o.graph g width = (o.outputs (.single g) width).first := rfl

theorem Optimizer.graph_sound (o : Optimizer) (g : DAG.Graph) (db : DB) (width : Option Nat)
    : DAG.eval db (o.graph g width) = DAG.eval db g := by
  rw [graph, DAG.MultiRoot.eval_first, outputs, DAG.optimize_sound]
  rfl

def Optimizer.graphAggregate (o : Optimizer) (fs : List Aggregate) (g : DAG.Graph)
    (db : DB) (width : Option Nat := none) :=
  DAG.aggregateResult db (o.graph (DAG.globalAggregate fs g) width)

theorem Optimizer.graphAggregate_sound (o : Optimizer) (fs : List Aggregate)
    (g : DAG.Graph) (db : DB) (w : Option Nat) :
    o.graphAggregate fs g db w = fs.map (Aggregate.eval (DAG.eval db g)) := by
  simp only [graphAggregate, DAG.aggregateResult_sound, graph_sound, DAG.global_result]

end SummonDB
