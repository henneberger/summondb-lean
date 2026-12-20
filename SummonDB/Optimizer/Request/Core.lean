import SummonDB.Cost.Pricing
import SummonDB.Rules.Schedule
import SummonDB.Physical.Planning

namespace SummonDB

inductive Strategy where
  | exact
  | bounded (width : Nat)
  | hep (rounds : Nat)
  deriving Repr, DecidableEq

def Strategy.width : Strategy → Option Nat
  | .bounded w => some w
  | _ => none

structure OptimizationRequest where
  plan : DAG.MultiRoot
  sources : Schemas
  strategy : Strategy := .exact
  disabled : List String := []
  maxBuildRows : Option Nat := none
  /-- Number of eligible join positions in the finite physical search space. -/
  physicalDepth : Option Nat := none

structure Optimizer where
  stats : Stats
  weights : Weights := {}
  prices : Cost.ResourceWeights := .legacy
  sizing : Cost.RowSizing := {}
  registry : DAG.Registry := DAG.standardRegistry
  feedback : Option Cost.FeedbackSnapshot := none

def Optimizer.planSignature (m : DAG.MultiRoot) (p : Physical.Policy := default) : Nat :=
  (hash (m, p)).toNat

def Optimizer.adjustResources (o : Optimizer) (m : DAG.MultiRoot) (p : Physical.Policy)
    (base : Cost.ResourceVector) : Cost.ResourceVector :=
  match o.feedback with
  | none => base
  | some snapshot => snapshot.applyGuarded (planSignature m p) base

def Optimizer.objective (o : Optimizer) (m : DAG.MultiRoot) (p : Physical.Policy := default) :=
  o.prices.price (o.adjustResources m p (Physical.resources o.stats o.weights o.sizing m p))

theorem Optimizer.baseline (o : Optimizer) (m : DAG.MultiRoot) (h : o.feedback = none) :
    o.objective m = Cost.weightedScore .allNodes o.stats o.weights o.sizing o.prices [] m.graph := by
  rw [objective, Physical.resources_default, adjustResources, h]
  rfl

end SummonDB
