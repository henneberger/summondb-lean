import SummonDB.Optimizer.Config
import SummonDB.Physical.Planning
import SummonDB.Stream.DBSP.Cost

namespace SummonDB

def Optimizer.planSignature (m : DAG.MultiRoot) (p : Physical.Policy := default) : Nat :=
  (hash (m, p)).toNat

/-- Use the existing sparse hash choices for full refreshes. Without an update
    workload the batch policy makes no decisions about incremental execution. -/
def Optimizer.maintenancePolicy (o : Optimizer) (p : Physical.Policy) : Physical.Policy :=
  if o.updates.isSome then p else default

def Optimizer.withUpdates (o : Optimizer) (m : DAG.MultiRoot) (p : Physical.Policy)
    (e : Physical.Estimates o.stats o.weights o.sizing m) (base : Cost.ResourceVector) :=
  match o.updates with
  | none => base
  | some u => base.serial (Cost.chargeCached o.stats o.weights o.sizing m.graph
      e.entries e.correct (Stream.DBSP.updateCharge o.stats o.weights o.sizing u.batches u.changes p))

def Optimizer.adjustResources (o : Optimizer) (m : DAG.MultiRoot) (p : Physical.Policy)
    (base : Cost.ResourceVector) : Cost.ResourceVector :=
  match o.feedback with
  | none => base
  | some snapshot => snapshot.applyGuarded (planSignature m p) base

def Optimizer.objective (o : Optimizer) (m : DAG.MultiRoot) (p : Physical.Policy := default) :=
  o.prices.price (o.adjustResources m p (o.withUpdates m p (.build _ _ _ m)
    (Physical.resources o.stats o.weights o.sizing m p)))

theorem Optimizer.baseline (o : Optimizer) (m : DAG.MultiRoot) (h : o.feedback = none)
    (hu : o.updates = none) :
    o.objective m = o.prices.price (Physical.baselineResources o.stats o.weights o.sizing m) := by
  rw [objective, Physical.resources_default, adjustResources, h, withUpdates, hu]

end SummonDB
