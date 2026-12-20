import SummonDB.Optimizer.Config
import SummonDB.Physical.PolicyExt
import SummonDB.Stream.DBSP.Plan

namespace SummonDB

def Optimizer.planSignature (m : DAG.MultiRoot) (p : Physical.Policy := default) : Nat :=
  (hash (m, p)).toNat

/-- Use the existing sparse hash choices for full refreshes. Without an update
    workload the batch policy makes no decisions about incremental execution. -/
def Optimizer.maintenancePolicy (o : Optimizer) (p : Physical.Policy) : Physical.Policy :=
  if o.updates.isSome then p else default

private def Optimizer.updateCharge (o : Optimizer) (u : UpdateWorkload)
    (p : Physical.Policy) : Cost.Charge := fun offset n get e =>
  let work := match Stream.DBSP.modeAt p offset n, n with
    | .inner, .join _ _ i j =>
      o.weights.pair * u.changes * ((get i).rows + (get j).rows + u.changes)
    | .hashRefresh, .join k pred i j =>
      (Physical.hashCharge o.weights o.sizing k pred i j
        ((p.widthAt offset).getD 0) get e).work + e.rows
    | .constant, _ => 0
    | .source, _ | .filter, _ | .forward, _ | .unionAll, _ => u.changes
    | .project, .project es _ => u.changes * es.length
    | .calc, .calc _ es _ => u.changes * (1 + es.length)
    | .keyed, .aggregate spec _ =>
      u.changes * (Stream.DBSP.groupSets spec).length * (1 + spec.calls.length)
    | .regroup, .aggregate spec i =>
      let groups := max 1 e.rows
      min groups u.changes * (1 + (get i).rows / groups) * (1 + spec.calls.length)
    | _, _ => e.resources.work + e.rows
  { maintenance := u.batches * work
    materialization := e.rows * (o.sizing.forStats e.stats).rowBytes }

def Optimizer.withUpdates (o : Optimizer) (m : DAG.MultiRoot) (p : Physical.Policy)
    (e : Physical.Estimates o.stats o.weights o.sizing m) (base : Cost.ResourceVector) :=
  match o.updates with
  | none => base
  | some u => base.serial (Cost.chargeCached o.stats o.weights o.sizing m.graph
      e.entries e.correct (o.updateCharge u p))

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
    o.objective m = Cost.weightedScore .allNodes o.stats o.weights o.sizing o.prices [] m.graph := by
  rw [objective, Physical.resources_default, adjustResources, h, withUpdates, hu]
  rfl

end SummonDB
