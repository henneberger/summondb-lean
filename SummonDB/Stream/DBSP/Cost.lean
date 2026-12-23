import SummonDB.Physical.Planning
import SummonDB.Stream.DBSP.Plan

namespace SummonDB.Stream.DBSP

/-- Incremental DBSP maintenance and materialization charge for a single DAG node
    under `policy`, given `batches` update batches of `changes` signed rows per input. -/
def updateCharge (stats : Stats) (weights : Weights) (sizing : Cost.RowSizing)
    (batches changes : Nat) (p : Physical.Policy) : Cost.Charge := fun offset n get e =>
  let work := match modeAt p offset n, n with
    | .inner, .join _ _ i j =>
      weights.pair * changes * ((get i).rows + (get j).rows + changes)
    | .hashRefresh, .join k pred i j =>
      (Physical.hashCharge stats weights sizing k pred i j
        ((p.widthAt offset).getD 0) get e).work + e.rows
    | .constant, _ => 0
    | .source, _ | .filter, _ | .forward, _ | .unionAll, _ => changes
    | .project, .project es _ => changes * es.length
    | .calc, .calc _ es _ => changes * (1 + es.length)
    | .keyed, .aggregate spec _ =>
      changes * (groupSets spec).length * (1 + spec.calls.length)
    | .regroup, .aggregate spec i =>
      let groups := max 1 e.rows
      min groups changes * (1 + (get i).rows / groups) * (1 + spec.calls.length)
    | _, _ => e.resources.work + e.rows
  { maintenance := batches * work
    materialization := e.rows * (sizing.forStats e.stats).rowBytes }

end SummonDB.Stream.DBSP
