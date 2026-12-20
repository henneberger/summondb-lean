import SummonDB.Optimizer

namespace SummonDB.Tests.Stream.DBSP
open SummonDB.Stream SummonDB.Stream.DBSP

-- Both scans start empty. Only the cross term can produce the first two joined copies.
private def plan : DAG.MultiRoot :=
  ⟨[.sort [] 0 (some 1) 2,
    .aggregate {keys := [.col 0], calls := [{fn := .count}]} 1,
    .union false 0 0,
    .join .inner (.const true) 0 2,
    .filter (.gt (.col 0) (.lit 0)) 0,
    .scan "a", .scan "b"], [3, 2, 1, 0, 3]⟩

private def start : Checkpoint := ⟨init plan (fun _ => []), {}⟩
private def first : DBSP.Batch :=
  ⟨1, fun s => if s == "a" then [⟨[1], 2⟩, ⟨[0], 1⟩] else Delta.insert [7], fun _ => 1, 5⟩
private def second : DBSP.Batch :=
  ⟨2, fun s => if s == "a" then Delta.delete [1] else [], fun _ => 2, 8⟩

private def saved := commit plan start first
private def restored := replay plan saved [first, second, first]
private def rows : Table := [[1,7], [1,7]]
#guard plan.valid
#guard roots plan saved.state == [rows, [[1,7]], [[1,2]], [[1,7]], rows]
#guard saved.state.ports.map (·.out.mode) ==
  [.recompute, .regroup, .distinct, .inner, .filter, .source, .source]
#guard Delta.weight (DAG.read saved.state.ports 3).out.delta [1,7] == 2
#guard Delta.weight (DAG.read restored.state.ports 3).out.delta [1,7] == -1
#guard Delta.compact (DAG.read restored.state.ports 2).out.delta == []
#guard restored.frontier.committed == [2,1]
#guard restored.frontier.watermark == 8
#guard roots plan restored.state == [[[1,7]], [[1,7]], [[1,1]], [[1,7]], [[1,7]]]
#guard roots plan restored.state == plan.eval restored.state.db
#guard plan.roots.all fun i =>
  let changes := emitted plan i start.state [first.changes, second.changes]
  ((DAG.read start.state.ports i).current.apply changes).sameWeights
    (DAG.read restored.state.ports i).current

private def old := version plan saved
private def next := version plan restored
#guard (publish 5 .interrupted old next).rows == old.rows
#guard (publish 4 .acknowledged old next).rows == old.rows
#guard (publish 5 .lostAck old next).rows == next.rows
#guard (publish 10 .acknowledged next old).rows == next.rows

private def totals : DAG.MultiRoot :=
  ⟨[.aggregate {keys := [.col 0], calls := [
      {fn := .count}, {fn := .countExpr (.col 1)}, {fn := .sum (.col 1)}, {fn := .avg (.col 1)}]} 0,
    .scan "items"], [0]⟩

private def initial := init totals (fun _ =>
  [[1,2], [1,4], [1,.null], [2,8]])
private def updated := step totals initial (fun _ => Delta.delete [1,2])
private def changes := (DAG.read updated.ports 0).out.delta

#guard roots totals updated == totals.eval updated.db
#guard Delta.weight changes [1,3,2,6,3] == -1
#guard Delta.weight changes [1,2,1,4,4] == 1
#guard changes.length == 2
#guard (DAG.read updated.ports 0).current.weight [2,1,1,8,8] == 1

-- A change in order alone has no signed multiplicity. Exact reads still observe it.
private def ordered : DAG.MultiRoot := ⟨[.sort [] 0 (some 1) 0, .scan "items"], [0,1]⟩
private def two := init ordered (fun _ => [[1],[2]])
private def rotate := step ordered two (fun _ => Delta.delete [1] ++ Delta.insert [1])
#guard roots ordered two == [[[2]], [[2],[1]]]
#guard roots ordered rotate == [[[1]], [[1],[2]]]
#guard roots ordered rotate == ordered.eval rotate.db
#guard Delta.compact (DAG.read rotate.ports 1).out.delta == []

private def opt (changes : Nat) : Optimizer :=
  { stats := {rows := fun _ => 100, selectivity := fun _ => 1000}
    updates := some {batches := 1000, changes}
    prices := {maintenance := 1, materialization := 1} }

private def request : OptimizationRequest :=
  { plan := ⟨.filter (.const true) 3 :: plan.graph, [0,3,2,1,4]⟩
    sources := fun _ => some [.number]
    strategy := .hep 1 }

-- Optimize once, share the join, checkpoint after the first batch, then replay retries.
#guard Id.run do
  let some r := (opt 1).optimize request | return false
  let empty : DB := fun _ => []
  let initial := r.checkpoint empty
  let some cut := r.commitBatch initial first | return false
  let some recovered := r.restore cut [first, second, first] | return false
  let live := r.maintain (r.maintain (r.initStream empty) first.changes) second.changes
  let db := live.db
  let batch := r.execute db
  let interrupted := publish 5 .interrupted cut.version recovered.version
  let lost := publish 5 .lostAck interrupted recovered.version
  let retry := publish 5 .acknowledged lost recovered.version
  let fork := {first with changes := fun _ => Delta.insert [9]}
  let some other := r.commitBatch initial fork | return false
  let db0 : DB := fun _ => [[42]]
  let unrelated := r.checkpoint db0
  let otherRequest := {request with plan := totals, sources := fun _ => some [.number, .number]}
  let some otherPlan := (opt 1).optimize otherRequest | return false
  return r.plan != request.plan && r.resources.maintenance > 0 &&
    r.maintenanceModes == live.ports.map (·.out.mode) &&
    r.maintenanceModes.any (·.isFallback) &&
    batch == request.plan.eval db && batch == r.materialized live &&
    batch == recovered.version.rows && batch == next.rows &&
    interrupted.rows == cut.version.rows && lost.rows == batch && retry.rows == batch &&
    (publish 100 .acknowledged other.version recovered.version).rows == other.version.rows &&
    (publish 100 .acknowledged unrelated.version recovered.version).rows == unrelated.version.rows &&
    (otherPlan.restore cut []).isNone && (r.restore cut [fork]).isNone &&
    (r.restore initial [second]).isNone &&
    (r.restore cut [{second with watermark := 4}]).isNone &&
    (r.restore cut [{second with offsets := fun _ => 0}]).isNone &&
    (r.restore cut [{second with changes := fun _ => Delta.delete [999]}]).isNone

private def equi : OptimizationRequest :=
  { request with plan := ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1,
    .scan "a", .scan "b"], [0,1,0]⟩, strategy := .exact, disabled := DAG.standardRules.map (·.id) }

-- Same DAG, sparse changes favor bilinear maintenance, dense changes favor hash refresh.
#guard Id.run do
  let some small := (opt 1).optimize equi | return false
  let some large := (opt 100).optimize equi | return false
  let empty : DB := fun _ => []
  let d : DBDelta := fun _ => Delta.insert [3]
  let s := small.maintain (small.initStream empty) d
  let t := large.maintain (large.initStream empty) d
  let cut := small.checkpoint empty
  return small.maintenanceModes == [.inner, .source, .source] &&
    large.maintenanceModes == [.hashRefresh, .source, .source] &&
    large.maintenanceModes == t.ports.map (·.out.mode) &&
    small.materialized s == large.materialized t &&
    large.materialized t == [[[3,3]], [[3]], [[3,3]]] &&
    (large.restore cut []).isNone

end SummonDB.Tests.Stream.DBSP
