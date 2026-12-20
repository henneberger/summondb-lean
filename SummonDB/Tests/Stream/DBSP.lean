import SummonDB.Optimizer.Pipeline.Optimize
import SummonDB.Optimizer.Execution.Maintenance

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
  [.recompute, .keyed, .distinct, .inner, .filter, .source, .source]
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
#guard roots ordered two == [[[1]], [[1],[2]]]
#guard roots ordered rotate == [[[2]], [[2],[1]]]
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

#guard Id.run do
  let q := { request with plan := ⟨[.sort [] 1 (some 1) 0, .scan "a"], [0,1]⟩ }
  let some r := (opt 1).optimize q | return false
  let db : DB := fun _ => [[1],[2],[1]]
  let cut := r.checkpoint db
  let move : DBSP.Batch := ⟨1, fun _ => Delta.delete [1] ++ Delta.insert [1], fun _ => 1, 1⟩
  let some resumed := r.restore cut [move,move] | return false
  let other := r.checkpoint (fun _ => [[1],[1],[2]])
  return r.materialized (r.initStream db) == r.execute db &&
    cut.version.rows == [[[2]], [[1],[2],[1]]] &&
    resumed.version.rows == [[[1]], [[2],[1],[1]]] &&
    !(resumed.version.extendsHistory other.version)

private def statsSpec : Grouping :=
  { keys := [.col 0], calls := [{fn := .count}, {fn := .countExpr (.col 1)},
      {fn := .sum (.col 1)}, {fn := .avg (.col 1)},
      {fn := .sum (.col 1), filter := .gt (.col 1) (.lit 2)}] }

private def mixed : Grouping :=
  { keys := [.col 0], calls := [{fn := .min (.col 1)}, {fn := .max (.col 1)},
      {fn := .countExpr (.col 1), distinct := true}, {fn := .count}] }

-- Two joins and two aggregates consume one arrangement on the same producer.
private def shared : OptimizationRequest :=
  { equi with
    physicalDepth := some 0, sources := fun _ => some [.number, .number]
    plan := ⟨[.join .inner (.eq (.col 0) (.col 2)) 6 7,
      .join .inner (.and (.eq (.col 0) (.col 2)) (.gt (.col 1) (.lit 2))) 5 6,
      .aggregate statsSpec 4, .aggregate mixed 3,
      .project [.col 0] 2, .calc (.gt (.col 1) (.lit 2)) [.col 0] 1,
      .sort [] 1 (some 1) 0, .scan "l", .scan "r"], [0,1,2,3,4,5,6,7,0]⟩ }

private def inputs : DB := fun
  | "l" => [[1,2],[2,9],[1,2],[1,4],[1,.null],[.null,8]]
  | "r" => [[1,7],[1,7],[.null,5]]
  | _ => []

private def edit : DBSP.Batch :=
  ⟨1, fun k => if k == "l" then Delta.delete [1,2] ++ Delta.insert [1,6]
     else Delta.delete [1,7], fun _ => 1, 10⟩
private def remove : DBSP.Batch :=
  ⟨2, fun k => if k == "l" then Delta.retractTable [[1,2],[1,4],[1,.null],[1,6]]
     else [], fun _ => 2, 20⟩
private def readd : DBSP.Batch :=
  ⟨3, fun k => if k == "l" then Delta.insert [1,.null] else Delta.insert [1,8],
    fun _ => 3, 30⟩

#guard Id.run do
  let some r := (opt 1).optimize shared | return false
  let start := r.checkpoint inputs
  let some a := r.commitBatch start edit | return false
  let some b := r.commitBatch a remove | return false
  let some c := r.restore a [edit,remove,readd,remove] | return false
  let some direct := r.restore start [edit,remove,readd] | return false
  let pa := DAG.read a.cut.state.ports
  let pb := DAG.read b.cut.state.ports
  let pc := DAG.read c.cut.state.ports
  let expected : DB := fun k => if k == "l" then [[2,9],[.null,8],[1,.null]]
    else [[1,7],[.null,5],[1,8]]
  return r.maintenanceModes == [.inner,.inner,.keyed,.regroup,.project,.calc,.recompute,.source,.source] &&
    r.maintenanceCoverage == [.incremental,.incremental,.incremental,.partialUpdate,
      .incremental,.incremental,.recomputed,.incremental,.incremental] &&
    (r.maintenanceCoverage true)[2]? == some .partialUpdate &&
    r.arrangementKeys 7 == [[.col 0]] && (pa 7).indexes.length == 1 &&
    (pa 7).indexes.any (fun idx => idx.summaries.length == 5) &&
    (pa 8).indexes.length == 1 &&
    Arrangement.total (pa 7).indexes [.col 0] [1] {fn := .avg (.col 1)} == (3,12) &&
    Arrangement.total (pa 7).indexes [.col 0] [2] rowCount == (1,0) &&
    Delta.weight (pa 0).out.delta [1,2,1,7] == -3 &&
    Delta.weight (pa 0).out.delta [1,6,1,7] == 1 &&
    Delta.weight (pa 1).out.delta [1,4,1,7] == -1 &&
    (pa 0).current.weight [.null,8,.null,5] == 0 &&
    (pa 2).out.delta.length == 2 && (pa 2).current.weight [1,4,3,12,4,10] == 1 &&
    (pa 3).current.weight [1,2,6,3,4] == 1 &&
    Delta.compact (pa 4).out.delta == [] && Delta.weight (pa 5).out.delta [1] == 1 &&
    (pa 6).out.ordered.get == [[1,2]] &&
    (pb 2).out.delta.length == 1 && Delta.weight (pb 4).out.delta [1] == -4 &&
    (pb 7).indexes.all (fun idx => !idx.buckets.contains [1] &&
      idx.summaries.all fun v => !v.totals.contains [1]) &&
    (pc 2).current.weight [1,1,0,.null,.null,.null] == 1 &&
    c.version.rows == direct.version.rows && c.version.rows == shared.plan.eval expected &&
    (publish 100 .acknowledged b.version c.version).rows == c.version.rows

-- Repeated grouping sets preserve duplicate output rows, even at the empty boundary.
#guard Id.run do
  let g := {statsSpec with sets := some [[0],[],[0]]}
  let q := {shared with plan := ⟨[.aggregate g 0, .scan "l"], [0]⟩}
  let some r := (opt 1).optimize q | return false
  let s := r.initStream (fun _ => [[1,2],[1,2]])
  let gone := r.maintain s (fun _ => [⟨[1,2], -2⟩])
  let back := r.maintain gone (fun _ => Delta.insert [1,2])
  return (DAG.read s.ports 1).indexes.length == 2 &&
    Delta.weight (DAG.read gone.ports 0).out.delta [1,2,2,4,2,.null] == -2 &&
    r.materialized gone == [[[.null,0,0,.null,.null,.null]]] &&
    r.materialized back == q.plan.eval (fun _ => [[1,2]])

-- A single producer feeds both sides. The cross term is essential on deletion.
#guard Id.run do
  let q := {equi with
    physicalDepth := some 0
    plan := ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 0, .scan "t"], [0,1]⟩}
  let some r := (opt 1).optimize q | return false
  let s := r.initStream (fun _ => [[3],[3],[.null]])
  let u := r.maintain s (fun _ => Delta.delete [3])
  return r.arrangementKeys 1 == [[.col 0]] && (DAG.read u.ports 1).indexes.length == 1 &&
    Delta.weight (DAG.read u.ports 0).out.delta [3,3] == -3 &&
    r.materialized u == [[[3,3]], [[3],[.null]]]

-- A sort forces exact input order even with a delta-only sink. Moving one
-- duplicate changes the first group and leaves aggregate weights unchanged.
#guard Id.run do
  let q := {shared with
    plan := ⟨[.sort [] 0 (some 1) 0, .aggregate statsSpec 0, .scan "t"], [0,1]⟩}
  let some r := (opt 1).optimize q | return false
  let s := r.initStream (fun _ => [[1,2],[2,3],[1,2]])
  let u := r.maintain s (fun _ => Delta.delete [1,2] ++ Delta.insert [1,2])
  return r.maintenanceCoverage == [.recomputed,.partialUpdate,.incremental] &&
    (DAG.read u.ports 1).out.delta == [] &&
    (DAG.read u.ports 0).out.delta.length == 2 &&
    r.materialized u == q.plan.eval (fun _ => [[2,3],[1,2],[1,2]])

end SummonDB.Tests.Stream.DBSP
