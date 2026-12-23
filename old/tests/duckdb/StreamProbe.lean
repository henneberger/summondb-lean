import DuckDBTest.Bound
import SummonDB.Portfolio.DAG
import SummonDB.Stream.DBSP.Trace
open SummonDB

open DuckDBTest SummonDB.DAG SummonDB.Stream.DBSP SummonDB.Rules.Storage

-- SF10 fixture only. Each of the eight tables has a unique full schema.
def fixture : List (String × Code) :=
  [("region",[5,0,1,1]),("nation",[25,0,1,0,1]),("supplier",[100000,0,1,1,0,1,0,1]),
   ("customer",[1500000,0,1,1,0,1,0,1,1]),("orders",[15000000,0,0,1,0,3,1,1,0,1]),
   ("part",[2000000,0,1,1,1,1,0,1,0,1]),("partsupp",[8000000,0,0,0,0,1]),
   ("lineitem",[59986052,0,0,0,0,0,0,0,0,1,1,3,3,3,1,1,1])]

def schemas : Schemas := fun name => do
  let (_ :: ts) ← fixture.lookup name | none
  ts.mapM parseType

def loadTree (path : String) : IO Graph := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let some codes := (lines.filter (!·.trim.isEmpty)).mapM fun l =>
    ((l.splitOn " ").filter (!·.isEmpty)).mapM String.toNat?
    | throw (IO.userError path)
  let some g := bindTree codes | throw (IO.userError s!"decode {path}")
  g.mapM fun n => do
    match n with
    | .scan id =>
      let some row := codes.find? (fun c => c.head? == some 0 && c[1]? == id.toNat?)
        | throw (IO.userError path)
      let some (name,_) := fixture.find? (·.2 == row.drop 2) | throw (IO.userError path)
      return .scan name
    | _ => return n

-- Reuse the benchmark decoder for column NDVs, widths and bounds.
-- The diagnostic files omit samples. Reject inconsistent statistics across roots.
def columnStats (dir : String) : IO Stats := do
  let mut seen : List (String × Code) := []
  let mut cols : List (String × List (ColumnStats × Nat)) := []
  for q in List.range' 1 22 do
    let data ← IO.FS.readFile s!"{dir}/iceberg-q{q}.stats"
    for line in (data.splitOn "\n").filter (!·.isEmpty) do
      let "scan" :: _ :: "rows" :: rows :: "columns" :: size :: "ndv/bytes/min/max" :: rest :=
        (line.splitOn " ").filter (!·.isEmpty) | throw (IO.userError line)
      let some (name,signature) := fixture.find? fun t => t.2.head? == rows.toNat?
        | throw (IO.userError line)
      let some fields := (size :: rest).mapM String.toNat? | throw (IO.userError line)
      let some (info,[]) := (source name signature.head!).run (fields ++ [0])
        | throw (IO.userError line)
      unless info.cols.length + 1 == signature.length do throw (IO.userError line)
      if let some prev := seen.lookup name then
        unless prev == fields do throw (IO.userError line)
      else
        seen := (name,fields) :: seen
        cols := (name,info.cols) :: cols
  unless cols.length == 8 do throw (IO.userError "missing statistics")
  let col := fun name i => (cols.lookup name).bind fun xs => xs[i]?
  let provider : Statistics.StatsProvider := {
    base := { rows := fun name => ((fixture.lookup name).getD []).headD 0
              columns := fun name i => ((col name i).map Prod.fst).getD {} }
    width := fun name => (cols.lookup name).map List.length
    columnBytes := fun name i => (col name i).map Prod.snd }
  return provider.toStats

def label (p : Physical.Policy) (i : Nat) (n : Node) : String :=
  match n with
  | .join .inner (.const true) .. => "cross"
  | .correlate .. => "correlate"
  | .join .semi .. => "semi"
  | .join .anti .. => "anti"
  | .sort _ _ f _ => if f.isSome then "limit" else "sort"
  | _ => ((reprStr (modeAt p i n)).splitOn ".").getLast!

def report (title : String) (m : MultiRoot) (p : Physical.Policy := default) (detail := false) : IO Unit := do
  let live := m.reachable
  let per := m.roots.map fun r => reachableFrom m.graph [r]
  let names := live.map fun i => label p i (m.graph[i]?.getD (.values [] []))
  IO.println s!"{title} roots={m.roots.length} live={live.length} crossRoot={(live.filter fun i => (per.countP (·.contains i)) > 1).length}"
  IO.println (String.intercalate " " (names.dedup.map fun k => s!"{k}={names.count k}"))
  if detail then
    for (ids,q) in per.zipIdx do
      let ops := ids.map fun i => label p i (m.graph[i]?.getD (.values [] []))
      IO.println s!"Q{q+1} {String.intercalate " " ops}"
    for i in live do
      let qs := per.zipIdx.filterMap fun (ids,q) => if ids.contains i then some (q+1) else none
      if qs.length > 1 then IO.println s!"shared {i} {label p i (m.graph[i]?.getD (.values [] []))} {qs}"

-- One qualifying line from the original SF10 Iceberg table, with dates as epoch days.
def sampleLine : Row :=
  [64,859509,59510,1,21,.num (3083766/100),.num (5/100),.num (2/100),.text "R",.text "F",
   .scalar (.date 9038),.scalar (.date 9026),.scalar (.date 9064),.text "DELIVER IN PERSON",
   .text "REG AIR",.text "ch slyly final, thin platelets."]

def promoLine : Row :=
  [326,421339,46344,7,47,.num (5923457/100),.num (4/100),.num (4/100),.text "N",.text "O",
   .scalar (.date 9389),.scalar (.date 9315),.scalar (.date 9407),.text "NONE",.text "REG AIR",
   .text " special accounts sleep "]

def promoPart : Row :=
  [421339,.text "deep moccasin sandy chocolate hot",.text "Manufacturer#3",.text "Brand#33",
   .text "PROMO BURNISHED BRASS",24,.text "SM BOX",.num (126031/100),.text "ld foxes ca"]

open SummonDB.Stream in
def smoke (m original selected : MultiRoot) (placement : Portfolio.Placement) (p : Physical.Policy) (width : Nat → Nat) : IO Unit := do
  let db : DB := fun _ => []
  let ports := attach (arrangements m p width) (tabulate (seed db) m.graph)
  let mut st : Stream.DBSP.State := ⟨db, DBSnapshot.ofDB db, ports, p⟩
  let batches : List (String × Delta × Delta × List Nat) := [
    ("insert",.insert sampleLine,[],[1,6]), ("idle",[],[],[]),
    ("retract",.delete sampleLine,[],[1,6]),
    ("both",.insert promoLine,.insert promoPart,[1,14]),
    ("part-removed",[],.delete promoPart,[14]),
    ("part-restored",[],.insert promoPart,[14]),
    ("both-removed",.delete promoLine,.delete promoPart,[1,14])]
  for (tag,lines,parts,want) in batches do
    let d : DBDelta := fun name => match name with
      | "lineitem" => lines
      | "part" => parts
      | _ => []
    st := step m st d
    -- Bind the placement to the selected graph before compaction changes
    -- its offsets. A changed snapshot must never reuse these test values.
    let prebuilt := placement.prebuild st.db schemas selected
    unless prebuilt.eval st.db == selected.eval st.db do
      throw (IO.userError s!"prebuilt DAG mismatch at {tag}")
    let expected := original.eval st.db
    let mut changed := []
    for (i,j) in m.roots.zipIdx do
      let port := read st.ports i
      let fresh := Stream.Delta.ofTable expected[j]!
      let actual := port.current.entries
      unless (fresh ++ actual).all (fun c => fresh.weight c.row == actual.weight c.row) do
        throw (IO.userError s!"snapshot mismatch Q{j+1}")
      if port.out.delta.any (fun c => port.out.delta.weight c.row != 0) then changed := changed ++ [j+1]
    unless changed == want do throw (IO.userError s!"{tag} expected {want}, got {changed}")
    IO.println s!"batch={tag} checked={expected.length} changed={changed} Q6={reprStr expected[5]!} Q14={reprStr expected[13]!}"

def main (args : List String) : IO Unit := do
  let graphs ← (List.range' 1 22).mapM fun q => loadTree s!"{args.head!}/iceberg-q{q}.input"
  let some request := OptimizationRequest.ofRoots schemas graphs (.bounded 1)
    | throw (IO.userError "invalid workload")
  let plan := request.plan
  let some (baseStats,_) := statistics fixture [] | throw (IO.userError "stats")
  let stats ← if args.contains "stats" then columnStats args.head! else pure baseStats
  IO.println s!"settings {args.tail} batches=10 changes=100 maintenancePrice=64 width=1"
  let reg := (SummonDB.Catalog.standard stats).filter fun r => r.family == "stream" || r.family == "materialization"
  IO.println s!"rules {(reg.extendDedup Optimizer.workloadRules).rules.map (·.id)}"
  report "input" plan
  (← IO.getStdout).flush
  let norm := (SummonDB.Catalog.standard stats).filter fun r =>
    ["pred.pushdown-join","pred.split-inner-join","join.cross-to-inner"].contains r.id
  let normalizer : Optimizer := { stats, registry := norm }
  let base ← if args.contains "normalize" then do
    let some normalized := normalizer.optimize { plan, sources := schemas, strategy := .bounded 1, physicalDepth := some 0 }
      | throw (IO.userError "invalid raw plan")
    report "normalized" normalized.plan
    pure normalized.plan
  else pure plan
  let o : Optimizer := { stats, registry := reg, updates := some ⟨10,100⟩, prices := { Cost.ResourceWeights.execution with maintenance := 64 } }
  let req := {request with plan := base}
  if args.contains "offers" then
    let some checked := CertifiedPlan.check schemas base | throw (IO.userError "shared")
    let original := base.compact
    for rule in o.withWorkloadRules.registry.rules do
      let offers := (rule.offer checked.val).filter fun a => a.output.dag.compact != original
      unless offers.isEmpty do IO.println s!"initial offer {rule.id} {offers.length}"
    (← IO.getStdout).flush
  let some r := o.withWorkloadRules.optimize req | throw (IO.userError "invalid plan")
  IO.println s!"cost {r.cost} maintenance {r.resources.maintenance} materialization {r.resources.materialization}"
  let placement ← IO.ofExcept (Portfolio.chooseShared r (128*1024*1024) 4)
  IO.println s!"shared={reprStr placement.candidates} selected={reprStr placement.decision}"
  report "selected" r.plan r.policy true
  IO.println s!"tracePorts={r.plan.graph.length} unreachable={r.plan.graph.length-r.plan.reachable.length}"
  let width := fun i => ((r.selected.logical.output.analysis.widthAt i).getD 0)
  let keys := r.plan.reachable.flatMap fun i => arrangementKeys r.plan r.policy width i
  IO.println s!"arrangements={keys.length} physical={reprStr r.policy.decisions}"
  let modes := r.plan.reachable.map fun i => modeAt r.policy i (r.plan.graph[i]?.getD (.values [] []))
  IO.println s!"fallback={modes.countP (·.isFallback)} partial={modes.count .regroup} incremental={modes.countP (fun x => x.coverage == .incremental)}"
  let some c := r.plan.compactChecked | throw (IO.userError "compaction")
  let ds := r.policy.decisions.filterMap fun (i,d) => (c.mapOffset i).map fun j => (j,d)
  let policy := { r.policy with decisions := ds }
  let newWidth := fun i => width c.retained[i]!
  let compactKeys := c.plan.reachable.flatMap fun i => arrangementKeys c.plan policy newWidth i
  IO.println s!"compactPorts={c.plan.graph.length} compactArrangements={compactKeys.length}"
  (← IO.getStdout).flush
  smoke c.plan plan r.plan placement policy newWidth
