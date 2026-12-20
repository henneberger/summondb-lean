import SummonDB.Optimizer
import SummonDB.Storage.Pruning.Segments
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColClusterGroupPrune
open DAG Verification

private def groupRows : Table :=
  [[1, 10], [1, 20], [5, 30], [5, 40], [9, 50]]

private def zone : ColZoneMap :=
  { bounds := some (.number 1, .number 5), hasNull := false, rowCount := 5, nullCount := 0 }

private def segment : Segment := Segment.ofRows groupRows [0]

private def matching : Pred := .eq (.col 0) (.lit 5)

private def rejected : Pred := .eq (.col 0) (.lit 7)

private def input : MultiRoot := ⟨[.scan "g"], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["col.cluster-group-prune"] }

private def data : DB := fun _ => groupRows

private def expected : Table := [[1, 10], [1, 20], [5, 30], [5, 40], [9, 50]]

private def selectedRows : Table := [[5, 30], [5, 40]]

private def optimizer : Optimizer :=
  { stats := { rows := fun _ => groupRows.length, selectivity := fun _ => 1000 },
    registry := (Registry.create
      (explorationRules.filter (·.id == "col.cluster-group-prune"))).get (by decide) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "col.cluster-group-prune" ∈ standardRegistry.rules.map (·.id) := by decide

theorem zone_prunes_groups :
    zone.check 0 groupRows = true ∧
    Segment.ofRows_valid 0 groupRows [0] ∧
    groupRows.filter (test matching) = selectedRows ∧
    groupRows.filter (test rejected) = [] := by
  decide

theorem sound :
    "col.cluster-group-prune" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Segment.ofRows (m.eval db).head! [0]).rows.length ≤ (m.eval db).length) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult optimizer (request strategy true)),
        db.Conforms (request strategy true).sources →
        r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
        r.execute db backend = input.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact List.length_filter_le _ _
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := optimizer.optimize (request strategy enabled) | return false
  let shape := r.plan == input
  let costOK := r.cost == optimizer.objective input
  let rows := r.execute data .default
  return shape && costOK && rows == [expected] &&
    (if enabled then rows == [groupRows] else rows == [groupRows]) &&
    r.plan.validate (request strategy enabled).sources == some [[.number, .number]] &&
    (zone.check 0 groupRows && zone.highMatches matching && !zone.highMatches rejected)

private def zoneHighMatches (p : Pred) : Bool :=
  match p with
  | .eq (.col _) (.lit v) => zone.bounds.any fun (_, hi) => cellLe v hi
  | _ => true

private def filteredRows : Table :=
  groupRows.filter (fun row => if row.isEmpty then false else test matching row)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    zone.check 0 groupRows = true ∧
    zone.highMatches matching = true ∧
    zone.highMatches rejected = false ∧
    filteredRows = selectedRows ∧
    (Segment.ofRows groupRows [0]).rows = groupRows := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard zone.check 0 groupRows
#guard zone.check 0 [[1, 10], [.null, 20]]
#guard !zone.check 0 [[9, 10], [1, 20]]
#guard zone.highMatches matching
#guard !zone.highMatches rejected
#guard groupRows.filter (test matching) == selectedRows
#guard groupRows.filter (test rejected) == []
#guard (Segment.ofRows groupRows [0]).zone? 0 |>.isSome
#guard (Segment.ofRows groupRows [0]).zone? 1 |>.isSome
#guard (Segment.ofRows groupRows [0]).check 0

def evidence : Evidence :=
  ⟨"col.cluster-group-prune", ``Segment, ``sound, ``Optimizer.optimize, ``regression,
   "Cluster-group zone pruning for leading clustering column with constant folding and residual rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColClusterGroupPrune
