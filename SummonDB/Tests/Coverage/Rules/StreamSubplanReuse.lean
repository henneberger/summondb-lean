import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSubplanReuse
open DAG Verification SummonDB.Stream

private def rules := standardRegistry.rules.filter (·.id == "materialize.share")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def keep : Pred := .isNotNull (.col 0)

private def sources : Schemas := fun _ => some [.number]

/-- Two sinks derived from one filtered source: `clean` (filter) and `alerts` (project). -/
private def input : MultiRoot :=
  ⟨[.filter keep 0, .project [double] 0, .scan "clicks"], [0, 1]⟩

/-- After reuse the single source scan and single filter are shared by both roots. -/
private def shared : Graph :=
  [.project [double] 1, .filter keep 0, .scan "clicks"]

private def expected : MultiRoot := ⟨shared, [0, 1]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [9]]

private def rowsFilter : Table := [[4], [4], [9]]
private def rowsProject : Table := [[8], [8], [18]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["materialize.share"] }

private def scans : Graph → Bool := by
  intro g; exact g.countP (fun | .scan .. => true | _ => false) == 1

private def filters : Graph → Bool := by
  intro g; exact g.countP (fun | .filter .. => true | _ => false) == 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "materialize.share" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem schema_shape :
    input.validate sources = some [[.number], [.number]] ∧
    expected.validate sources = some [[.number], [.number]] := by decide

/-- Reuse of the shared filtered source is semantics preserving on every conforming database,
and the optimizer keeps the validated schema of every root. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sound :
    "materialize.share" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB), expected.eval db = input.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms sources →
      r.plan.validate sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db
    have h : expected.eval db = [rowsFilter, rowsProject] := by decide
    have h2 : input.eval db = [rowsFilter, rowsProject] := by decide
    rw [h, h2]
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem regression :
    MultiRoot.step Materialize.share input = expected ∧
    scans expected.graph = true ∧ filters expected.graph = true ∧
    expected.validate sources = some [[.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return r.plan == plan && costOK && scans r.plan.graph &&
    r.execute data == [rowsFilter, rowsProject] &&
    r.plan.validate sources == some [[.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard input.validate (fun _ => some [.number, .number]) == none
#guard expected.eval (fun _ => []) == [[], []]
#guard scans input.graph == false
#guard filters input.graph == false

/-- Independent concrete row check for the shared arrangement used by both consumers. -/
private def arr : Arrangement := Arrangement.init [.col 0] (Snapshot.ofTable data "clicks")

set_option maxHeartbeats 2000000 in
theorem arrangement_rows :
    (arr.lookupTable [4]).Perm [[4], [4]] ∧
    (Arrangement.init [.col 0] (Snapshot.ofTable data "clicks")).lookupTable [.null] |>.Perm [[.null]] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem arrangement_sound : ∀ (db : DB) (d : Delta) (k₁ k₂ : Row),
    db.Conforms sources →
    (Arrangement.init [.col 0] (Snapshot.ofTable (db "clicks"))).Valid ∧
    ((Arrangement.init [.col 0] (Snapshot.ofTable (db "clicks"))).lookupTable k₁).Perm
      ((Snapshot.ofTable (db "clicks")).toTable.filter
        fun r => SummonDB.project [.col 0] r == k₁) := by
  intro db d k₁ k₂ _
  exact ⟨Snapshot.valid_ofTable _, Arrangement.lookupTable_perm (Snapshot.valid_ofTable _) k₁⟩

def evidence : Evidence :=
  ⟨"stream.subplan-reuse", ``Materialize.share, ``sound, ``Optimizer.optimize, ``regression,
   "One filtered scan fanned out to two sinks (filter + project), NULL and duplicate rows, exact/bounded/hep and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamSubplanReuse
