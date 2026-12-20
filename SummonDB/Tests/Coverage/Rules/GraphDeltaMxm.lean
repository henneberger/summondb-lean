import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphDeltaMxm
open DAG Verification
open SummonDB.Rules.Graph

private def rules := graphRules.filter (·.id == "graph.delta-mxm")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas
  | "vertices" => some [.number]
  | "base" => some [.number, .number]
  | "inserted" => some [.number, .number]
  | "deleted" => some [.number, .number]
  | _ => none

private def input : MultiRoot :=
  ⟨[.project [.col 0, .col 3] 0,
    .join .inner (.eq (.col 1) (.col 2)) 0 2,
    .union true 0 1,
    .scan "vertices", .scan "base", .scan "inserted", .scan "deleted"],
   [0, 4, 0]⟩

private def expected : MultiRoot :=
  ⟨[.union true 0 2,
    .project [.col 0, .col 3] 0, .join .inner (.eq (.col 1) (.col 2)) 4 6,
    .project [.col 0, .col 3] 0, .join .inner (.eq (.col 1) (.col 2)) 1 6],
   [0, 0, 0]⟩

private def data : DB
  | "vertices" => [[1], [2], [.null]]
  | "base" => [[1, 2], [1, 2], [2, .null], [.null, 2], [1, 3]]
  | "inserted" => [[2, 4], [2, 4], [1, 5], [1, .null]]
  | "deleted" => [[1, 3], [.null, 2]]
  | _ => []

private def inputSchema : Schema := [.number, .number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.delta-mxm"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.delta-mxm" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.delta-mxm" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Sparse.deltaProduct.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Sparse.deltaProduct.sound db _ _, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  let rows := if enabled then input.eval data else input.eval data
  return shape && costOK && r.execute data == rows &&
    r.plan.validate sources ==
      some [[.number, .number], [.number, .number], [.number, .number]] &&
    List.Forall₂ Table.Conforms (r.execute data (Execution.lean)) r.input.schemas

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step Sparse.deltaProduct input = expected ∧
    expected.validate sources = some [inputSchema, inputSchema, inputSchema] ∧
    (expected.eval data).head? = (input.eval data).head? := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false
#guard input.validate sources == some [inputSchema, inputSchema, inputSchema]
#guard (Sparse.deltaProduct.run input).eval data == input.eval data
#guard ((input.eval data).head?.isSome) && ((expected.eval data).head?).isSome
#guard data "base" != [] && data "inserted" != [] && data "deleted" != []
#guard (input.eval data).head?.map List.length == some 6
#guard !((Sparse.deltaProduct.run input).validate sources).isNone
#guard (expected.validate sources).isSome
#guard ((request .exact true).disabled == []) &&
  ((request .exact false).disabled == ["graph.delta-mxm"])

def evidence : Evidence :=
  ⟨"graph.delta-mxm", ``Sparse.deltaProduct, ``sound, ``Optimizer.optimize, ``regression,
   "Delta-aware sparse matrix multiply accepting only the real graph.delta-mxm rule, with repeated roots, shared MVCC base/insert/delete scans, NULLs, duplicates and empty layers"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphDeltaMxm
