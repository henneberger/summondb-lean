import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecSchemaShapeReduce
open DAG Verification

private def rules := graphRules.filter (·.id == "rec.schema-shape-reduce")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def edgeSchema : Schema := [.number, .number]
private def seedSchema : Schema := [.number]
private def sources : Schemas := fun name =>
  if name == "edge" then some edgeSchema else some seedSchema

private def edgeRows : Table := [[1, 2], [2, 3], [3, 1], [.null, 4], [4, .null]]
private def seedRows : Table := [[1], [.null], [2], [2]]
private def data : DB := fun name => if name == "edge" then edgeRows else seedRows

private def spec (limit : Nat) : RepeatSpec :=
  ⟨.eq (.col 0) (.col 1), [.col 1], false, limit⟩

private def input (limit : Nat) : MultiRoot :=
  ⟨[.repeatUnion (spec limit) 0 1, .values seedSchema seedRows, .scan "edge"],
    [0, 2, 0]⟩

private def reduced (limit : Nat) : MultiRoot :=
  ⟨[.repeatUnion {spec limit with limit := 1} 0 1, .values seedSchema seedRows, .scan "edge"],
    [0, 2, 0]⟩

private def untouched (limit : Nat) : MultiRoot := input limit

private def request (limit : Nat) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input limit, sources := sources, strategy,
    disabled := if enabled then [] else ["rec.schema-shape-reduce"] }

theorem registered : "rec.schema-shape-reduce" ∈ standardRegistry.rules.map (·.id) := by decide

theorem registeredOnce : (standardRegistry.rules.filter (·.id == "rec.schema-shape-reduce")).length = 1 := by
  decide

theorem sound :
    "rec.schema-shape-reduce" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Boundary.schemaReduce.run m).eval db = m.eval db) ∧
    ∀ (limit : Nat) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request limit strategy true)),
      db.Conforms sources →
      r.plan.validate sources = (request limit strategy true).plan.validate sources ∧
      r.execute db backend = (request limit strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Boundary.schemaReduce.preserves db m, ?_⟩
  intro limit strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def rewrites (limit : Nat) : Bool :=
  let out := MultiRoot.step Boundary.schemaReduce (input limit)
  out == reduced limit &&
    out.validate sources == some [[.number], [.number], [.number]]

private def stays (limit : Nat) : Bool :=
  let out := MultiRoot.step Boundary.schemaReduce (input limit)
  out == untouched limit &&
    out.validate sources == some [[.number], [.number], [.number]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    rewrites 2 ∧ rewrites 3 ∧ rewrites 7 ∧
    stays 0 ∧ stays 1 ∧
    (MultiRoot.step Boundary.schemaReduce (input 2)).validate sources =
      some [[.number], [.number], [.number]] := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem rewriteSchemaPinned :
    let out := MultiRoot.step Boundary.schemaReduce (input 2)
    out = reduced 2 ∧ out.tables = input 2 |>.tables ∧
    out.roots = [0, 2, 0] ∧
    (out.mul 0).limit = 1 := by
  decide

private def check (limit : Nat) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request limit strategy enabled) | return false
  let plan := if enabled && 1 < limit then reduced limit else untouched limit
  let baseline := opt.objective (input limit)
  let costOK := if enabled && 1 < limit then r.cost < baseline else r.cost == baseline
  let expected := (input limit).eval data
  return r.plan == plan && costOK && r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data (Execution.seq) == expected

#guard check 2 .exact true
#guard check 3 .exact true
#guard check 7 .exact true
#guard check 2 (.bounded 1) true
#guard check 3 (.bounded 1) true
#guard check 2 (.hep 1) true
#guard check 3 (.hep 1) true
#guard check 2 .exact false
#guard check 3 (.bounded 1) false
#guard check 1 .exact true
#guard check 0 .exact true

#guard Boundary.schemaReduce.match? (.repeatUnion (spec 2) 0 1) = true
#guard Boundary.schemaReduce.match? (.repeatUnion (spec 1) 0 1) = false
#guard Boundary.schemaReduce.match? (.repeatUnion (spec 0) 0 1) = false
#guard Boundary.schemaReduce.match? (.scan "edge") = false

private def expectedRows : List Table := [input 2 |>.eval data |>.length] |> fun _ =>
  (input 2).eval data

#guard (input 2).eval data = (reduced 2).eval data
#guard (input 3).eval data = (reduced 3).eval data
#guard (input 1).eval data = (untouched 1).eval data
#guard (input 0).eval data = (untouched 0).eval data
#guard (input 2).eval data = expectedRows
#guard data.Conforms sources

def evidence : Evidence :=
  ⟨"rec.schema-shape-reduce", ``Boundary.schemaReduceRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "Schema-shape recursion reduction pinning repeatUnion limit above one to the limit-one form on a shared scan with repeated roots, NULLs, duplicates and an unchained edge relation"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecSchemaShapeReduce
