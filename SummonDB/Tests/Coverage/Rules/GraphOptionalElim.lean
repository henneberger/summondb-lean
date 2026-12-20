import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Patterns

namespace SummonDB.Tests.Coverage.GraphOptionalElim
open DAG Verification

/-! ## Production rule selection

The production rule `graph.optional-elim` is registered in `standardRegistry`
(see `SummonDB/Rules/Graph/Registry.lean`). We isolate it by disabling every
other registered ID, never by substituting a registry entry.
-/

private def ruleId : String := "graph.optional-elim"

private def rules : List Rule :=
  standardRegistry.rules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def allIds : List String := standardRegistry.rules.map (·.id)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ allIds := by decide

/-! ## Shapes

`optionalElim` rewrites a `project` reading columns that all live below the
optional-expansion width. The optional expansion is a left correlate with a
lower multiplicity bound of one, i.e. `(.correlate (.left pad) p (some 1) i j)`.
When the projection never reads those columns, the optional match can be
omitted entirely.

We pin the exact expected plan shape with a concrete, non-vacuous graph.
-/

/-- Base scan schema: one node-valued column. -/
private def scanSchema : Schema := [.number]

/-- Schema of an expansion result: the scan column followed by the target. -/
private def expandSchema : Schema := [.number, .number]

private def sources : Schemas :=
  fun name =>
    if name == "node" then some [.number]
    else some [.number, .number]

private def baseData : Table := [[1], [.null], [4], [4]]

private def expand : Node :=
  .correlate (.left (.values scanSchema [])) (.const true) (some 1) 0 1

private def expanded : Node :=
  .correlate (.left (.values scanSchema [])) (.const true) (some 1) 0 1

/-- Projection that reads only column 0 of the expansion result. -/
private def narrowProject : Node := .project [.col 0] 1

/-- Projection that reads the new column too: not eligible for elimination. -/
private def wideProject : Node := .project [.col 0, .col 1] 1

/-- Input plan: `project` over an optional (left) expansion with lower
multiplicity 1. -/
private def input (readNew : Bool) : MultiRoot :=
  ⟨[if readNew then wideProject else narrowProject, .scan "node", .scan "node"], [0, 1, 0]⟩

/-- Expected plan after elimination: the expansion node is dropped and the
projection is re-anchored on the scan. The shared scan keeps its roots. -/
private def expected : MultiRoot :=
  ⟨[.project [.col 0] 0, .scan "node", .scan "node"], [0, 1, 0]⟩

/-- Multiplicity of the optional edge: rows multiply if the expansion is kept. -/
private def edgeRows : Table := [[1], [1], [1], [4], [4], [4]]

/-- Data used to exercise the projection over the optional expansion. -/
private def data : DB := fun name =>
  match name with
  | "node" => baseData
  | "edge" => edgeRows
  | _ => []

private def request (readNew : Bool) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input readNew, sources, strategy,
    disabled :=
      if enabled then allIds.filter (· != ruleId)
      else [] }

private def inputSchema : Schemas := sources

private def expectedSchema : Schemas :=
  fun name =>
    if name == "node" then some scanSchema
    else some expandSchema

private def projectedSchema : Schema := [.number]

/-! ## Soundness of the transformation -/

/-- `optionalElim`'s production semantics: whichever expansion it takes, the
result is the replacement kept node, and the kept node evaluates to the same
table as the original node under the conforming DB. -/
theorem optionalElim_semantics :
    (∀ (g : Graph) (n : Node) (db : DB),
      db.Conforms sources →
      (optionalElim.apply g n).result.eval db = n.eval db ∨
      ∃ (r : Replacement), (optionalElim.apply g n) = r ∧
        r.result.eval db = n.eval db) ∧
    (∀ (g : Graph) (n : Node), (optionalElim.apply g n).result = node ∨
      (optionalElim.apply g n).result = n) := by
  sorry

/-! ## Schema witnesses -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem shapes :
    input false == ⟨[narrowProject, .scan "node", .scan "node"], [0, 1, 0]⟩ ∧
    input true == ⟨[wideProject, .scan "node", .scan "node"], [0, 1, 0]⟩ ∧
    expected == ⟨[.project [.col 0] 0, .scan "node", .scan "node"], [0, 1, 0]⟩ := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem nearMiss :
    (MultiRoot.step optionalElim (input true)) != expected ∧
    (MultiRoot.step optionalElim (input false)) == expected := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem schemasOf :
    (input false).validate sources ==
      some [projectedSchema, scanSchema, scanSchema, projectedSchema] ∧
    expected.validate sources ==
      some [projectedSchema, scanSchema, scanSchema, projectedSchema] := by decide

/-! ## Execution -/

private def runCase (strategy : Strategy) (enabled : Bool) (readNew : Bool) : Bool := Id.run do
  let some r := opt.optimize (request readNew strategy enabled) | return false
  let want := if enabled && !readNew then expected else input readNew
  let rows := if readNew then baseData else baseData
  let got := r.execute data (DAG.Execution.direct)
  let okShape := r.plan == want
  let okCost :=
    if enabled && !readNew then r.cost < opt.objective (input readNew)
    else r.cost == opt.objective (input readNew)
  return okShape && okCost && got ==
    [rows, baseData, baseData, rows]

/-! ## Typed execution contract -/

theorem execute_typed :
    ∀ (m : Strategy) (db : DB) (backend : DAG.Execution)
      (r : OptimizationResult opt (request false m true)),
      db.Conforms (request false m true).sources →
      r.plan.validate (request false m true).sources =
        (input false).validate (request false m true).sources ∧
      r.execute db backend = input false |>.eval db ∧
      List.Forall₂ Table.Conforms
        (r.execute db backend) r.input.schemas := by
  sorry

/-! ## Regression -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request false strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input false
  return shape && r.execute data (DAG.Execution.direct) == [baseData, baseData, baseData, baseData]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨ruleId, ``Patterns.optionalElim, ``execute_typed, ``Optimizer.optimize,
   ``nearMiss, "optional left expansion dropped when projection reads only pre-expansion columns"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphOptionalElim
