import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Coverage.GraphPathMatElide
open DAG Optimizer Verification

private def rules := standardRegistry.rules.filter (·.id == "graph.path-mat-elide")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def elidePass : Pass :=
  SummonDB.Rules.Graph.State.elidePath.toPass "graph.path-mat-elide"

private def sources : Schemas := fun
  | "edges" => some [.number, .number]
  | "seeds" => some [.number, .number]
  | _ => some [.number]

private def edges : Table := [[1, 2], [2, 3], [2, 4], [1, 2], [.null, 2]]

private def data : DB := fun
  | "edges" => edges
  | "seeds" => [[1, 0]]
  | _ => []

/-- Wide traversal input: a two-column seed, an edge scan, and a consumer that
only reads the endpoint column (`es`). The traversal projects the endpoint
(`.col 3`) next to the path payload. -/
private def mkInput (limit : Nat) (path : Expr) (es : List Expr) (seedRows : Table) : MultiRoot :=
  ⟨[.project es 0,
    .repeatUnion ⟨.eq (.col 0) (.col 2), [.col 3, path], true, limit⟩ 0 1,
    .values [.number, .number] seedRows,
    .scan "edges"], [0, 3, 0]⟩

/-- The rewritten plan: the path payload is gone, the traversal keeps the endpoint
only (`.col 2` on the narrowed `delta ++ edge` row with the narrowed condition),
and the seed is narrowed to the endpoint column. -/
private def mkExpected (limit : Nat) (es : List Expr) (seedRows : Table) : MultiRoot :=
  ⟨[.project es 0,
    .repeatUnion ⟨.eq (.col 0) (.col 1), [.col 2], true, limit⟩ 0 3,
    .project [.col 0] 1,
    .values [] [],
    .values [.number, .number] seedRows,
    .scan "edges"], [0, 5, 0]⟩

private def input : MultiRoot := mkInput 2 (.col 1) [.col 0] [[1, 0]]
private def expected : MultiRoot := mkExpected 2 [.col 0] [[1, 0]]

private def root0 : Table := [[1], [2], [2], [3], [4], [3], [4]]
private def expectedRows : List Table := [root0, edges, root0]
private def schemaList : List Schema := [[.number], [.number, .number], [.number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.path-mat-elide"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "graph.path-mat-elide" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.path-mat-elide" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (elidePass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => elidePass.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    MultiRoot.step elidePass input = expected ∧
    (MultiRoot.step elidePass input).validate sources = some schemaList := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == expectedRows &&
    r.plan.validate sources == some schemaList

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

-- The baseline work of the wide plan and the work of the rewritten plan.
#guard opt.objective input == 1903
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.cost == 1705

-- Actual selection: the elided plan is a reachable candidate and the winner.
#guard Id.run do
  let req := request .exact true
  let some r := opt.optimize req | return false
  let xs := enumerate (Candidate.steps opt req r.input) (Candidate.initial opt req r.input)
  return xs.any (fun x => x.logical.output.dag == expected) && xs.contains r.selected &&
    xs.all (fun x => r.cost ≤ x.price)

/-! ## Positive variants: different consumer expressions, limits, data -/

private def variantRequest (m : MultiRoot) (strategy : Strategy) : OptimizationRequest :=
  { plan := m, sources, strategy }

private def checkVariant (db : DB) (m want : MultiRoot) (rows : List Table)
    (schemas : List Schema) (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (variantRequest m strategy) | return false
  return r.plan == want && r.cost < opt.objective m &&
    r.execute db == rows && r.plan.validate sources == some schemas

-- Duplicate-column consumer that still only reads the endpoint column.
private def v2Input : MultiRoot := mkInput 2 (.col 1) [.col 0, .col 0] [[1, 0]]
private def v2Expected : MultiRoot := mkExpected 2 [.col 0, .col 0] [[1, 0]]
private def v2Root0 : Table := [[1, 1], [2, 2], [2, 2], [3, 3], [4, 4], [3, 3], [4, 4]]
private def v2Rows : List Table := [v2Root0, edges, v2Root0]
private def v2Schemas : List Schema :=
  [[.number, .number], [.number, .number], [.number, .number]]

#guard checkVariant data v2Input v2Expected v2Rows v2Schemas .exact
#guard checkVariant data v2Input v2Expected v2Rows v2Schemas (.bounded 1)

-- A different path expression, a scalar expression in the payload slot, and a chain
-- database exercising each hop bound 0..3.
private def chainEdges : Table := [[1, 2], [2, 3], [3, 4], [4, 5]]
private def chainData : DB := fun _ => chainEdges

private def chainRoot0 : Nat → Table
  | 0 => [[1]]
  | 1 => [[1], [2]]
  | 2 => [[1], [2], [3]]
  | 3 => [[1], [2], [3], [4]]
  | _ => []

private def chainInput (limit : Nat) : MultiRoot :=
  mkInput limit (.add (.col 1) (.lit 0)) [.col 0] [[1, 0]]
private def chainExpected (limit : Nat) : MultiRoot := mkExpected limit [.col 0] [[1, 0]]
private def chainRows (limit : Nat) : List Table :=
  [chainRoot0 limit, chainEdges, chainRoot0 limit]

#guard checkVariant chainData (chainInput 1) (chainExpected 1) (chainRows 1) schemaList .exact
#guard checkVariant chainData (chainInput 2) (chainExpected 2) (chainRows 2) schemaList .exact
#guard checkVariant chainData (chainInput 3) (chainExpected 3) (chainRows 3) schemaList .exact
#guard checkVariant chainData (chainInput 3) (chainExpected 3) (chainRows 3) schemaList (.bounded 1)
#guard checkVariant chainData (chainInput 3) (chainExpected 3) (chainRows 3) schemaList (.hep 1)

-- Limit 0: the rewrite is offered but, being cost-neutral-or-worse at estimate, the
-- optimizer's actual winner is the original plan. Pin the offered plan via enumerate.
#guard Id.run do
  let req := variantRequest (chainInput 0) .exact
  let some r := opt.optimize req | return false
  let xs := enumerate (Candidate.steps opt req r.input) (Candidate.initial opt req r.input)
  return r.plan == chainInput 0 &&
    xs.any (fun x => x.logical.output.dag == chainExpected 0) &&
    xs.contains r.selected && xs.all (fun x => r.cost ≤ x.price) &&
    r.execute chainData == chainRows 0 &&
    r.plan.validate sources == some schemaList

-- Empty edge relation: only the seed survives.
private def emptyEdgeData : DB := fun _ => []
#guard checkVariant emptyEdgeData (mkInput 2 (.col 1) [.col 0] [[1, 0]])
  (mkExpected 2 [.col 0] [[1, 0]]) [[[1]], [], [[1]]]
  [[.number], [.number, .number], [.number]] .exact

-- Empty seed: the traversal produces no rows. The rewrite is offered but the
-- estimate is cost-neutral here, so pin the offered plan and actual winner.
#guard Id.run do
  let req := variantRequest (mkInput 2 (.col 1) [.col 0] []) .exact
  let some r := opt.optimize req | return false
  let xs := enumerate (Candidate.steps opt req r.input) (Candidate.initial opt req r.input)
  return xs.any (fun x => x.logical.output.dag == mkExpected 2 [.col 0] []) &&
    xs.contains r.selected && xs.all (fun x => r.cost ≤ x.price) &&
    r.execute data == [[], edges, []] &&
    r.plan.validate sources == some schemaList

-- NULL and duplicate seed rows survive the rewrite unchanged.
private def dupSeed : Table := [[1, 0], [1, 0], [.null, 0]]
private def dupRoot0 : Table :=
  [[1], [1], [.null], [2], [2], [2], [2], [3], [4], [3], [4], [3], [4], [3], [4]]
#guard checkVariant data (mkInput 2 (.col 1) [.col 0] dupSeed)
  (mkExpected 2 [.col 0] dupSeed) [dupRoot0, edges, dupRoot0]
  [[.number], [.number, .number], [.number]] .exact

/-! ## Negative controls: valid plans where the rewrite must not fire -/

private def checkReject (m : MultiRoot) (rows : List Table) (schemas : List Schema)
    (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (variantRequest m strategy) | return false
  return r.plan == m && r.cost == opt.objective m &&
    r.execute data == rows && r.plan.validate sources == some schemas

-- The consumer reads the path payload column itself.
private def nmPathRead : MultiRoot := mkInput 2 (.col 1) [.col 1] [[1, 0]]
private def nmPathReadRows : List Table :=
  [[[0], [0], [0], [0], [0], [0], [0]], edges, [[0], [0], [0], [0], [0], [0], [0]]]
#guard checkReject nmPathRead nmPathReadRows schemaList .exact
#guard checkReject nmPathRead nmPathReadRows schemaList (.bounded 1)

-- The condition is not syntactically the endpoint equijoin `wide`.
private def nmCondition : MultiRoot :=
  ⟨[.project [.col 0] 0,
    .repeatUnion ⟨.and (.eq (.col 0) (.col 2)) (.const true), [.col 3, .col 1], true, 2⟩ 0 1,
    .values [.number, .number] [[1, 0]],
    .scan "edges"], [0, 3, 0]⟩
#guard checkReject nmCondition expectedRows schemaList .exact
#guard checkReject nmCondition expectedRows schemaList (.bounded 1)

-- The traversal projection is not the `[.col 3, path]` payload shape.
private def nmProject : MultiRoot :=
  ⟨[.project [.col 0] 0,
    .repeatUnion ⟨.eq (.col 0) (.col 2), [.col 2, .col 1], true, 2⟩ 0 1,
    .values [.number, .number] [[1, 0]],
    .scan "edges"], [0, 3, 0]⟩
private def nmProjectRoot0 : Table := [[1], [1], [1], [1], [1], [1], [1]]
private def nmProjectRows : List Table := [nmProjectRoot0, edges, nmProjectRoot0]
#guard checkReject nmProject nmProjectRows schemaList .exact

-- The seed width is not certified (`rowWidthProperty` is `none` for a scan).
private def nmScanSeed : MultiRoot :=
  ⟨[.project [.col 0] 0,
    .repeatUnion ⟨.eq (.col 0) (.col 2), [.col 3, .col 1], true, 2⟩ 0 1,
    .scan "seeds",
    .scan "edges"], [0, 3, 0]⟩
#guard checkReject nmScanSeed expectedRows schemaList .exact

-- The traversal is set semantics (`all = false`), not a bag walk.
private def nmSetSemantics : MultiRoot :=
  ⟨[.project [.col 0] 0,
    .repeatUnion ⟨.eq (.col 0) (.col 2), [.col 3, .col 1], false, 2⟩ 0 1,
    .values [.number, .number] [[1, 0]],
    .scan "edges"], [0, 3, 0]⟩
private def nmSetRoot0 : Table := [[1], [2], [3], [4]]
private def nmSetRows : List Table := [nmSetRoot0, edges, nmSetRoot0]
#guard checkReject nmSetSemantics nmSetRows schemaList .exact

def evidence : Evidence :=
  ⟨"graph.path-mat-elide", ``SummonDB.Rules.Graph.State.elidePath, ``sound, ``Optimizer.optimize,
   ``regression,
   "Elide the unread path/relationship-list payload column of a bag repeatUnion whose condition is an endpoint equijoin over a two-column seed, for any consumer projection that reads only the endpoint column; shared edge scan and repeated multi-root outputs, NULL and duplicate rows, empty and bounded variants"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphPathMatElide
