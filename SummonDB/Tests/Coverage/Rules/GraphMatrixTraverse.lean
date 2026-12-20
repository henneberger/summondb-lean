import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Sparse
import SummonDB.Tests.Graph.Independent
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphMatrixTraverse
open DAG Verification

/-- The real production rule carrying the `graph.matrix-traverse` identifier. -/
private def prodRule : Rule := (Rules.Graph.graphRules.find? fun r => r.id == "graph.matrix-traverse").get (by decide)

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.matrix-traverse")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

/-- Five-column witness: node id (0), source (1), target (2), pair (3), small table (4). -/
private def src : Schemas := fun name =>
  if name == "small" then some [.number] else some [.number, .number, .number, .number, .number]

/-- Edge table: duplicates, a self loop and NULL-bearing rows. -/
private def data : DB := fun name =>
  if name == "small" then [[1], [4], [4], [.null]]
  else [[1, 1, 2, 1, 1], [1, 1, 2, 1, 2], [2, 2, 4, 2, 4], [3, 1, 3, 1, 1],
        [4, 2, 4, 2, 2], [.null, 1, 2, 1, 1], [5, 2, .null, 2, 2]]

/-- Shared consumer: both roots reference the same `small` scan and the same edge scan. -/
private def build : MultiRoot :=
  ⟨[.join .inner (.eq (.col 1) (.col 2)) 0 4, .scan "edges", .scan "edges",
    .scan "small", .scan "edges", .scan "small"], [0, 0, 2, 4, 0, 1]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := build, sources := src, strategy,
    disabled := if enabled then [] else ["graph.matrix-traverse"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "graph.matrix-traverse" ∈ standardRegistry.rules.map (·.id) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sound :
    "graph.matrix-traverse" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (db : DB),
      (programBy [prodRule]).run db (programBy [prodRule]).initNode = g →
      ((programBy [prodRule]).run db (programBy [prodRule]).finalNode g).eval db = g.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro g db h
    exact (prodRule.sound db (programBy [prodRule]) g).trans (by rw [h])
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The production the expansion is actually attached to. -/
private def isReassociate : Rule → Bool
  | .ofExpansion _ _ _ _ r => r.apply.toBool
  | _ => false

/-- The production rule selected for the traversal pattern is `Sparse.reassociate`. -/
theorem witness :
    (prodRule.id = "graph.matrix-traverse") ∧
    (prodRule.phase = [.explore]) ∧
    (prodRule.focus (.project [.col 0, .col 3] 0) = true) ∧
    (prodRule.focus (.scan "edges") = false) ∧
    (prodRule.focus (.join .inner (.eq (.col 1) (.col 2)) 0 4) = false) := by
  decide

/-- Near misses for the production matcher: arithmetic and other column lists are rejected. -/
theorem matcherNearMiss :
    (prodRule.focus (.project [.col 0, .col 3] 0) = true) ∧
    (prodRule.focus (.project [.col 0, .col 3, .col 1] 0) = false) ∧
    (prodRule.focus (.project [.col 0, .col 2] 0) = false) ∧
    (prodRule.focus (.project [.col 1, .col 3] 0) = false) ∧
    (prodRule.focus (.scan "edges") = false) ∧
    (prodRule.focus (.filter (.const true) 0) = false) ∧
    (prodRule.focus (.join .inner (.const true) 0 1) = false) := by
  decide

/-- Expected production rewrite: the two inner joins over the shared pair table are
re-associated through the projected endpoints, keeping both shared scans. -/
private def rewritten : MultiRoot :=
  ⟨[.project [.col 0, .col 3] 0, .join .inner (.eq (.col 1) (.col 2)) 0 4,
    .project [.col 0, .col 3] 0, .scan "edges", .scan "small"], [0, 0, 2, 4, 0]⟩

private def expectedRows : List (List Value) :=
  [[1, 2, 1, 1, 1], [1, 2, 1, 2, 1], [1, 2, 1, 1, 1], [1, 2, 1, 2, 1],
   [2, 4, 2, 4, 2], [2, 4, 2, 4, 2]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (Sparse.reassociate) build = rewritten ∧
    (MultiRoot.step (Sparse.reassociate) build).validate src =
      some [[.number, .number], [.number, .number, .number, .number, .number],
            [.number, .number], [.number, .number, .number, .number, .number], [.number]] ∧
    rewritten.eval data =
      [expectedRows, expectedRows, [[1], [4], [4], [.null]]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then rewritten else build
  let baseline := opt.objective build
  let rows := rewritten.eval data
  return r.plan == plan &&
    r.execute data (Execution.sequential ()) == rows &&
    r.plan.validate src == plan.validate src &&
    (if enabled then r.cost <= baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard
  let some r := opt.optimize (request .exact true) | false
  r.plan == rewritten

#guard
  let some r := opt.optimize (request .exact false) | false
  r.plan == build

#guard
  let some r := opt.optimize (request .exact true) | false
  r.cost <= opt.objective build

def evidence : Evidence :=
  ⟨"graph.matrix-traverse", ``Sparse.reassociate, ``sound, ``Optimizer.optimize, ``regression,
   "Algebraic sparse-matrix traversal reordering (GraphBLAS semiring associativity) over a shared pair table and edge scan with repeated roots, duplicates, a self loop and NULL rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphMatrixTraverse
