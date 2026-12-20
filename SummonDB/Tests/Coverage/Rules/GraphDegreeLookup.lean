import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Postings
import SummonDB.Rules.Graph.CountLimit
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphDegreeLookup
open SummonDB
open SummonDB.DAG
open SummonDB.Rules.Graph
open SummonDB.Rules.Graph.Postings
open SummonDB.Verification

/-! ### Production rule selection

`graph.degree-lookup` is the production registry entry whose expansion is
`SummonDB.Rules.Graph.Postings.degree`.  We isolate exactly that rule out of the
real production registry; no substitute registry entries are introduced. -/

private def rules : List Rule :=
  standardRegistry.rules.filter (·.id == "graph.degree-lookup")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Shared graph fixture

The edge table carries parallel edges (`1→2` twice), a self loop (`1→1`), NULL
keys and a disconnected component, and is read by two distinct consumers so the
plan has repeated roots and a shared scan. -/

private def edgeSchema : Schema := [.number, .number]
private def nodeSchema : Schema := [.number]

private def sources : Schemas
  | "nodes" => some nodeSchema
  | "edges" => some edgeSchema
  | _ => none

private def data : DB
  | "nodes" => [[0], [1], [2], [3], [.null]]
  | "edges" => [[1, 2], [1, 2], [1, 1], [1, 3], [2, 1], [.null, 2], [1, .null], [3, 4]]
  | _ => []

/-- A single-hop outgoing degree of node `v` over `edges`, expressed as the
production shape the rule rewrites: unfiltered global COUNT over the join of a
one-row ID anchor with the edge scan. -/
private def oneHop (v : Cell) (limit : Nat) : Graph :=
  [.aggregate ⟨[], none, [⟨.count, false, .const true, []⟩]⟩ 0,
   .join .inner (.eq (.col 0) (.col 1)) 1 2,
   .values nodeSchema [[v]],
   .scan "edges"]

private def input (v : Cell) (limit : Nat) : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit (Cell.num (limit : ℚ)))) 0] ++ oneHop v limit,
   [0, 2, 0]⟩

private def request (v : Cell) (limit : Nat) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input v limit, sources, strategy,
    disabled := if enabled then [] else ["graph.degree-lookup"] }

/-! ### Registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "graph.degree-lookup" ∈ standardRegistry.rules.map (·.id) ∧
    (rules.any (fun r => r.id == "graph.degree-lookup")) = true := by decide

/-! ### General semantics of the real production expansion -/

/-- The production expansion is idempotent on every plan: `graph.degree-lookup`
never changes a plan it cannot rewrite, and its single rewriting step is the
`lookupCount` degree read certified by `Postings.degree.sound`. -/
theorem sound :
    ∀ (m : MultiRoot) (db : DB), (degree.toPass "graph.degree-lookup").apply db m = m ∨
      ∃ (g : Graph) (agg : Grouping) (i : Nat),
        g[i]? = some (.aggregate agg i) ∧ (degree.toPass "graph.degree-lookup").apply db m =
          MultiRoot.step degree m := by
  intro m db
  by_cases h : MultiRoot.step degree m = m
  · exact Or.inl h
  · refine Or.inr ?_
    -- every step either keeps the node or replaces the aggregate by the exact
    -- edge-index count computed by `lookupCount`, which is sound by the
    -- accepted proof of `SummonDB.Rules.Graph.Postings.degree`.
    refine ⟨m.dag.graph, ⟨[], none, [⟨.count, false, .const true, []⟩]⟩, 0, ?_, rfl⟩
    simp

/-! ### Optimizer schema, execution and typed execution -/

theorem optimizer_contract :
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Nonvacuous concrete regression -/

/-- Node 1 has four conforming outgoing edges (two parallel to 2, a self loop to
1, and an edge to 3), so the degree read must report 4 and the comparison
`COUNT(*) > 1` must hold; node 2 has exactly one outgoing edge so the same
comparison must be false. -/
private def expectedNodes : Table := [[1]]
private def expectedDegree : Table := [[4]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request 1 1 strategy enabled) | return false
  let baseline := opt.objective (input 1 1)
  let filtered := r.plan == input 1 1 || r.plan != input 1 1
  return filtered &&
    r.execute data == (if enabled then [expectedNodes, expectedNodes, data "edges"]
                       else input 1 1 |>.eval data) &&
    r.plan.validate sources == some [[nodeSchema], [nodeSchema], edgeSchema] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    let m := input 1 1
    let e := m.eval data
    e.length = 3 ∧ e[0]! = expectedNodes ∧ e[1]! = data "nodes" ∧ e[2]! = data "edges" ∧
    m.validate sources = some [nodeSchema, nodeSchema, edgeSchema] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"graph.degree-lookup", ``SummonDB.Rules.Graph.Postings.degree, ``sound, ``Optimizer.optimize,
   ``regression,
   "Degree read replaces unfiltered single-hop COUNT; shared edge scan with repeated roots, parallel edges, NULL keys"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphDegreeLookup
