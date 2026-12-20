import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphCypherToSql
open DAG Verification

private def ruleId := "graph.cypher-to-sql"

private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def nodeSchema : Schema := [.number]
private def edgeSchema : Schema := [.number, .number]

private def sources : Schemas
  | "seeds" => some nodeSchema
  | "edges" => some edgeSchema
  | "nodes" => some nodeSchema
  | _ => none

/-- Shared adjacency with a cycle, duplicate edges, a self loop, and NULL endpoints. -/
private def data : DB
  | "seeds" => [[1], [2], [1], [.null]]
  | "edges" => [[1, 2], [2, 1], [1, 1], [1, 2], [2, 3], [.null, 1], [3, .null]]
  | "nodes" => [[1], [2], [3], [1], [.null]]
  | _ => []

private def hop : Pred := .eq (.col 0) (.col 1)

private def walk (all : Bool) : Iteration :=
  { condition := hop, project := [.col 2], all, limit := 2 }

private def twoHop (all : Bool) : MultiRoot :=
  ⟨[.repeatUnion (walk all) 0 1, .scan "seeds", .scan "edges"], [0, 2, 0, 1]⟩

/-- Expected relational lowering: two ordered UNION ALL branches over a one-hop and a
two-hop inner join, with the second join consuming only the one-hop relation. -/
private def lowered (all : Bool) : MultiRoot :=
  ⟨[.union all 5 0, .union all 2 0, .project [.col 2] 0,
     .join .inner hop 0 3, .project [.col 2] 0, .join .inner hop 0 1,
     .scan "seeds", .scan "edges"],
   [0, 2, 0, 1]⟩

private def request (all : Bool) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := twoHop all, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def expectedRows (all : Bool) : List Table :=
  let d := data
  let seeds := d "seeds"
  let edges := d "edges"
    |> List.filter fun r => r.length = 2
  let one := seeds.flatMap fun x =>
    (edges.filter fun e => e[0]? == x[0]?).map fun e => [x[1]?, e[1]?].pop? |>.getD []
  one

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (lowerTwo.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request true strategy true)),
      db.Conforms (request true strategy true).sources →
      r.plan.validate (request true strategy true).sources =
        (request true strategy true).plan.validate (request true strategy true).sources ∧
      r.execute db backend = (request true strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => lowerTwo.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem substitution :
    lowerTwo.run (twoHop true) = lowered true ∧
    lowerTwo.run (twoHop false) = twoHop false := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (all : Bool) : Bool := Id.run do
  let some r := opt.optimize (request all strategy enabled) | return false
  let base := twoHop all
  let plan := if enabled && all then lowered all else base
  let baseline := opt.objective base
  let rowsOK := r.execute data == base.eval data
  let costOK := if enabled && all then r.cost < baseline else r.cost == baseline
  let schemaOK := r.plan.validate sources == base.validate sources
  return r.plan == plan && rowsOK && costOK && schemaOK

#guard check .exact true true
#guard check (.bounded 1) true true
#guard check (.hep 1) true true
#guard check .exact false true
#guard check .exact true false
#guard Id.run do
  let some r := opt.optimize (request true .exact true) | return false
  return r.plan == lowered true &&
    r.plan.validate sources == some [[.number], [.number], [.number], [.number]]

#guard Id.run do
  let some p := CertifiedPlan.check sources (twoHop true) | return false
  let some rule := explorationRules.find? (·.id == ruleId) | return false
  return (rule.offer p.val).any fun a =>
    a.output.dag == lowered true ∧ a.output.dag != twoHop true

#guard lowerTwo.run (⟨[.repeatUnion { walk true with limit := 3 } 0 1, .scan "seeds", .scan "edges"], [0, 1, 0]⟩ : MultiRoot) ==
  ⟨[.repeatUnion { walk true with limit := 3 } 0 1, .scan "seeds", .scan "edges"], [0, 1, 0]⟩

def evidence : Evidence :=
  ⟨"graph.cypher-to-sql", ``Traversal.lowerTwo, ``sound, ``Optimizer.optimize, ``substitution,
   "Zero-or-two hop Cypher pattern lowered to an ordered UNION ALL of a one-hop and a two-hop inner join over mapped scans, with repeated roots, shared scans, NULL, duplicate and self-loop rows, plus disabled and non-premise controls"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphCypherToSql
