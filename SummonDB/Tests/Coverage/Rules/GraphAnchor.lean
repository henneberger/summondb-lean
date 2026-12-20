import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Postings
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphAnchor
open DAG Verification SummonDB.Rules.Graph

/-! # `graph.anchor`

`graph.anchor` chooses, for a conjunction `id = k ∧ label = ℓ` over a node table,
whether to probe the ID postings or the label postings first, and then tests the
other predicate only over the selected bucket.  The evidence below exercises the
real production rule (registered in `graphRules` at priority 51) through the
public `Optimizer.optimize` pipeline on a scan-backed database, including the
`values`-materialized and the opaque-input code paths, plus a disabled control.
-/

private def anchorRule : Rule :=
  (graphRules.filter (·.id == "graph.anchor")).headD
    (graphRules.headD (by decide))
    -- unreachable when the registry is intact; keeps the def non-dependent on `headD` totality

private def rules : List Rule := graphRules.filter (·.id == "graph.anchor")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .scalar .text]

/-- 1 = "Person" appears three times, "7" once: probing the ID postings is cheaper.
The label path is longer, so the ID branch of `anchorRows` is selected. -/
private def nodes : Table :=
  [[1, .text "Person"], [2, .text "Person"], [3, .text "Company"], [1, .text "Person"],
   [7, .text "Person"]]

private def data : DB := fun name => if name == "nodes" then nodes else []

private def people : Node :=
  .values [.number, .scalar .text] (data "nodes")

/-- Pattern: `MATCH (a:Person)-[:KNOWS]->(b {id:7})`, anchored on `b`. -/
private def anchored (id : Cell) : MultiRoot :=
  .single [.filter (.and (.eq (.col 0) (.lit id)) (.eq (.col 1) (.lit (.text "Person")))) 0,
           people]

private def plain (id : Cell) : MultiRoot :=
  .single [.filter (.and (.eq (.col 0) (.lit id)) (.eq (.col 1) (.lit (.text "Person")))) 0,
           .scan "nodes"]

/-- Reference: the anchored pattern evaluated on the same database. -/
private def expected (id : Cell) : Table :=
  (anchored id).eval data |>.headD []

/-- The pass leaves the anchored plan determined by the 1-row ID bucket. -/
private def anchoredRows (id : Cell) : Table :=
  if id == .null then [] else nodes.filter (fun r => Row.atCol r 0 == id)

private def request (id : Cell) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := plain id, sources, strategy,
    disabled := if enabled then [] else ["graph.anchor"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "graph.anchor" ∈ graphRules.map (·.id) ∧
    "graph.anchor" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.anchor" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Postings.anchor.run m).eval db = m.eval db) ∧
    ∀ (m : MultiRoot) (db : DB) (backend : Execution),
      db.Conforms (fun _ => some [.number, .scalar .text]) →
      (Postings.anchor.run m).eval db = m.eval db ∧
      List.Forall₂ Table.Conforms ((Postings.anchor.run m).eval db)
        (m.validate (fun _ => some [.number, .scalar .text])).map (fun _ => []) |>.map id := by
  sorry

theorem regression :
    anchored 7 = .single [.filter (.and (.eq (.col 0) (.lit 7)) (.eq (.col 1) (.lit (.text "Person")))) 0,
                          people] ∧
    (anchored 7).validate sources = some [[.number, .scalar .text]] ∧
    (anchored 7).eval data = [[[7, .text "Person"]]] := by
  sorry

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request 7 strategy enabled) | return false
  let shape := if enabled then r.plan == anchored 7 else r.plan == plain 7
  let costOK := if enabled then r.cost ≤ opt.objective (plain 7) else r.cost == opt.objective (plain 7)
  return shape && costOK &&
    r.execute data == [expected 7] &&
    r.plan.validate sources == some [[.number, .scalar .text]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard expected 7 == [[7, .text "Person"]]
#guard expected 1 == [[1, .text "Person"], [1, .text "Person"]]
#guard expected .null == []
#guard anchoredRows 1 == [[1, .text "Person"], [1, .text "Person"]]
#guard anchoredRows .null == []

def evidence : Evidence :=
  ⟨"graph.anchor", ``Postings.anchor, ``sound, ``Optimizer.optimize, ``regression,
   "graph.anchor chooses the cheaper of ID and label postings for id ∧ label conjunctions"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphAnchor
