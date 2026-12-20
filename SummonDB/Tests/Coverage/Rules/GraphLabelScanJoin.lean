import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphLabelScanJoin
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.label-scan-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/--
A seeded graph database.  The `seeds` table drives a semi-correlate onto the
`edge` scan; `edges` maps a node to its outgoing neighbour and `nodeLabel`
has one row per (node, label).  `tabulate rowWidthProperty.derive` gives the
row width of every node in the `edges` scan as the node schema width.
-/
private def nodeSchema : Schema := [.number, .number]
private def edgeSchema : Schema := [.number, .number]
private def seedSchema : Schema := [.number]

private def sources : Schemas := fun name =>
  if name == "nodeLabel" then some [.number, .number]
  else if name == "edges" then some edgeSchema
  else if name == "seeds" then some seedSchema
  else some nodeSchema

private def seedData : Table := [[0], [1], [2], [2]]
private def edgeData : Table :=
  [[0, 1], [1, 2], [2, 0], [2, 1], [1, .null], [.null, 2]]
private def labelData : Table :=
  [[1, 2], [0, 2], [2, 2], [1, .null], [.null, 2], [2, 2]]

private def data : DB := fun name =>
  if name == "seeds" then seedData
  else if name == "edges" then edgeData
  else if name == "nodeLabel" then labelData
  else [seedData]

/--
The correlated shape recognised by `Planning.labelScan`:
`.correlate .semi (.and (.eq (.col c) (.col w)) (.eq (.col k) (.lit v))) (some 1) i j`
with `c < w`, `k = w + 1` and the row width of node `i` reading `w`.
-/
private def input : MultiRoot :=
  ⟨[.correlate .semi (.and (.eq (.col 0) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1,
     .scan "seeds", .scan "edges"], [0, 1, 0]⟩

/-- Expected rewrite: a semi hash join on the node column plus a residual
label predicate pushed into the label scan. -/
private def expected : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 1 0, .filter (.eq (.col 1) (.lit 2)) 2,
     .scan "seeds", .scan "edges"], [0, 1, 2]⟩

private def expectedRows : Table :=
  [[0], [2], [2], [1]]

private def expectedSchema : Schema := [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["graph.label-scan-join"] }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "graph.label-scan-join" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "graph.label-scan-join" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Planning.labelScan.run m).eval db = m.eval db) ∧
    ∀ (db : DB) (backend : Execution) (strategy : Strategy)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Planning.labelScan.sound db () m, ?_⟩
  intro db backend strategy r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem substitution :
    Planning.labelScan.apply (fun i => (rowWidthProperty.derive (fun _ => none)) i) input.nodes[0] =
      .rewrite expected.nodes[0] ∧
    Planning.labelScan.apply (fun _ => 0) input.nodes[0] = .keep input.nodes[0] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem regression :
    MultiRoot.step Planning.labelScan input = expected ∧
    expected.validate sources = some [expectedSchema, expectedSchema, seedSchema, edgeSchema] ∧
    expected.eval data = [expectedRows, expectedRows, seedData, edgeData] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  return r.plan == plan &&
    r.cost == (if enabled then opt.objective expected else baseline) &&
    r.execute data ==
      (if enabled then [expectedRows, expectedRows, seedData, edgeData]
       else [expectedRows, expectedRows, seedData, edgeData]) &&
    r.plan.validate sources ==
      (if enabled then some [expectedSchema, expectedSchema, seedSchema, edgeSchema]
       else some [expectedSchema, expectedSchema, seedSchema, edgeSchema])

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem controls :
    check .exact true = true ∧ check (.bounded 1) true = true ∧
    check (.hep 1) true = true ∧ check .exact false = true := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem nearMiss :
    Planning.labelScan.apply (fun _ => 1)
        (DAG.Node.correlate .semi
          (.and (.eq (.col 0) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1) =
      .keep (DAG.Node.correlate .semi
        (.and (.eq (.col 0) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1) ∧
    Planning.labelScan.apply (fun _ => 1)
        (DAG.Node.correlate .semi
          (.and (.eq (.col 2) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1) =
      .keep (DAG.Node.correlate .semi
        (.and (.eq (.col 2) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1) ∧
    Planning.labelScan.apply (fun _ => 1)
        (DAG.Node.correlate .semi
          (.and (.eq (.col 0) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1) =
      .keep (DAG.Node.correlate .semi
        (.and (.eq (.col 0) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem emptyAndNull :
    MultiRoot.step Planning.labelScan input == expected ∧
    (MultiRoot.step Planning.labelScan input).eval (fun _ => []) =
      [[], [], [], []] ∧
    (MultiRoot.step Planning.labelScan input).eval
        (fun name =>
          if name == "nodeLabel" then [[1, .null], [.null, 2], [2, 2]]
          else if name == "edges" then edgeData
          else seedData) =
      [[0], [2], [2], [1]].map (fun r => r) ++ [] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Planning.labelScan.apply (fun _ => 1)
    (DAG.Node.correlate .semi
      (.and (.eq (.col 0) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1) ==
  .keep (DAG.Node.correlate .semi
    (.and (.eq (.col 0) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1)

#guard Planning.labelScan.apply (fun _ => 1)
    (DAG.Node.correlate .semi
      (.and (.eq (.col 2) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1) ==
  .keep (DAG.Node.correlate .semi
    (.and (.eq (.col 2) (.col 1)) (.eq (.col 2) (.lit 2))) (some 1) 0 1)

def evidence : Evidence :=
  ⟨"graph.label-scan-join", ``Planning.labelScan, ``sound, ``Optimizer.optimize, ``regression,
   "Residual HasLabels semi-correlate over a shared edge and seed scan with a label scan, NULL label rows and duplicate seeds"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphLabelScanJoin
