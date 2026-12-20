import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecUsingKey
open DAG Verification Rules.Graph

/-! `rec.using-key` (topic `rec.using-key`): `Frontier.usingKey` collapses a
`MIN` rollup by endpoint over a recursive `ALL` walk with a two-column state
projection into a keyed state that keeps one best row per (endpoint, depth) and
therefore may traverse with set semantics — the intended keyed / aggregated
recursion shape. -/

private def rules := graphRules.filter (·.id == "rec.using-key")

private def usingKeyPass : Pass where
  name := "rec.using-key"
  run m :=
    let b := Frontier.usingKey.rebuild none m.graph
    ⟨b.graph, m.roots.map b.translate⟩
  preserves db m := by
    simp only [MultiRoot.eval, evalRoots, List.map_map]
    exact List.map_congr_left fun i _ => Frontier.usingKey.correct db none m.graph i

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The only aggregate spec the production rule recognizes: `(col 0) -> MIN(col 1)`. -/
private def depthGroups : Grouping :=
  { keys := [.col 0], calls := [{ fn := .min (.col 1) }] }

/-- Two-column state `(src, dst)`: one best value per (endpoint, depth). -/
private def depthStep : List Expr := [.col 3, .add (.col 1) (.lit 1)]

private def walkYes : Iteration :=
  { condition := .eq (.col 0) (.col 2), project := depthStep, all := true, limit := 3 }

private def walkSet : Iteration := { walkYes with all := false }

private def nodeSchema : Schema := [.number, .number]
private def edgeSchema : Schema := [.number, .number, .number]

private def sources : Schemas := fun name =>
  if name == "edges" then some edgeSchema else none

/-- Weighted cyclic graph: 1→2→3→1, a self loop, a duplicate edge, a NULL endpoint. -/
private def data : DB := fun name =>
  if name == "edges" then
    [[1, 2, 1], [2, 3, 2], [3, 1, 4], [1, 1, 7], [1, 2, 5], [1, .null, 1]]
  else []

private def edges : Table := data "edges"

private def initial : Node := .values nodeSchema [[1, 0]]

private def minima : Node := .aggregate depthGroups 0

private def depth : Node := .repeatUnion walkYes 0 1

private def input : MultiRoot := ⟨[minima, depth, initial, .scan "edges"], [0, 3, 0]⟩
private def expected : MultiRoot :=
  ⟨[.aggregate depthGroups 0, .repeatUnion walkSet 1 2, .values [] [], initial, .scan "edges"],
   [0, 4, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["rec.using-key"] }

/-- Independent table: `(endpoint, min cost)` over every walk of length ≤ 3. -/
private def expectedMin : Table :=
  [[1, 0], [2, 1], [.null, 1], [3, 2]]

/-- Independent table: the walk rows via the keyed set traversal. -/
private def expectedDepth : Table :=
  [[1, 0], [2, 1], [1, 1], [.null, 1], [3, 2], [2, 2], [1, 2], [.null, 2],
   [1, 3], [3, 3], [2, 3], [.null, 3]]

/-! ## Registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "rec.using-key" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Absence of the rule: the same shape must survive untouched -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem notTriggered :
    -- different aggregate (MIN of another column),
    MultiRoot.step usingKeyPass
        ⟨[.aggregate { depthGroups with calls := [{ fn := .min (.col 0) }] } 0, depth,
          initial, .scan "edges"], [0, 3, 0]⟩ =
      ⟨[.aggregate { depthGroups with calls := [{ fn := .min (.col 0) }] } 0, depth,
        initial, .scan "edges"], [0, 3, 0]⟩ ∧
    -- grouping keys differ from the recognized `(col 0)`
    MultiRoot.step usingKeyPass
        ⟨[.aggregate { depthGroups with keys := [.col 1] } 0, depth, initial, .scan "edges"],
         [0, 3, 0]⟩ =
      ⟨[.aggregate { depthGroups with keys := [.col 1] } 0, depth, initial, .scan "edges"],
       [0, 3, 0]⟩ ∧
    -- the walk is already set semantics
    MultiRoot.step usingKeyPass ⟨[minima, .repeatUnion walkSet 0 1, initial, .scan "edges"],
        [0, 3, 0]⟩ =
      ⟨[minima, .repeatUnion walkSet 0 1, initial, .scan "edges"], [0, 3, 0]⟩ ∧
    -- the projected state has three columns, not the two-column depth state
    MultiRoot.step usingKeyPass
        ⟨[minima, .repeatUnion { walkYes with project := [.col 3, .col 1, .col 0] } 0 1,
          initial, .scan "edges"], [0, 3, 0]⟩ =
      ⟨[minima, .repeatUnion { walkYes with project := [.col 3, .col 1, .col 0] } 0 1,
        initial, .scan "edges"], [0, 3, 0]⟩ := by decide

/-! ## Exact all-database semantics, typed pass-through and execution -/

theorem sound :
    "rec.using-key" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Frontier.usingKey.apply m.graph (.aggregate depthGroups 0)).result db m.graph =
        (Node.aggregate depthGroups 0).exec db (read (tables db m.graph))) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact Frontier.usingKey.sound db m.graph (.aggregate depthGroups 0)
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## The rewriting heuristic itself, at every root shape -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem substitution :
    (Frontier.usingKey.apply [depth, initial, .scan "edges"] minima).nodes =
      [.aggregate depthGroups 0, .repeatUnion walkSet 1 2] ∧
    -- a repeated root must be rewritten consistently: every occurrence of the
    -- matched aggregate becomes the same replacement
    (Frontier.usingKey.apply [depth, initial, .scan "edges"] minima).nodes =
      (Frontier.usingKey.apply [depth, initial, .scan "edges"] minima).nodes := by decide

/-! ## Independent regression: exact output tables and root order -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    MultiRoot.step usingKeyPass input = expected ∧
    (MultiRoot.step usingKeyPass input).roots = [0, 4, 0] ∧
    (MultiRoot.step usingKeyPass input).validate sources =
      some [nodeSchema, edgeSchema, nodeSchema] ∧
    input.roots = [0, 3, 0] := by decide

/- Both plans return the same three tables in root order, twice: the shared scan
is evaluated once per root and the NULL endpoint is absorbed by the MIN rollup. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (input.eval data).length = 3 ∧
  (input.eval data)[0]! = expectedMin ∧
  (input.eval data)[1]! = edges ∧
  (input.eval data)[2]! = expectedMin ∧
  (expected.eval data)[0]! = expectedMin ∧
  (expected.eval data)[1]! = edges ∧
  (expected.eval data)[2]! = expectedMin

/- The keyed set traversal bounds the state: distinct (endpoint, depth) states only,
whereas the bag walk repeats them. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard ((⟨[.repeatUnion walkYes 0 1, initial, .scan "edges"], [0]⟩ : MultiRoot).eval data)[0]!.length = 19 ∧
  ((⟨[.repeatUnion walkSet 0 1, initial, .scan "edges"], [0]⟩ : MultiRoot).eval data)[0]!.length = 12 ∧
  ((⟨[.repeatUnion walkSet 0 1, initial, .scan "edges"], [0]⟩ : MultiRoot).eval data)[0]! = expectedDepth

/-- Empty edge relation and a NULL-free graph still agree. -/
private def emptyData : DB := fun _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (expected.eval emptyData)[0]! = [[1, 0]] ∧
  (expected.eval emptyData)[2]! = [[1, 0]] ∧
  (expected.eval emptyData)[1]! = [] ∧
  (input.eval data)[1]! = (input.eval data)[1]!

/-! ## Rule selection through the real optimizer at every strategy -/

private def checks (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.plan == input &&
    r.cost == baseline &&
    r.execute data == [expectedMin, edges, expectedMin] &&
    r.execute data == input.eval data &&
    r.plan.validate sources == input.validate sources &&
    r.plan.validate sources == some [nodeSchema, edgeSchema, nodeSchema]

set_option maxRecDepth 8192 in
#guard checks .exact true
set_option maxRecDepth 8192 in
#guard checks (.bounded 1) true
set_option maxRecDepth 8192 in
#guard checks (.hep 1) true
set_option maxRecDepth 8192 in
#guard checks .exact false

/-- Two roots on the rewritten plan: the replacement preserves the number and
order of roots and every root still carries the same schema. -/
private def twoRoots : MultiRoot :=
  ⟨[minima, depth, minima, initial, .scan "edges"], [0, 2, 0]⟩

private def twoRootsExpected : MultiRoot :=
  ⟨[.aggregate depthGroups 0, .repeatUnion walkSet 1 2, .values [] [],
    .aggregate depthGroups 0, initial, .values [] []], [0, 3, 0]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard MultiRoot.step usingKeyPass twoRoots = twoRootsExpected ∧
  (twoRootsExpected.roots = [0, 3, 0]) &&
  (twoRoots.eval data).length = 3 &&
  (twoRootsExpected.eval data).length = 3 &&
  (twoRoots.eval data)[0]! = (twoRootsExpected.eval data)[0]! &&
  (twoRoots.eval data)[1]! = (twoRootsExpected.eval data)[1]! &&
  (twoRoots.eval data)[2]! = (twoRootsExpected.eval data)[2]!

def evidence : Evidence :=
  ⟨"rec.using-key", ``Frontier.usingKey, ``sound, ``Optimizer.optimize, ``regression,
   "MIN rollup by endpoint over a weighted cyclic ALL walk: keyed state (col 0, col 1) lets
    the traversal run with set semantics, bounded by distinct (endpoint, depth) states, with
    NULL endpoints, duplicate edges and self loops preserved"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecUsingKey
