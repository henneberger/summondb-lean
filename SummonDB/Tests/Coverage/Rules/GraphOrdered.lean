import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `graph.ordered` — order-preserving planning against a BFS depth sort

Production rule: `SummonDB.Rules.Graph.Sparse.ordered`, registered in
`SummonDB.Rules.Graph.graphRules` (hence in `standardRegistry`) under the id
`"graph.ordered"`, family `"graph"`, phase `.explore`, priority 77; the descriptor accepts any
`.sort` node.

`Sparse.ordered` rewrites `.sort [{col := 1}] off fetch k` into `.sort [] off fetch k` when the
node directly below it is a `.repeatUnion` whose iteration projects with `Frontier.depthStep`
and whose seed provably carries breadth-first depth 0 (`Frontier.zeroDepth`: every row has
column 1 = 0). `Frontier.layers` proves such a frontier emits rows in nondecreasing depth, so
the depth sort is redundant; the replacement keeps `LIMIT`, `OFFSET` and the within-layer
emission order.

This module checks against the real production code:
* the id is registered in the shipped graph fragment;
* exact multi-root evaluation equality (`pass.preserves`) plus schema preservation
  through `Optimizer.optimize` and first-class `execute_typed`;
* that the pass installed by the optimizer's *schedule* fires on the fixture and produces
  exactly the expected pruned plan, at strictly lower objective cost and at lower plan cost;
* negative boundary inputs (near misses) that must NOT be rewritten.
-/

namespace SummonDB.Tests.Coverage.GraphOrdered
open DAG Verification Rules.Graph

/-! ## Fixture: shared seeds/edges, repeated roots, duplicate and NULL rows -/

private def rules : List Rule := graphRules.filter (·.id == "graph.ordered")

private def pass : Pass := Sparse.ordered.toPass "graph.ordered"

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas
  | "seeds" => some [.number]
  | "edges" => some [.number, .number]
  | _ => none

/-- Breadth-first walk: keep the edge endpoint and increment the depth column. -/
private def walk : Iteration :=
  { condition := .eq (.col 0) (.col 2), project := Frontier.depthStep,
    all := false, limit := 3 }

/-- Seed relation carrying depth 0 in column 1 (satisfies `Frontier.zeroDepth`).
Repeated rows, so deduplication is exercised as well. -/
private def batch : Table :=
  [[1, 0], [2, 0], [1, 0], [.null, 0], [2, 0], [3, 0]]

private def input : MultiRoot :=
  ⟨[.sort [{col := 1}] 0 none 0,
    .repeatUnion walk 0 1,
    .values [.number, .number] batch,
    .scan "edges"],
   [0, 3, 0]⟩

private def pruned : MultiRoot :=
  ⟨[.sort [] 0 none 0,
    .repeatUnion walk 0 1,
    .values [.number, .number] batch,
    .scan "edges"],
   [0, 3, 0]⟩

/-- NULL seeds and edges, duplicate edges and a 2-cycle, so every BFS layer is non-empty. -/
private def data : DB
  | "seeds" => [[1], [2], [.null]]
  | "edges" => [[1, 2], [2, 3], [1, 2], [.null, 3], [3, 1]]
  | _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.ordered"] }

/-- Hand-derived expected output: the two roots are the depth-ordered BFS table repeated around
the shared `edges` scan root. Deduplicated depth-0 seeds are `[1, 0]`, `[2, 0]`, `[.null, 0]`,
`[3, 0]`; `1 -> 2 -> 3 -> 1` advances by one depth per iteration up to `limit := 3` while
NULL does not join on equality. -/
private def front : Table :=
  [[1, 0], [2, 0], [.null, 0], [3, 0],
   [2, 1], [3, 1], [1, 1],
   [3, 2], [1, 2], [2, 2],
   [1, 3], [2, 3], [3, 3]]

private def expected : List Table := [front, data "edges", front]

/-- The validated output schema of every root of this fixture. -/
private def outSchema : List Schema :=
  [[.number, .number], [.number, .number], [.number, .number]]

/-! ## Registration and semantic soundness on every database -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.ordered" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The id is carried by exactly one rule of the shipped graph fragment, and that rule is the
`.explore`-phase, priority-77 `graph` expansion. -/
theorem registered_unique :
    (graphRules.filter (·.id == "graph.ordered")).map (·.id) = ["graph.ordered"] ∧
    (graphRules.filter (·.id == "graph.ordered")).all
      (fun r => r.family == "graph" && r.phases == [.explore] && r.priority == 77) = true := by
  decide

theorem sound :
    "graph.ordered" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pass.preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-! ## Independent regression: the rewrite, its schemas and its exact rows -/

private theorem step_proj_0 (x s t : Cell) :
    SummonDB.project Frontier.depthStep [x, 0, s, t] = [t, 1] := by
  change [t, Cell.scalar (Atom.num ((0 : Rat) + 1))] = [t, 1]
  rw [show (0 : Rat) + 1 = 1 from (Rat.intCast_add 0 1).symm]; rfl

private theorem step_proj_1 (x s t : Cell) :
    SummonDB.project Frontier.depthStep [x, 1, s, t] = [t, 2] := by
  change [t, Cell.scalar (Atom.num ((1 : Rat) + 1))] = [t, 2]
  rw [show (1 : Rat) + 1 = 2 from (Rat.intCast_add 1 1).symm]; rfl

private theorem step_proj_2 (x s t : Cell) :
    SummonDB.project Frontier.depthStep [x, 2, s, t] = [t, 3] := by
  change [t, Cell.scalar (Atom.num ((2 : Rat) + 1))] = [t, 3]
  rw [show (2 : Rat) + 1 = 3 from (Rat.intCast_add 2 1).symm]; rfl

private theorem walk_eval : walk.run batch (data "edges") = front := by
  unfold Iteration.run iterateRows walk
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h0 : batch.eraseDups = [[1, 0], [2, 0], [.null, 0], [3, 0]] := by decide
  rw [h0]
  unfold iterateRows.go
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  have hj1 : joinRows .inner (.eq (.col 0) (.col 2))
      [[1, 0], [2, 0], [.null, 0], [3, 0]] (data "edges") =
      [[1, 0, 1, 2], [1, 0, 1, 2], [2, 0, 2, 3], [3, 0, 3, 1]] := by decide
  rw [hj1]
  simp only [List.map_cons, List.map_nil, step_proj_0]
  have hf1 : ([[2, 1], [2, 1], [3, 1], [1, 1]] : Table).eraseDups.filter
      (!([[1, 0], [2, 0], [.null, 0], [3, 0]] : Table).contains ·) =
      [[2, 1], [3, 1], [1, 1]] := by decide
  rw [hf1]
  unfold iterateRows.go
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  have hj2 : joinRows .inner (.eq (.col 0) (.col 2)) [[2, 1], [3, 1], [1, 1]] (data "edges") =
      [[2, 1, 2, 3], [3, 1, 3, 1], [1, 1, 1, 2], [1, 1, 1, 2]] := by decide
  rw [hj2]
  simp only [List.map_cons, List.map_nil, step_proj_1]
  have hf2 : ([[3, 2], [1, 2], [2, 2], [2, 2]] : Table).eraseDups.filter
      (!(([[1, 0], [2, 0], [.null, 0], [3, 0]] : Table) ++ [[2, 1], [3, 1], [1, 1]]).contains ·) =
      [[3, 2], [1, 2], [2, 2]] := by decide
  rw [hf2]
  unfold iterateRows.go
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  have hj3 : joinRows .inner (.eq (.col 0) (.col 2)) [[3, 2], [1, 2], [2, 2]] (data "edges") =
      [[3, 2, 3, 1], [1, 2, 1, 2], [1, 2, 1, 2], [2, 2, 2, 3]] := by decide
  rw [hj3]
  simp only [List.map_cons, List.map_nil, step_proj_2]
  have hf3 : ([[1, 3], [2, 3], [2, 3], [3, 3]] : Table).eraseDups.filter
      (!(([[1, 0], [2, 0], [.null, 0], [3, 0]] : Table) ++ [[2, 1], [3, 1], [1, 1]] ++
        [[3, 2], [1, 2], [2, 2]]).contains ·) = [[1, 3], [2, 3], [3, 3]] := by decide
  rw [hf3]
  unfold iterateRows.go
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    pass.run input = pruned ∧
    (input.validate sources).isSome = true ∧
    pruned.validate sources = some outSchema ∧
    input.eval data = expected ∧
    pruned.eval data = expected := by
  have hrun : pass.run input = pruned := by decide
  have hv1 : (input.validate sources).isSome = true := by decide
  have hv2 : pruned.validate sources = some outSchema := by decide
  have hp : pruned.eval data = expected := by
    simp only [MultiRoot.eval, evalRoots, pruned, expected, List.map_cons, List.map_nil,
      tables_cons, DAG.read, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Node.exec, orderRows, List.isEmpty_nil, ↓reduceIte, List.drop_zero, limitRows, walk_eval]
  have hi : input.eval data = expected := by
    rw [← pass.preserves data input, hrun, hp]
  exact ⟨hrun, hv1, hv2, hi, hp⟩

/-! ## The pass the optimizer schedules fires, and the selected plan is cheaper -/

/-- The optimizer's schedule for this fixture is exactly the `graph.ordered` rule, and applying
that rule's pass to the plan yields the pruned plan. -/
private theorem scheduled_fires :
    (opt.registry.schedule []).map (·.id) = ["graph.ordered"] ∧
    pass.run input = pruned := by
  refine ⟨?_, by decide⟩
  have hrules : opt.registry.rules = rules := by
    have h : ∃ reg, Registry.create rules = some reg ∧ reg.rules = rules := by
      unfold Registry.create
      split
      · split
        · exact ⟨_, rfl, rfl⟩
        · rename_i h1 h2; exfalso; exact h2 (by decide)
      · rename_i h1; exfalso; exact h1 (by decide)
    obtain ⟨reg, hreg, hr⟩ := h
    simp only [opt, hreg, Option.get_some, hr]
  have hshape : (rules.map (·.id)) = ["graph.ordered"] ∧
      rules.all (fun r => r.phases == [.explore]) = true := by decide
  rw [Registry.schedule, hrules]
  rcases h : rules with _ | ⟨r, _ | ⟨r2, rs⟩⟩
  · simp [h] at hshape
  · simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.all_cons,
      List.all_nil, Bool.and_true, beq_iff_eq] at hshape
    obtain ⟨hid, hph⟩ := hshape
    simp [List.mergeSort_singleton, hph, hid]
  · simp [h] at hshape

/-- Production behavior: at every search regime the real `Optimizer.optimize` selects the
pruned plan when the rule is enabled and the input plan when it is disabled, evaluates to the
independent expected rows, validates to the expected schemas, and the enabled plan is strictly
cheaper (both by the optimizer objective and by the result's own reported cost). -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then pruned else input
  let shape := r.plan == plan
  let costOK := if enabled then
      opt.objective pruned < opt.objective input && r.cost < opt.objective input
    else
      r.cost == opt.objective input
  return shape && costOK && r.execute data == expected &&
    r.plan.validate sources == some outSchema

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Near misses: plans the rule must leave alone -/

/-- Seed column 1 is the literal 1, so the frontier does not start at depth 0. -/
private def negNonZeroDepth : MultiRoot :=
  ⟨[.sort [{col := 1}] 0 none 0,
    .repeatUnion walk 0 1,
    .values [.number, .number] [[1, 1], [2, 1]],
    .scan "edges"],
   [0, 3, 0]⟩

/-- Descending direction is not the order a BFS frontier guarantees. -/
private def negDescending : MultiRoot :=
  ⟨[.sort [{col := 1, descending := true}] 0 none 0,
    .repeatUnion walk 0 1,
    .values [.number, .number] batch,
    .scan "edges"],
   [0, 3, 0]⟩

/-- A sort on a column other than the BFS depth column. -/
private def negOtherColumn : MultiRoot :=
  ⟨[.sort [{col := 0}] 0 none 0,
    .repeatUnion walk 0 1,
    .values [.number, .number] batch,
    .scan "edges"],
   [0, 3, 0]⟩

/-- Two sort keys: the frontier only orders the depth column. -/
private def negTwoKeys : MultiRoot :=
  ⟨[.sort [{col := 1}, {col := 0}] 0 none 0,
    .repeatUnion walk 0 1,
    .values [.number, .number] batch,
    .scan "edges"],
   [0, 3, 0]⟩

/-- The iteration does not increment the depth, so it is not `Frontier.depthStep`. -/
private def negNotDepthStep : MultiRoot :=
  ⟨[.sort [{col := 1}] 0 none 0,
    .repeatUnion { walk with project := [.col 3, .lit 1] } 0 1,
    .values [.number, .number] batch,
    .scan "edges"],
   [0, 3, 0]⟩

/-- The sort hangs off a plain values scan, not a breadth-first frontier. -/
private def negNoFrontier : MultiRoot :=
  ⟨[.sort [{col := 1}] 0 none 0,
    .values [.number, .number] batch,
    .scan "edges"],
   [0, 2, 0]⟩

private def nearMisses : List MultiRoot :=
  [negNonZeroDepth, negDescending, negOtherColumn, negTwoKeys, negNotDepthStep, negNoFrontier]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem nearMiss_regression :
    nearMisses.all (fun m => pass.run m == m) = true ∧
    pass.run negNonZeroDepth = negNonZeroDepth ∧
    pass.run negDescending = negDescending ∧
    pass.run negOtherColumn = negOtherColumn ∧
    pass.run negTwoKeys = negTwoKeys ∧
    pass.run negNotDepthStep = negNotDepthStep ∧
    pass.run negNoFrontier = negNoFrontier := by
  decide

#guard nearMisses.all (fun m => pass.run m == m)

/- A near miss is still a well-formed plan: the optimizer keeps it unchanged (its depth sort
is not redundant with the literal depth-1 seed) and evaluates it exactly. -/
#guard Id.run do
  let some r := opt.optimize { plan := negNonZeroDepth, sources, strategy := .exact }
    | return false
  return r.plan == negNonZeroDepth && r.execute data == negNonZeroDepth.eval data

/-! ## Audited evidence -/

def evidence : Evidence :=
  ⟨"graph.ordered", ``Sparse.ordered, ``sound, ``Optimizer.optimize, ``regression,
   "order-preserving planning: the breadth-first depth sort over a depthStep/zeroDepth frontier
    is dropped (keeping LIMIT/OFFSET and within-layer order); the real optimizer schedules and
    selects the pruned plan at strictly lower cost, and non-zero-depth seeds, descending,
    other-column, multi-key sorts, non-depthStep projections and non-frontier producers are
    left untouched"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphOrdered
