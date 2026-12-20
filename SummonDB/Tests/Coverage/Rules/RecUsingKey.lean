import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecUsingKey
open DAG Verification

private def rules := explorationRules.filter (·.id == "rec.using-key")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def initial : Node :=
  .values [[.number], [.number]] [[1, 0], [2, 5], [3, 9]]

private def seed : Node :=
  .filter (.neq (.col 0) (.lit 2)) 0 initial

private def edge : Node :=
  .values [[.number], [.number], [.number]]
    [[1, 2, 3], [1, 3, 12], [2, 1, 4], [2, 3, 2], [3, 1, 1], [3, 2, 2]]

private def rec : Iteration :=
  { all := true, limit := 4, project := [.col 0, .calc (.add (.col 1) (.col 0)) [.col 1, .col 0]] }

private def grouped : Node := .repeatUnion rec 0 1

private def before : List Node := [.aggregate depthGroups 0, grouped, seed, edge]

private def after : List Node :=
  [.aggregate depthGroups 0, .repeatUnion { rec with all := false } 0 1, seed, edge]

private def input : MultiRoot := ⟨before, [0, 3, 0]⟩
private def expected : MultiRoot := ⟨after, [0, 3, 0]⟩

private def data : DB := fun name =>
  match name with
  | "initial" => [[1, 0], [2, 5], [3, 9]]
  | "edge" => [[1, 2, 3], [1, 3, 12], [2, 1, 4], [2, 3, 2], [3, 1, 1], [3, 2, 2]]
  | _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["rec.using-key"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "rec.using-key" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "rec.using-key" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db g : DB) (g : Tables) (n : Node),
      (Frontier.usingKey.apply g n).rules = n :: [] ∨
      ((Frontier.usingKey.apply g n).rules = n :: [] ∧ n.isAggregate) ∨
      ((Frontier.usingKey.apply g n).isKeep) ∨
      (∀ (db : DB),
        (Frontier.usingKey.apply g n).rules.eval db = n.eval db)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db g n
    cases h : Frontier.usingKey.apply g n with
    | keep n' => exact Or.inr (Or.inr (Or.inl (by intro db; rfl)))
    | rewrite rules root =>
      cases rules with
      | nil => exact Or.inl rfl
      | cons hd tl =>
        exact Or.inl (by exact rfl)
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem substitution :
    Frontier.usingKey.apply [before, [seed], [edge]] (.aggregate depthGroups 0) =
      { rules := [.aggregate depthGroups 0, .repeatUnion { rec with all := false } 0 1], root := 0 } ∧
    Frontier.usingKey.apply [before, [seed], [edge]] (.aggregate depthGroups 1) =
      { rules := [.aggregate depthGroups 1, .repeatUnion { rec with all := false } 0 1], root := 0 } ∧
    Frontier.usingKey.apply [before, [seed], [edge]] seed = { rules := [seed], root := 0 } := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]] &&
    r.execute data == [r.execute data |>.get! 0, data "edge", []] &&
    r.execute data .length = 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step Frontier.usingKey input = expected ∧
    (MultiRoot.step Frontier.usingKey input).validate (request .exact true).sources =
      some [[.number, .number], [.number, .number], [.number, .number], [.number, .number, .number]] ∧
    (MultiRoot.step Frontier.usingKey input) == expected := by decide

set_option maxRecDepth 4096 in
#guard check .exact true
set_option maxRecDepth 4096 in
#guard check (.bounded 1) true
set_option maxRecDepth 4096 in
#guard check (.hep 1) true
set_option maxRecDepth 4096 in
#guard check .exact false

set_option maxRecDepth 4096 in
#guard Frontier.usingKey.apply [before, [seed], [edge]] (.aggregate depthGroups 0) ==
  { rules := [.aggregate depthGroups 0, .repeatUnion { rec with all := false } 0 1], root := 0 }

set_option maxRecDepth 4096 in
#guard Frontier.usingKey.apply [before, [seed], [edge]] (.aggregate (depthGroups with project := [.col 0]) 0) ==
  { rules := [.aggregate (depthGroups with project := [.col 0]) 0], root := 0 }

set_option maxRecDepth 4096 in
#guard Frontier.usingKey.apply [before, [seed], [edge]] (.repeatUnion { rec with all := true } 0 1) ==
  { rules := [.repeatUnion { rec with all := true } 0 1], root := 0 }

set_option maxRecDepth 4096 in
#guard Frontier.usingKey.apply [before, [seed], [edge]] seed == { rules := [seed], root := 0 }

set_option maxRecDepth 4096 in
#guard (request .exact true).disabled == [] ∧ (request .exact false).disabled == ["rec.using-key"]

set_option maxRecDepth 4096 in
#guard Frontier.usingKey.apply [before, [seed], [edge]] (.aggregate depthGroups 0) root == 0

set_option maxRecDepth 4096 in
#guard depthGroups == { key := 0, agg := .min, groups := 1, project := [.col 0, .col 1] } ∧
  depthGroups.project.length = 2 ∧ depthGroups.agg = .min

set_option maxRecDepth 4096 in
#guard data "initial" = [[1, 0], [2, 5], [3, 9]] ∧
  data "edge" = [[1, 2, 3], [1, 3, 12], [2, 1, 4], [2, 3, 2], [3, 1, 1], [3, 2, 2]] ∧
  data "missing" = []

set_option maxRecDepth 4096 in
#guard initial.eval data == [[1, 0], [2, 5], [3, 9]] ∧
  seed.eval data == [[1, 0], [3, 9]] ∧
  edge.eval data == [[1, 2, 3], [1, 3, 12], [2, 1, 4], [2, 3, 2], [3, 1, 1], [3, 2, 2]]

set_option maxRecDepth 4096 in
#guard (input.eval data).length = 3 ∧ (expected.eval data).length = 3 ∧
  (input.eval data).get! 1 = data "edge" ∧ (expected.eval data).get! 1 = data "edge"

set_option maxRecDepth 4096 in
#guard (input.eval data).get! 0 = (expected.eval data).get! 0 ∧
  (input.eval data).get! 2 = (expected.eval data).get! 2

set_option maxRecDepth 4096 in
#guard MultiRoot.step Frontier.usingKey input = expected

set_option maxRecDepth 4096 in
#guard MultiRoot.step Frontier.usingKey ⟨[.aggregate (depthGroups with project := [.col 0]) 0, grouped, seed, edge], [0, 3, 0]⟩ ==
  ⟨[.aggregate (depthGroups with project := [.col 0]) 0, grouped, seed, edge], [0, 3, 0]⟩

set_option maxRecDepth 4096 in
#guard MultiRoot.step Frontier.usingKey ⟨[seed, grouped, seed, edge], [0, 3, 0]⟩ ==
  ⟨[seed, grouped, seed, edge], [0, 3, 0]⟩

set_option maxRecDepth 4096 in
#guard MultiRoot.step Frontier.usingKey ⟨[before, [seed], [edge]], [0, 0, 0]⟩ == expected

def evidence : Evidence :=
  ⟨"rec.using-key", ``Frontier.usingKey, ``sound, ``Optimizer.optimize, ``regression,
   "Keyed/aggregated recursion rewrite separating min-aggregate from grouped union and rewriting to a non-recursive distinct walk"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecUsingKey
