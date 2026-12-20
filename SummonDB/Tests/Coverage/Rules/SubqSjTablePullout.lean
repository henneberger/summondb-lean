import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqSjTablePullout
open DAG Verification

private def rules := explorationRules.filter (·.id == "subq.sj-table-pullout")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

private def lhsSchema : Schema := [.number]
private def rhsSchema : Schema := [.number]

private def sources : Schemas := fun name =>
  if name == "t1" then some lhsSchema
  else if name == "t2" then some rhsSchema else none

private def data : DB := fun name =>
  if name == "t1" then [[1], [.null], [4], [4], [7]]
  else if name == "t2" then [[4], [.null], [4]] else []

private def pred : Pred := .eq (.col 0) (.lit 4)

private def input : MultiRoot :=
  ⟨[.join .semi pred 0 1, .scan "t1", .scan "t2"], [0, 1, 0]⟩

private def pulled (c : Cell) : Node :=
  .filter ((Lineage.projection (identityExprs 1 ++ [.lit c])).predicate (.eq (.col 0) (.col 1))) 0

private def expected (c : Cell) : MultiRoot :=
  ⟨[pulled c, .scan "t1"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.sj-table-pullout"] }

private def expectedRows (c : Cell) : List Table :=
  if c = .num 4 then [[[4], [4]], data "t1"] else [data "t1", data "t1"]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "subq.sj-table-pullout" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "subq.sj-table-pullout" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pulloutValues.run m).eval db = m.eval db) ∧
    (∀ (db : DB) (g : Graph) (n : Node), tables db g n =
      (pulloutValues.apply g n).toNode.eval db (tables db g)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas ∧
      (r.execute db backend).length = input.roots.length := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro m db
    exact pulloutValues.sound db (fun _ => DB) m
  · intro db g n
    have h := pulloutValues.sound db (fun _ => DB) g n
    simpa [tables] using h.symm
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_, ?_⟩
    · rw [r.execute_correct db backend, ← r.original]
      exact r.input.eval_sound hd
    · simp

private def check (strategy : Strategy) (enabled : Bool) (c : Cell) : Bool := Id.run do
  let q := request strategy enabled
  let some r := opt.optimize q | return false
  let plan := if enabled then expected c else input
  let baseline := opt.objective input
  let okShape := r.plan == plan
  let okCost := if enabled then r.cost < baseline else r.cost == baseline
  let okRows := r.execute data backend == expectedRows c
  let okTypes := r.plan.validate sources == some [rhsSchema, lhsSchema, rhsSchema]
  return okShape && okCost && okRows && okTypes

#guard check .exact true (.num 4)
#guard check (.bounded 1) true (.num 4)
#guard check (.hep 1) true (.num 4)
#guard check .exact false (.num 4)

#guard check .exact true (.num 9)
#guard check (.bounded 1) true (.num 9)
#guard check (.hep 1) true (.num 9)

#guard check .exact true .null
#guard check .exact false .null

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute (fun _ => []) backend == expectedRows (.num 4) &&
    (r.execute (fun _ => []) backend).length == 3

#guard Id.run do
  let some r := opt.optimize (request (.hep 1) true) | return false
  return r.plan.roots == input.roots &&
    r.plan.validate sources == some [rhsSchema, lhsSchema, rhsSchema]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step pulloutValues input) == expected (.num 4) ∧
    (expected (.num 4)).validate sources = some [rhsSchema, lhsSchema, rhsSchema] ∧
    (expected (.num 4)).eval data = expectedRows (.num 4) ∧
    (input.eval data).length = 3 ∧
    ((MultiRoot.step pulloutValues (⟨[.join .semi (.eq (.col 0) (.const true)) 0 1,
        .scan "t1", .values [.number] [[.num 4]]], [0, 1, 0]⟩ : MultiRoot)) ==
      expected (.num 4)) = false := by decide

def evidence : Evidence :=
  ⟨"subq.sj-table-pullout", ``SummonDB.Rules.Decorrelation.pulloutValues, ``sound,
   ``Optimizer.optimize, ``regression,
   "Singleton semijoin pullout into a filter for exact/bounded/hep with disabled control, NULL/duplicate/empty rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqSjTablePullout
