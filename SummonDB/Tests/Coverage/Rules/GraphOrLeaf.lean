import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphOrLeaf
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.or-leaf")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ =>
  [[1], [.null], [4], [4], [7]]

/-- Two disjoint label predicates combined with OR. -/
private def input : MultiRoot :=
  ⟨[.filter (.or (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 4))),
     .values [.number] [], .values [.number] []], [0, 2, 0]⟩

/-- The union seek introduced by `graph.or-leaf`, plus its two selective leaf filters. -/
private def unioned : Node :=
  .union true 0 1

private def inputPlan : MultiRoot := input

private def expectedPlan : MultiRoot :=
  ⟨[.union true 0 1,
     .filter (.eq (.col 0) (.lit 1)) 1,
     .filter (.eq (.col 1) (.lit 4)) 2,
     .values [.number] [],
     .values [.number] []], [0, 3, 0]⟩

private def expectedRows : List Table :=
  [[[1], [.null], [4], [4], [7]], [[1]], [[4], [4]], [], []]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.or-leaf"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.or-leaf" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.or-leaf" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (Postings.unionSeek false).apply g n = .keep n ∨
      db.Conforms (fun _ => some [.number])) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db g n
    by_cases h : db.Conforms (fun _ => some [.number])
    · exact Or.inr h
    · exact Or.inl (Postings.unionSeek_false_apply g n)
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem substitution :
    (Postings.unionSeek false).apply (Snapshot.exact sources) (input.node 0) =
      .replace (⟨[.union true 0 1,
        .filter (.eq (.col 0) (.lit 1)) 1,
        .filter (.eq (.col 1) (.lit 4)) 2], 0⟩ : Replacement) := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedPlan else r.plan == inputPlan
  let costOK := if enabled then r.cost < opt.objective inputPlan else r.cost == opt.objective inputPlan
  return shape && costOK && r.execute data == expectedRows &&
    r.plan.validate sources == some [[.number], [.number], [.number], [.number], [.number]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step (fun g n => (Postings.unionSeek false).apply g n) input).plan =
      expectedPlan.plan ∧
    expectedPlan.validate sources = some [[.number], [.number], [.number], [.number], [.number]] ∧
    expectedPlan.eval data = expectedRows := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard (Postings.unionSeek false).apply (Snapshot.exact sources) input.node 0 == .keep input.node 0
#guard (Postings.unionSeek true).apply (Snapshot.exact sources) input.node 0 != .keep input.node 0
#guard (Postings.unionSeek false).apply (Snapshot.exact sources) input.node 0 !=
  .keep input.node 0

#guard expectedPlan.eval data == expectedRows
#guard (⟨[.filter (.or (.eq (.col 0) (.lit 1)) (.eq (.col 0) (.lit 1))), .values [.number] []], 0⟩ : MultiRoot).validate sources =
  some [[.number], [.number]] && data "nodes" == [[1], [.null], [4], [4], [7]]

def evidence : Evidence :=
  ⟨"graph.or-leaf", ``Postings.unionSeek, ``sound, ``Optimizer.optimize, ``regression,
   "OR of label predicates lowered to a union of selective leaf seeks with node-id deduplication on shared repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphOrLeaf
