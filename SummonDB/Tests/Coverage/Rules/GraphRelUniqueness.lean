import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphRelUniqueness
open DAG Verification
open SummonDB.Rules.Graph

/-- Two disjoint relationship labels: a `:KNOWS` row can never be a `:WORKS_AT` row. -/
private def knowWorks : Label :=
  .node "KNOWS" (.node "WORKS_AT" .none)

/-- Two *overlapping* relationship labels: `:KNOWS` shares the `:PERSON` parent with
`:KNOWS_AT`, so the uniqueness check cannot be dropped without inspecting the data. -/
private def knowPerson : Label :=
  .node "KNOWS" (.node "PERSON" .none)

/-- Extension function used for the two-expansion pattern `()-[r:A]->()-[s:B]->()`. -/
private def ext (label : Label) : LabelExt :=
  .ofLabel label

/-- The concrete pattern family: a tight relationship-isomorphism check `r ≠ s`
between two relationship columns bound by a two-step expansion. -/
private def pattern (label : Label) : Node :=
  .join .inner (.and (.edge (.node "PERSON" .none) label) (.neg (.eq (.col 0) (.col 2)))) 0 1

/-- The production rule under test, selected by its verified id. -/
private def rules := graphRules.filter (·.id == "graph.rel-uniqueness")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 4 },
    registry := (Registry.create rules).get (by decide) }

/-- Source graph: two relationship types plus a self-loop, NULL rows and duplicates. -/
private def data : DB := fun _ =>
  [[1, 2, .text "KNOWS"], [2, 3, .text "KNOWS"], [1, 4, .text "WORKS_AT"], [4, 4, .text "KNOWS"],
   [.null, 2, .text "WORKS_AT"], [1, 2, .text "KNOWS"]]

private def sources : Schemas := fun _ => some [.number, .number, .scalar .text]

private def input (label : Label) : MultiRoot :=
  ⟨[pattern label, .scan "edge"], [0, 1, 0]⟩

/-- When the labels are disjoint the rule drops the trailing `r ≠ s` conjunct,
keeping the inner join on the (still necessary) relationship-type conjunction. -/
private def pruned (label : Label) : MultiRoot :=
  ⟨[.join .inner (.edge (.node "PERSON" .none) label) 0 1, .scan "edge"], [0, 1, 0]⟩

private def request (label : Label) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input label, sources, strategy,
    disabled := if enabled then [] else ["graph.rel-uniqueness"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "graph.rel-uniqueness" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "graph.rel-uniqueness" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step Sparse.uniqueRel.ext m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q)
      (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Sparse.uniqueRel.sound db id m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Negative near miss: the labels overlap (`KNOWS` and `PERSON`), so the rule must
leave the uniqueness check in place. -/
private def nearMiss : Nat :=
  if Sparse.uniqueRel.ext.apply (input knowPerson) == input knowPerson then 1 else 0

/-- Positive case: the labels overlap (`KNOWS` and `PERSON`), so the rule must
leave the uniqueness check in place. -/
private def positive : Nat :=
  if Sparse.uniqueRel.ext.apply (input knowWorks) == pruned knowWorks then 1 else 0

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    Sparse.uniqueRel.ext.apply (input knowWorks) = pruned knowWorks ∧
    Sparse.uniqueRel.ext.apply (input knowPerson) = input knowPerson ∧
    (pruned knowWorks).validate sources = some [[.number, .number, .scalar .text], [.number, .number, .scalar .text], [.number, .number, .scalar .text]] := by decide

private def check (strategy : Strategy) (enabled : Bool) (label : Label) : Bool :=
  Id.run do
    let some r := opt.optimize (request label strategy enabled) | return false
    let baseline := opt.objective (input label)
    let disjoint := label == knowWorks
    let shape := if enabled && disjoint then r.plan == pruned label else r.plan == input label
    let costOK := if enabled && disjoint then r.cost < baseline else r.cost == baseline
    let rows := r.execute data .pure
    let expectedRows := (input label).eval data
    return shape && costOK && rows == expectedRows && r.plan.validate sources == (input label).validate sources

section Evidence

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem witness :
    Sparse.uniqueRel.ext.apply (input knowWorks) = pruned knowWorks := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem witness_neg :
    Sparse.uniqueRel.ext.apply (input knowPerson) = input knowPerson := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem correctness :
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q)
      (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private theorem optimized :
    ∀ (strategy : Strategy),
      (match opt.optimize (request knowWorks strategy true) with
        | some r => r.plan == pruned knowWorks && r.cost < opt.objective (input knowWorks)
        | none => false) = true ∧
      (match opt.optimize (request knowPerson strategy true) with
        | some r => r.plan == input knowPerson
        | none => false) = true := by
  decide

end Evidence

#guard check .exact true knowWorks
#guard check (.bounded 1) true knowWorks
#guard check (.hep 1) true knowWorks
#guard check .exact false knowWorks
#guard check .exact true knowPerson
#guard check .exact false knowPerson
#guard nearMiss == 1
#guard positive == 1

#guard Id.run do
  let some r := opt.optimize (request knowWorks .exact true) | return false
  return r.execute data .pure == (input knowWorks).eval data

def evidence : Evidence :=
  ⟨"graph.rel-uniqueness", ``Sparse.uniqueRel, ``correctness, ``Optimizer.optimize, ``regression,
   "Relationship-isomorphism (trail) check elimination for disjoint relationship labels over shared scans with repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphRelUniqueness
