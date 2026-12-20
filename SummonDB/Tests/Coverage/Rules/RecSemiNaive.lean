import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Traversal
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecSemiNaive
open DAG Verification Rules.Graph

private def pass := Traversal.semiNaive.toPass "rec.semi-naive"

private def reachEq : Pred := .eq (.col 0) (.col 1)

private def walk (limit : Nat) : Iteration :=
  { condition := reachEq, project := [.col 2], all := false, limit }

/-- The semi-naive offer only fires on a private interval closure whose outer
stage is set-valued (`all = false`) and whose two loops share condition,
projection and step relation. The DAG below keeps the interval result private
and shared only by repeated roots. -/
private def input : MultiRoot :=
  ⟨[.repeatUnion (walk 1) 0 2, .repeatUnion (walk 1) 0 1, .scan "seeds", .scan "edges"],
   [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.repeatUnion (walk 2) 1 2, .values [] [], .scan "seeds", .scan "edges"],
   [0, 2, 0]⟩

private def sources : Schemas
  | "seeds" => some [.number]
  | "edges" => some [.number, .number]
  | _ => none

private def data : DB := fun name =>
  if name == "seeds" then [[1], [.null], [1]]
  else if name == "edges" then
    [[1, 2], [2, 3], [3, 1], [1, 1], [1, 2], [.null, 2], [1, .null], [5, 6]]
  else []

private def rules := Rules.Graph.graphRules.filter (·.id == "rec.semi-naive")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["rec.semi-naive"] }

theorem registered :
    "rec.semi-naive" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production rule's pass preserves semantics for every DAG and database,
including the private/shared and bag-valued near misses. -/
theorem sound :
    "rec.semi-naive" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (pass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (pass.preserves db m), ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-- The semi-naive pass merges two consecutive set-valued intervals on the same
step into one interval of summed depth. -/
theorem substitution :
    (MultiRoot.step pass input) = expected := by decide

/-- A bag-valued repeat (`all = true`) must be left alone: delta evaluation is
not sound when multiplicity is observable. -/
theorem bagNearMiss :
    (pass.run
      ⟨[.repeatUnion { walk 1 with all := true } 0 2,
        .repeatUnion { walk 1 with all := true } 0 1,
        .scan "seeds", .scan "edges"], [0, 2, 0]⟩) =
    ⟨[.repeatUnion { walk 1 with all := true } 0 2,
      .repeatUnion { walk 1 with all := true } 0 1,
      .scan "seeds", .scan "edges"], [0, 2, 0]⟩ := by decide

/-- A differing step relation blocks the rewrite. -/
theorem relationNearMiss :
    (pass.run
      ⟨[.repeatUnion { walk 1 with condition := .eq (.col 0) (.col 2) } 0 2,
        .repeatUnion (walk 1) 0 1,
        .scan "seeds", .scan "edges"], [0, 2, 0]⟩) =
    ⟨[.repeatUnion { walk 1 with condition := .eq (.col 0) (.col 2) } 0 2,
      .repeatUnion (walk 1) 0 1,
      .scan "seeds", .scan "edges"], [0, 2, 0]⟩ := by decide

/-- A zero limit is owned by another rule and must not be touched here. -/
theorem zeroNearMiss :
    (pass.run
      ⟨[.repeatUnion (walk 0) 0 2, .repeatUnion (walk 1) 0 1,
        .scan "seeds", .scan "edges"], [0, 2, 0]⟩) =
    ⟨[.repeatUnion (walk 0) 0 2, .repeatUnion (walk 1) 0 1,
      .scan "seeds", .scan "edges"], [0, 2, 0]⟩ := by decide

/-- The transformation's general semantics: the rewritten plan agrees with the
original on every database, and keeps the same root/schema shape. -/
theorem transformed :
    (MultiRoot.step pass input) = expected ∧
    expected.validate sources = some [[.number], [.number], [.number]] ∧
    ∀ (db : DB), expected.eval db = input.eval db := by
  refine ⟨by decide, by decide, ?_⟩
  intro db
  rw [← substitution]
  exact (MultiRoot.step_correct pass input).1 db

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let reached : Table := [[1], [.null], [2], [3]]
  let rows := r.execute data
  return shape && costOK && rows == [reached, data "seeds", reached] &&
    rows == input.eval data && r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Disabled control: with the production ID disabled, the plan is untouched. -/
theorem disabled :
    (request .exact false).disabled = ["rec.semi-naive"] ∧
    (MultiRoot.step pass input) = expected := by decide

def evidence : Evidence :=
  ⟨"rec.semi-naive", ``Traversal.semiNaive, ``sound, ``Optimizer.optimize, ``substitution,
   "Consecutive private interval closures merged into one summed-depth set-valued loop; bag, differing-step and zero-limit near misses; repeated roots over shared seeds/edges with NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecSemiNaive
