import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecDistinct
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "rec.distinct")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def reachEq : Pred := .eq (.col 0) (.col 1)

private def walk (all : Bool) (limit : Nat) : Iteration :=
  { condition := reachEq, project := [.col 2], all, limit }

/-- A DISTINCT closure whose seed is an ALL closure: the seed is first made
set-semantic, so the outer dedup consumes only one copy of each seed row. -/
private def nested (innerAll outerAll : Bool) : MultiRoot :=
  ⟨[.repeatUnion (walk outerAll 2) 0 2,
    .repeatUnion (walk innerAll 2) 0 1,
    .scan "seeds", .scan "edges"], [0, 3, 0]⟩

/-- Rewrite shape pinned by the rule: the outer DISTINCT recursion now reads the
seed at index 0, and the inner recursion becomes a set closure. -/
private def rewritten : MultiRoot :=
  ⟨[.repeatUnion (walk false 2) 0 3,
    .repeatUnion (walk false 2) 0 1,
    .scan "seeds", .scan "edges"], [0, 3, 0]⟩

private def sources : Schemas := fun
  | "seeds" => some [.number]
  | "edges" => some [.number, .number]
  | _ => none

private def data : DB := fun
  | "seeds" => [[1], [1], [.null], [2], [2]]
  | "edges" => [[1, 2], [1, 2], [1, 3], [3, 1], [3, 4], [4, 4], [2, 5], [.null, 2]]
  | _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := nested true false, sources, strategy,
    disabled := if enabled then [] else ["rec.distinct"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    ["rec.distinct"].all (standardRegistry.rules.map (·.id)).contains = true := by decide

theorem sound :
    "rec.distinct" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Traversal.distinctSeed.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact Traversal.distinctSeed.preserves db m
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- The exact production rule fires on the nested DISTINCT/ALL closure, and the
transformation is a no-op on an ALL-only closure (near miss). -/
theorem regression :
    MultiRoot.step Traversal.distinctSeed (nested true false) = rewritten ∧
    rewritten.validate sources = some [[.number], [.number], [.number]] ∧
    MultiRoot.step Traversal.distinctSeed (nested true true) = nested true true := by
  decide

#guard (nested true false).validate sources == some [[.number], [.number], [.number]]
#guard (nested true true).validate sources != some [[.number], [.number], [.number]]
#guard MultiRoot.step Traversal.distinctSeed (nested false false) == nested false false
#guard MultiRoot.step Traversal.distinctSeed (nested true true) == nested true true
#guard (nested true false).rebuild Traversal.distinctSeed none == rewritten
#guard (nested true true).rebuild Traversal.distinctSeed none == nested true true

#guard ((nested true false).eval data).head?.map List.length == some 2
#guard ((rewritten.eval data).head?.map List.length) == ((nested true false).eval data).head?.map List.length
#guard ((nested true false).eval data) == rewritten.eval data

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then rewritten else nested true false
  let baseline := opt.objective (nested true false)
  return r.plan == plan &&
    r.execute data == (nested true false).eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"rec.distinct", ``Traversal.distinctSeed, ``sound, ``Optimizer.optimize, ``regression,
   "DISTINCT-runnable recursion over an ALL seed corrected to set semantics; shared scans, repeated roots, NULLs, duplicates, empty closure"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecDistinct
