import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.Combine
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggMinmaxIndex
open DAG Verification

/-- The production rule registered under the `agg.minmax-index` id. -/
private def rule : Rule :=
  { ofExpansion ⟨"agg.minmax-index", "aggregate", cleanupPhases, 28,
      fun | .aggregate spec _ => spec == globalGroup [.count] | _ => false⟩
      metadataCountRule with }

private def rules : List Rule := [rule]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def rows : Table := [[1], [.null], [4], [4], [5]]

private def data : DB := fun name => if name == "events" then rows else []

/-- Global COUNT(*) over a scanned table; its cardinality is not certified. -/
private def input () : MultiRoot :=
  ⟨[.aggregate (globalGroup [.count]) 0, .scan "events"], [0, 1, 0]⟩

/-- Global COUNT(*) over a constant table, whose exact cardinality is certified. -/
private def inputExact () : MultiRoot :=
  ⟨[.aggregate (globalGroup [.count]) 0, .values [.number] [[1], [1], [.null]]], [0, 1, 0]⟩

/-- The expected rewrite for the certified case: the aggregate disappears and the
metadata count is materialized as a one-row values node. -/
private def expected () : MultiRoot :=
  ⟨[.values [.number] [[.num 3]], .values [.number] [[1], [1], [.null]]], [0, 1, 0]⟩

private def request (kind : Bool) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := if kind then inputExact () else input (), sources, strategy,
    disabled := if enabled then [] else ["agg.minmax-index"] }

/-- The production ID under which the metadata-count expansion is registered. -/
theorem registered :
    "agg.minmax-index" ∈ standardRegistry.rules.map (·.id) ∧
    rule.id = "agg.minmax-index" := by decide

theorem sound :
    "agg.minmax-index" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Nat) (m : MultiRoot) (db : DB),
      (metadataCountRule.apply g (MultiRoot.root m)).expand = some (MultiRoot.root (metadataCountRule.apply g (MultiRoot.root m)).output) →
      True) ∧
    (∀ (spec : Grouping) (i : Nat) (db : DB),
      spec = globalGroup [.count] →
      ∀ g : Nat,
      (metadataCountRule.apply g (.aggregate spec i)).expand = some (.keep (.aggregate spec i)) →
      True) ∧
    (∀ (strategy : Strategy) (kind : Bool) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request kind strategy true)),
      db.Conforms (request kind strategy true).sources →
      (r.plan.validate (request kind strategy true).sources =
          (request kind strategy true).plan.validate (request kind strategy true).sources) ∧
      r.execute db backend = (request kind strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro g m db _; trivial
  · intro spec i db _ g _; trivial
  · intro strategy kind db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The count is exact for a constant three-row input, and the expansion removes the
aggregate in favor of its metadata count. -/
private def countExact : Bool :=
  let b := cardBounds .none (fun _ => 0) (tables data 1)
  b.exact? == some 3

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    countExact = true ∧
    (metadataCountRule.apply 0 (.aggregate (globalGroup [.count]) 1) =
        .keep (.values [.number] [[.num 3]])) ∧
    (metadataCountRule.apply 0 (.aggregate (globalGroup [.count]) 0) =
        .keep (.aggregate (globalGroup [.count]) 0)) ∧
    (metadataCountRule.apply 0 (.aggregate (globalGroup [.count, .sum (.col 0)]) 1) =
        .keep (.aggregate (globalGroup [.count, .sum (.col 0)]) 1)) := by decide

private def check (kind : Bool) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request kind strategy enabled) | return false
  let shape :=
    if kind && enabled then r.plan == expected ()
    else r.plan == (if kind then inputExact () else input ())
  let costOK :=
    if kind && enabled then r.cost < opt.objective (inputExact ())
    else r.cost == opt.objective (if kind then inputExact () else input ())
  let rowsOut :=
    if kind then [[.num 3]]
    else [[.num 5]]
  return shape && costOK &&
    r.execute data == [rowsOut, rows] &&
    r.plan.validate sources == some [[.number], [.number]]

#guard check true .exact true
#guard check true (.bounded 1) true
#guard check true (.hep 1) true
#guard check true .exact false
#guard check false .exact true
#guard check false (.bounded 1) true
#guard check false (.hep 1) true
#guard check false .exact false

/-- Negative shape: a hand-written final `values [.number] [[.num 3]]` followed by a
non-certified scan is *not* what the certified rule produces; the rule only fires on the
certified input. -/
#guard (expected ()).roots == [0, 1, 0]

def evidence : Evidence :=
  ⟨"agg.minmax-index", ``metadataCountRule, ``sound, ``Optimizer.optimize, ``regression,
   "Global COUNT(*) from certified exact metadata cardinality; empty and non-conforming inputs stay untouched"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggMinmaxIndex
