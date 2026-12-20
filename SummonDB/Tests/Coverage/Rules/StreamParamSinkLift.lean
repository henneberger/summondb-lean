import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `mat.param-sink` — parameterized sink lifting

Tests `Rules.Materialization.paramSink` (`"mat.param-sink"`), registered in
`DAG.standardRegistry` via `DAG.materializationExtendedRules`.

It rewrites a global scalar aggregate over `filter (col j = $v) s` into a bypass of an
existing `tableSpool` that already maintains the parameterized aggregate over `s`.
-/

namespace SummonDB.Tests.Coverage.StreamParamSinkLift
open DAG Verification

/-! ## Fixtures -/

private def p : Pred := .eq (.col 0) (.lit 4)
private def paramAgg : Grouping := { calls := [{ fn := .count, filter := p }] }
private def boundAgg : Grouping := { calls := [{ fn := .count, filter := .const true }] }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[1], [4], [4], [.null], [5]]

/-- Multi-node DAG:
  0: `aggregate boundAgg 0` -> child 1 (`filter p 2`)
  1: `filter p 2`           -> child 4 (`scan "items"`)
  2: `tableSpool 0`         -> child 3 (`aggregate paramAgg 0`)
  3: `aggregate paramAgg 0` -> child 4 (`scan "items"`)
  4: `scan "items"`
-/
private def graph : Graph :=
  [.aggregate boundAgg 0, .filter p 2, .tableSpool 0, .aggregate paramAgg 0, .scan "items"]

private def input : MultiRoot := ⟨graph, [0, 2, 0]⟩
private def expected : Table := [[.num 2]]

private def rules := materializationExtendedRules.filter (·.id == "mat.param-sink")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["mat.param-sink"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.param-sink" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.param-sink" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Rules.Materialization.paramSink.toPass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Rules.Materialization.paramSink.toPass.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    MultiRoot.eval data input = [expected, expected, expected] ∧
    (AggCall.run { fn := .count, filter := .eq (.col 0) (.lit 4) } (data "items") = .num 2) ∧
    (AggCall.run { fn := .count, filter := .eq (.col 0) (.lit 1) } (data "items") = .num 1) ∧
    (AggCall.run { fn := .count, filter := .eq (.col 0) (.lit 6) } (data "items") = .num 0) ∧
    (AggCall.run { fn := .count, filter := .eq (.col 0) (.lit .null) } (data "items") = .num 0) := by
  decide

/-- Negative control: aggregate over a plain scan is not rewritten. -/
theorem negative_control :
    let plain : MultiRoot := ⟨[.aggregate boundAgg 0, .scan "items"], [0]⟩
    MultiRoot.step Rules.Materialization.paramSink.toPass plain = plain := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return costOK &&
    r.execute data == [expected, expected, expected] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.plan.roots.length == input.roots.length

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"mat.param-sink", ``Rules.Materialization.paramSink, ``sound, ``Optimizer.optimize,
   ``regression,
   "Global scalar aggregate over equality-filtered scan bypassed to maintained parameterized sink with repeated roots, duplicates, and NULLs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamParamSinkLift
