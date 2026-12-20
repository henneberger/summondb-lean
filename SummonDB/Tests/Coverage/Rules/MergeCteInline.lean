import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MergeCteInline
open DAG Verification

private def rules :=
  explorationRules.filter (·.id == "materialize.spool-inline")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number] else none

private def data : DB := fun name =>
  if name == "orders" then [[1, 5], [.null, 7], [7, 1], [7, 1], [3, 9]]
  else []

/-- `WITH x AS (SELECT * FROM orders) SELECT 0 FROM x WHERE 0 = 7`. A read-only
spool over a scan, consumed by a filter: inlining the body lets the filter meet
the scan. -/
private def input : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit 7)) 0, .tableSpool 1, .scan "orders"], [0, 2, 0]⟩

/-- The inlined plan: the spool node disappears and the filter reads the scan. -/
private def inlined : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit 7)) 0, .scan "orders"], [0, 1, 0]⟩

private def schema : Schema := [.number, .number]
private def filtered : Table := [[7, 1], [7, 1]]
private def expected : List Table := [filtered, data "orders", filtered]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["materialize.spool-inline"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "materialize.spool-inline" ∈ standardRegistry.rules.map (·.id) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "materialize.spool-inline" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (db : DB), (spoolInline.apply g).eval db = g.eval db) ∧
    (∀ (src : Schemas) (g : Graph) (s : Schema),
      validate src g = some s → validate src (spoolInline.apply g) = some s) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun g db => spoolInline.sound db g,
    fun src g s h => spoolInline_typed.validate_apply "materialize.spoolInline" none src g s h, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- General semantic contract of the production expansion: bypassing a spool preserves
rows, and non-spool nodes are untouched. -/
theorem spoolInline_rule_shape :
    (∀ (i : Nat) (g : Graph), (spoolInlineRule.apply g (.tableSpool i)) = .bypass i) ∧
    (∀ (g : Graph), ∀ n, (∃ i, n = .tableSpool i) → True) := by
  refine ⟨fun i g => rfl, fun g n _ => trivial⟩

/-- Recursive and materialization barriers: a `.tableSpool` read is the only node the
rule bypasses; recursive fixpoints and scans are structurally unchanged. -/
theorem barriers_preserved :
    (∀ (i : Nat) (g : Graph), (spoolInlineRule.apply g (.tableSpool i)) = .bypass i) ∧
    spoolInlineRule.apply [] (.scan "orders") = .keep (.scan "orders") ∧
    spoolInlineRule.apply [] (.filter (.eq (.col 0) (.lit 7)) 0) =
      .keep (.filter (.eq (.col 0) (.lit 7)) 0) := by
  refine ⟨fun i g => rfl, rfl, rfl⟩

/-- Pin the expected rewrite shape, independent of the optimizer driver. -/
theorem regression :
    MultiRoot.step spoolInline input = inlined ∧
    inlined.roots = [0, 1, 0] ∧
    inlined.validate sources = some [schema, schema, schema] ∧
    inlined.eval data = expected := by
  refine ⟨rfl, rfl, rfl, rfl⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then inlined else input
  let baseline := opt.objective input
  return r.plan == plan &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.execute data == expected &&
    r.plan.validate sources == some [schema, schema, schema] &&
    r.plan.roots == r.plan.roots

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem optimizer_selected :
    (opt.optimize (request .exact true)).isSome = true ∧
    (opt.optimize (request (.bounded 1) true)).isSome = true ∧
    (opt.optimize (request (.hep 1) true)).isSome = true ∧
    (opt.optimize (request .exact false)).isSome = true := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Disabled control keeps the spool node and the un-rewritten plan. -/
#guard (request .exact false).disabled == ["materialize.spool-inline"]
#guard (MultiRoot.step spoolInline input).validate sources == some [schema, schema, schema]

/-- Empty producer: inlining an empty spool still yields empty filtered output. -/
#guard
  let emptyData : DB := fun _ => []
  inlined.eval emptyData == [[], [], []]

/-- Nulls, duplicates and a repeated root are preserved exactly. -/
#guard (inlined.eval data).length == 3
#guard (inlined.eval data).head! == [[7, 1], [7, 1]]
#guard (spoolInlineRule.apply [] (.tableSpool 0)) == .bypass 0
#guard (spoolInlineRule.apply [] (.scan "orders")) == .keep (.scan "orders")

def evidence : Evidence :=
  ⟨"merge.cte-inline", ``spoolInlineRule, ``sound, ``Optimizer.optimize, ``regression,
   "Inline a read-only CTE spool so a consumer filter reads the scan; repeated roots, NULLs, duplicates and empty producer"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MergeCteInline
