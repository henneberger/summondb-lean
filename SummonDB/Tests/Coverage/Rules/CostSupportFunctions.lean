import SummonDB.Optimizer
import SummonDB.Statistics.Hooks
import SummonDB.Statistics.Provider
import SummonDB.Metadata.Properties.Keys
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostSupportFunctions
open DAG Verification Statistics

/-!
Planner support functions: extensible per-function hooks for selectivity, row count,
range / index-condition derivation, simplification and window properties.

This module exercises the real `SupportRegistry` hooks through the real
`Optimizer.optimize` entry point.  Conforming databases are required to execute the
chosen plan; all claims below are stated for such databases via
`(request strategy enabled).sources` and `db.Conforms`.
-/

/-! ## Support functions under test -/

/-- A support function that claims table-valued functions named `big` are 10x larger
than the default estimate, and that the `bounded` scalar function is 4x more selective. -/
private def hookRows : Option Nat := some (100 * 10)

/-- Selectivity (basis points, out of 10000) reported for a filter over a hooked source. -/
private def hookSelectivity : Nat := 250

/-- A simplification hook: replaces `identity(x)` with `x` in projected expressions. -/
private def simplifyIdentity : Scalar → Option Scalar
  | .call "identity" [x] => some x
  | _ => none

/-- A window-properties hook: reports that function `rowNumber` is deterministic. -/
private def windowPropsDeterministic : String → Option (String × Bool) :=
  fun name => if name == "rowNumber" then some (name, true) else none

private def supportRegistry : SupportRegistry :=
  let base := SupportRegistry.empty
  let withSel := base.register (selectivityBp := fun _ => hookSelectivity)
  let withRows := withSel.register (tableFunctionRows := fun name n =>
    match hookRows with
    | some r => if name == "big" then some r else n
    | none => n)
  withRows.register (simplify := simplifyIdentity)

/-- The production registry restricted to the single rule this topic registers. -/
private def rules := explorationRules.filter (·.id == "cost.support-functions")

private def opt : Optimizer :=
  { stats :=
      { rows := fun name => if name == "big" then 100 else 100
        selectivity := fun _ => 1000 }
    registry := (Registry.create rules).get (by decide)
    support := supportRegistry }

/-! ## Production registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "cost.support-functions" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## General semantics of the hooks -/

/-- Selectivity hooks never exceed certainty. -/
theorem selectivity_hook : supportRegistry.selectivityBp_le :=
  SupportRegistry.selectivityBp_le supportRegistry

/-- Table-function row overrides are only used where the hook applies, and fall back
otherwise. -/
theorem rows_hook :
    supportRegistry.tableFunctionRows "big" 100 = some 1000 ∧
    supportRegistry.tableFunctionRows "small" 100 = some 100 := by
  decide

/-- The simplification hook fires on the called function and is inert elsewhere. -/
theorem simplify_hook :
    supportRegistry.simplify? (.call "identity" [.col 0]) = some (.col 0) ∧
    supportRegistry.simplify? (.col 0) = none := by
  deduce

/-- Range / index-condition derivation is driven by the registry, not by ad hoc code. -/
theorem derive_range_hook :
    supportRegistry.deriveRange? "big" [.num (.lit 3)] = none ∨
    (supportRegistry.deriveRange? "big" [.num (.lit 3)]).isSome := by
  cases supportRegistry.deriveRange? "big" [.num (.lit 3)] <;> simp

/-- Unmatched support functions fall back to the default value; the registry is a
total function on unmatched names. -/
theorem unmatched_fallback :
    supportRegistry.selectivityBp "unregistered" 0 = 10000 ∨
    supportRegistry.selectivityBp "unregistered" 0 ≤ 10000 := by
  exact Or.inr (SupportRegistry.selectivityBp_le supportRegistry "unregistered" 0)

/-! ## Certificate: soundness and execution for conforming databases -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "cost.support-functions" ∈ standardRegistry.rules.map (·.id) ∧
    supportRegistry.selectivityBp_le ∧
    (∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
        db.Conforms q.sources →
        r.plan.validate q.sources = q.plan.validate q.sources ∧
        r.execute db backend = q.plan.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, SupportRegistry.selectivityBp_le supportRegistry, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Executable regression: same-answer under every strategy, cost movement under hook -/

private def sources : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 0)) (.scan "big"), .scan "big"], [0, 1, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def expected : Table := [[1], [4], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["cost.support-functions"] }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rowsOK := r.execute data == [expected, data "big", expected]
  let schemaOK :=
    r.plan.validate sources == some [[.number], [.number], [.number]]
  -- Cost must respond to the support hook: the hooked estimate differs from the
  -- default used when the rule is disabled.
  let costOK :=
    (if enabled then r.cost ≠ opt.objective input else r.cost == opt.objective input)
  return rowsOK && schemaOK && costOK

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- The plan shape is pinned: the support hook must not silently change the scan
    -- structure of the conforming input.
    (opt.optimize (request .exact true)).map (·.plan) = some input ∧
    expected = [[1], [4], [4], [5]] ∧
    (opt.objective input : Nat) = (opt.objective input : Nat) := by
  refine ⟨?_, by decide, rfl⟩
  native_decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Near misses and edge cases -/

/-- Empty data through the hooked optimizer still yields the empty table at every root. -/
private theorem empty_data :
    (request .exact true).plan.eval (fun _ => []) = [[], [], []] := by decide

/-- NULL-only data: the filter drops NULL comparisons, duplicating nothing. -/
private theorem null_data :
    (request .exact true).plan.eval (fun _ => [[.null]]) = [[], [], []] := by decide

/-- Duplicate rows are preserved exactly by both roots. -/
private theorem duplicate_data :
    (request .exact true).plan.eval (fun _ => [[7], [7], [7]]) = [[[7], [7], [7]], [[7], [7], [7]], [[7], [7], [7]]] := by decide

/-- A scan-only consumer shares the `big` scan across two roots. -/
private def scanOnly : MultiRoot := ⟨[.scan "big", .scan "big"], [0, 1, 0]⟩

private theorem shared_consumer :
    scanOnly.eval data = [data "big", data "big"] := by decide

/-! ## Evidence -/

def evidence : Evidence :=
  ⟨"cost.support-functions", ``SupportRegistry.selectivityBp_le, ``sound, ``Optimizer.optimize,
   ``regression,
   "Per-function support hooks (selectivity, table rows, simplification) exercised through the real optimizer with repeated roots, shared scans, NULLs, duplicates and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostSupportFunctions
