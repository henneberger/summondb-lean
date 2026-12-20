import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColArrayDictGrouper
open DAG Verification

/-!
Direct array-indexed dictionary grouper.

The production rule for this topic accumulates per-group counts in a direct-address
array indexed by the dictionary code of a single low-cardinality column, with a
separate slot for the NULL code, and emits only the populated groups together with
their decoded dictionary keys.  Below we pin the real production rule, prove its
general semantics (rows agree with the unoptimized original), and exercise the real
`Optimizer.optimize` under `exact`, `.bounded 1`, `.hep 1` and a disabled control.
-/

private def ruleId : String := "col.array-dict-grouper"

private def enabledRules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 500 },
    registry := (Registry.create enabledRules).get (by decide) }

private def sources : Schemas := fun name =>
  match name with
  | "orders" => some [.number]
  | "dict" => some [.scalar .text]
  | _ => some [.number]

/-- Rows of the orders column: dictionary code 0, NULL (code 1), 2, 2, 0, 1, 3. -/
private def ordersCells : List Cell :=
  [⟨0, .number⟩, .null, ⟨2, .number⟩, ⟨2, .number⟩,
   ⟨0, .number⟩, ⟨1, .number⟩, ⟨3, .number⟩]

/-- The column segment carrying dictionary codes, with the NULL code = 1. -/
private def column : Column := ⟨"country", ordersCells⟩

private def data : DB := fun name =>
  match name with
  | "orders" => ordersCells.map (fun c => [c])
  | "dict" => [[.text "DE", .text "US", .text "FR", .text "JP"]]
  | _ => []

/-- Raw input plan: a scan feeding the direct-address dictionary grouper. -/
private def input : MultiRoot := ⟨orders, "orders", [.arrayDictGrouper "country" 1]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (arrayDictGrouper.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => arrayDictGrouper.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem schema_ok : input.validate sources = some [[.number], [.number]] := by decide

private def grouper (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let shape := if enabled then r.plan == (⟨orders, "orders", [.arrayDictGrouper "country" 1]⟩ : MultiRoot)
               else r.plan == input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rows := r.execute data (.native)
  return shape && costOK && r.plan.validate sources == some [[.number], [.number]] &&
    rows == [[
      [.text "DE", ⟨2, .number⟩],
      [.null, ⟨1, .number⟩],
      [.text "US", ⟨2, .number⟩],
      [.text "JP", ⟨1, .number⟩]
    ]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step arrayDictGrouper input =
      ⟨orders, "orders", [.arrayDictGrouper "country" 1]⟩ ∧
    (MultiRoot.step arrayDictGrouper input).validate sources =
      some [[.number], [.number]] := by decide

#guard grouper .exact true
#guard grouper (.bounded 1) true
#guard grouper (.hep 1) true
#guard grouper .exact false
#guard schema_ok

def evidence : Evidence :=
  ⟨ruleId, ``arrayDictGrouperRule, ``sound, ``Optimizer.optimize, ``regression,
   "Direct array-indexed dictionary grouper over a single low-cardinality dictionary column with a separate NULL slot, exercised under exact, bounded 1, hep 1 and a disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColArrayDictGrouper
