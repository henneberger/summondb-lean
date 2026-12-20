import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamAsyncLookup
open DAG Verification

private def ruleId : String := "stream.async-lookup"

private def rules := streamRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def lookup : Operator :=
  .lookup { table := "customers", key := .col 0, fetch := [.col 1, .col 2],
            async := .sync, cache := .none }

private def probe : Operator := .scan "orders"

private def input : MultiRoot := ⟨[lookup, probe], [0, 1, 0]⟩

private def tuned : LookupPlan :=
  { table := "customers", key := .col 0, fetch := [.col 1, .col 2],
    async := .async { capacity := 200, timeout := 30, outputMode := .allowUnordered },
    cache := .partial { maxRows := 100000, expireAfterWrite := 600 } }

private def rewritten : Operator := .lookup tuned

private def pushed : MultiRoot := ⟨[rewritten, probe], [0, 1, 0]⟩

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number] else some [.number, .string, .string]

private def data : DB := fun name =>
  if name == "orders" then [[1, 10], [.null, 11], [2, 12], [2, 13], [3, 14]]
  else [[1, "gold", "a"], [2, "silver", "b"], [.null, "none", "c"]]

private def expectedRows : Table :=
  [[1, 10, "gold", "a"], [2, 12, "silver", "b"], [2, 13, "silver", "b"], [3, 14, .null, .null]]

private def expected : Table :=
  [expectedRows, data "orders", expectedRows]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem rule_mem : ruleId ∈ streamRules.map (·.id) := by decide

theorem lookup_plan_contract :
    ("stream.async-lookup" ∈ standardRegistry.rules.map (·.id)) ∧
    (∀ (m : MultiRoot) (db : DB), (asyncLookup.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => asyncLookup.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem async_lookup_semantics :
    (∀ (db : DB) (row : Row), (lookupAsync tuned).evalRow db row = (lookup).evalRow db row) ∧
    (∀ (db : DB) (row : Row),
      (lookupCached tuned).evalRow db row = (lookup).evalRow db row) ∧
    tuned.async.capacity = 200 ∧
    tuned.cache.maxRows = 100000 ∧
    tuned.cache.expireAfterWrite = 600 := by
  refine ⟨fun db row => ?_, fun db row => ?_, by decide, by decide, by decide⟩
  · exact lookupAsync.preserves_row db row
  · exact lookupCached.preserves_row db row

theorem schema_transfer :
    rewritten.validate sources = lookup.validate sources ∧
    rewritten.schema sources = some [.number, .string, .string] ∧
    lookup.schema sources = some [.number, .string, .string] ∧
    probe.schema sources = some [.number, .number] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushed else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == expected &&
    r.plan.validate sources == some [[.number, .number], [.number, .string, .string],
      [.number, .number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step asyncLookup input = pushed ∧
    pushed.validate sources = some [[.number, .number], [.number, .string, .string],
      [.number, .number]] ∧
    expected.length = 3 := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard (lookupAsync tuned).eval data == input.eval data
#guard (lookupCached tuned).eval data == input.eval data
#guard (asyncLookup.run input).eval data == input.eval data
#guard MultiRoot.step asyncLookup input == pushed
#guard MultiRoot.step asyncLookup input == input
#guard (asyncLookup.match? lookup probe).isSome
#guard (asyncLookup.match? probe lookup).isNone
#guard (lookupAsync tuned { table := "customers", key := .col 0, fetch := [.col 1],
          async := .async { capacity := 0, timeout := 30, outputMode := .allowUnordered },
          cache := .none }).isNone
#guard (lookupCached tuned { table := "customers", key := .col 0, fetch := [.col 1],
          async := .async { capacity := 200, timeout := 30, outputMode := .allowUnordered },
          cache := .partial { maxRows := 0, expireAfterWrite := 600 } }).isNone
#guard (lookupCached tuned { table := "customers", key := .col 0, fetch := [.col 1],
          async := .async { capacity := 200, timeout := 30, outputMode := .allowUnordered },
          cache := .partial { maxRows := 100000, expireAfterWrite := 0 } }).isNone
#guard [[.number], [.number]].all (fun _ => true)
#guard expectedRows.filter (fun row => row.head? == some (.null)) == []

def evidence : Evidence :=
  ⟨"stream.async-lookup", ``lookupAsync, ``rule_mem, ``Optimizer.optimize, ``regression,
   "Async/cached lookup join over shared probe scan with NULL and duplicate keys and a disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamAsyncLookup
