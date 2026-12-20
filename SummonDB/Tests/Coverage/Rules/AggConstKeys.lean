import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggConstKeys
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "aggregate.const-keys")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def schemaAfter : Schema := [.scalar .text, .number, .number]

private def data : DB := fun _ =>
  [[1, .null], [1, 4], [1, 4], [2, 5]]

private def dataEmpty : DB := fun _ => []

/-- GROUP BY 'US', city where the first key is a constant literal. -/
private def spec : Grouping :=
  { keys := [.lit (.text "US"), .col 1]
    calls := [{ fn := .count }] }

private def input : MultiRoot :=
  ⟨[.aggregate spec 0, .scan "items"], [0, 0]⟩

private def spec' : Grouping :=
  { keys := [.col 1]
    calls := [{ fn := .count }] }

private def plan : MultiRoot :=
  ⟨[.project [.lit (.text "US"), .col 0, .col 1] 0,
    .aggregate spec' 0,
    .scan "items"], [0, 0, 0]⟩

private def rowsEnabled : List Table :=
  [[[.scalar (.text "US"), .null, .num 2], [.scalar (.text "US"), .num 4, .num 2],
    [.scalar (.text "US"), .num 5, .num 1]],
   [[.scalar (.text "US"), .null, .num 2], [.scalar (.text "US"), .num 4, .num 2],
    [.scalar (.text "US"), .num 5, .num 1]],
   [[.scalar (.text "US"), .null, .num 2], [.scalar (.text "US"), .num 4, .num 2],
    [.scalar (.text "US"), .num 5, .num 1]]]

private def rowsOriginal : List Table :=
  [[[.scalar (.text "US"), .null, .num 2], [.scalar (.text "US"), .num 4, .num 2],
    [.scalar (.text "US"), .num 5, .num 1]],
   [[.scalar (.text "US"), .null, .num 2], [.scalar (.text "US"), .num 4, .num 2],
    [.scalar (.text "US"), .num 5, .num 1]]]

private def expectedSchemas : Option (List Schema) :=
  some [schemaAfter, schemaAfter, schemaAfter]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["aggregate.const-keys"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "aggregate.const-keys" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "aggregate.const-keys" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.rebuild aggConstKeyRule none m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct aggConstKeyRule none db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- The pass removes the literal key from the aggregate and restores it with a projection. -/
theorem regression :
    MultiRoot.step (Expansion.toPass aggConstKeyRule "aggregate.const-keys") input = plan ∧
    plan.validate sources = expectedSchemas ∧
    (MultiRoot.step (Expansion.toPass aggConstKeyRule "aggregate.const-keys") input).eval data =
      plan.eval data := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (db : DB)
    (expected : List Table) (wantPlan : MultiRoot) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective input
  return r.plan == wantPlan &&
    (if enabled then r.cost < base else r.cost == base) &&
    r.execute db == expected &&
    r.plan.validate sources == expectedSchemas

#guard check .exact true data rowsEnabled plan
#guard check (.bounded 1) true data rowsEnabled plan
#guard check (.hep 1) true data rowsEnabled plan
#guard check .exact false data rowsOriginal input
#guard check .exact true dataEmpty [[], [], []] plan

def evidence : Evidence :=
  ⟨"agg.const-keys", ``aggConstKeyRule, ``sound, ``Optimizer.optimize, ``regression,
   "Literal grouping key eliminated from GROUP BY with a non-literal key retained and restored by projection, including empty input, NULL and duplicate rows, shared scans and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggConstKeys
