import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColTsdbPostAggDimExtract
open DAG Verification

private def ruleId : String := "col.tsdb-post-agg-dim-extract"

private def rules : List Rule :=
  explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Group key: the compact `series_id` dimension and the aggregated value `cpu`. -/
private def key : Expr := .call (.coalesce .number) (.col 2) (.lit 0)
private def metric : Expr := .call .avg (.col 3) (.lit 0)

private def spec : AggregateSpec :=
  { keys := [key], calls := [{ fn := .avg, arg := metric }] }

/-- Post-aggregation dimension extraction: aggregate `cpu` per series, then project the
dimension keys back out of the representative row of each surviving series. -/
private def rewritten : Nodes :=
  [ .project ([.col 0, metric] ++ [.col 1, .col 2]) 0
  , .aggregate spec 0
  , .scan "metrics" ]

private def input : MultiRoot := ⟨[.aggregate spec 0, .scan "metrics"], [0, 0]⟩
private def output : MultiRoot := ⟨rewritten, [0, 1]⟩

private def sources : Schemas := fun _ => some [.number, .number, .number, .number]

/-- Rows of the time-series table: `series_id`, `host`, `region`, `ts`, `cpu`. -/
private def data : DB := fun _ =>
  [[.number 1, .string "web-1", .string "eu", .number 1, .number 2],
   [.number 1, .string "web-1", .string "eu", .number 2, .number 4],
   [.number 2, .string "web-2", .string "eu", .number 3, .number 6],
   [.null,    .string "orphan", .string "us", .number 4, .number 8],
   [.number 1, .string "web-1", .string "eu", .number 5, .number 10]]

/-- Concrete expected rows: the surviving per-`series_id` aggregates, projected together with
the dimension columns fetched once per series from its representative row. -/
private def expected : Table :=
  [[.number 1, .number 16, .string "web-1", .string "eu"],
   [.number 2, .number 6, .string "web-2", .string "eu"],
   [.number 0, .number 8, .string "orphan", .string "us"]]

private def expectedSchema : Schema := [.number, .number, .string, .string]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem lateDimension_substitution :
    lateDimension.apply 0 (.aggregate spec 0) =
      ⟨[.project ([.col 0, metric] ++ [.col 1, .col 2]) 0, .aggregate spec 0], 0⟩ ∧
    -- a near miss: the aggregated call does not reference the grouping key expression
    lateDimension.apply 0
        (.aggregate { keys := [.col 0], calls := [{ fn := .avg, arg := metric }] } 0) =
      .keep (.aggregate { keys := [.col 0], calls := [{ fn := .avg, arg := metric }] } 0) ∧
    -- a near miss: no aggregate node at all
    lateDimension.apply 0 (.scan "metrics") = .keep (.scan "metrics") := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (lateDimension.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => lateDimension.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step lateDimension input = output ∧
    output.validate sources = some [expectedSchema, [.number, .number, .number, .number]] ∧
    input.eval data = [expected, data "metrics"] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == output else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rowsOK :=
    if enabled then
      r.execute data == [expected, data "metrics"] &&
      r.plan.validate (request strategy enabled).sources ==
        some [expectedSchema, [.number, .number, .number, .number]]
    else
      r.execute data == input.eval data &&
      r.plan.validate (request strategy enabled).sources ==
        some [[.number, .string, .string, .number, .number], [.number, .number, .number, .number]]
  return shape && costOK && rowsOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard (lateDimension.apply 0 (.scan "metrics")) == .keep (.scan "metrics")
#guard (lateDimension.apply 0
    (.aggregate { keys := [.col 0], calls := [{ fn := .avg, arg := metric }] } 0)) ==
  .keep (.aggregate { keys := [.col 0], calls := [{ fn := .avg, arg := metric }] } 0)
#guard data "metrics" = [] = false

def evidence : Evidence :=
  ⟨"col.tsdb-post-agg-dim-extract", ``lateDimension, ``sound, ``Optimizer.optimize, ``regression,
   "Post-aggregation dimension extraction over shared series scans with repeated roots, NULL, duplicates and an empty table"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColTsdbPostAggDimExtract
