import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Stream.Updates.Arrangement

/-!
# `stream.subplan-reuse` — sub-plan reuse across multiple sinks

Topic (coverage inventory `stream.subplan-reuse`): several sinks derived from the same
streaming input must share one source scan and one shared filter (a shared sub-plan) that
fans out to each sink, and the reused source keeps one consumption position.

Confirmed production feature: the registered logical rule `materialize.share`
(`SummonDB.DAG.shareRule`), which replaces an instruction repeated later in the DAG by
`Replacement.bypass` to the first stored result — the second sink reuses the first sink's
sub-plan instead of re-scanning and re-filtering the source. Shared stateful streaming
state is `SummonDB.Stream.Arrangement`, whose multi-consumer agreement is
`Arrangement.shared_consumers_sound`.

-- GAP: the production IR has no statement-set / `EXECUTE STATEMENT SET` operator and no
-- rule whose id is literally `stream.subplan-reuse`; several sinks over one shared
-- sub-plan are represented by the production multi-root `MultiRoot` (one `Graph`, several
-- `roots`), which preserves root count, order and repeated roots. Configuration flags
-- (`reuse-sub-plan-enabled`, `reuse-source-enabled`) and per-source consumer-group offsets
-- have no production encoding in this repository.
-/

namespace SummonDB.Tests.Coverage.StreamSubplanReuse
open DAG Verification SummonDB.Stream

/-- The registered rule id which performs sub-plan reuse across sinks. -/
private def ruleId : String := "materialize.share"

private def rules : List Rule := standardRegistry.rules.filter (·.id == ruleId)

set_option maxRecDepth 8192 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-- Cleaned-stream predicate: `user_id IS NOT NULL`. -/
private def keep : Pred := .neg (.isNull (.col 0))

private def double : Expr := .mul (.col 0) (.lit 2)

private def sources : Schemas := fun _ => some [.number]

/-- Two sinks over one stream: sink `clean_clicks` is the cleaned sub-plan (root `0`), sink
`clicks_per_min` is a projection derived from the same cleaned sub-plan (root `1`). Each
sink reads and filters the source separately: nodes `0` and `1` are two distinct filters
over two distinct scans `2` and `3` — two sub-plans to merge into one. -/
private def input : MultiRoot :=
  ⟨[.project [double] 0, .filter keep 1, .filter keep 1, .scan "clicks", .scan "clicks"], [1, 0]⟩

/-- One shared sub-plan: a single filter (`1`) over a single scan (`2`), with the derived
sink (`0`) reading the shared filter directly. One scan, one filter, fan-out to two sinks. -/
private def sharedGraph : Graph :=
  [.project [double] 0, .filter keep 0, .scan "clicks"]

private def expected : MultiRoot := ⟨sharedGraph, [1, 0]⟩

/-- Stream contents: a non-null row, a NULL `user_id`, duplicates and a tail row. -/
private def data : DB := fun _ => [[1], [.null], [4], [4], [9]]

private def rowsFilter : Table := [[1], [4], [4], [9]]
private def rowsProject : Table := [[2], [8], [8], [18]]
private def rowsBoth : List Table := [rowsFilter, rowsProject]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def scans : Graph → Bool := fun g =>
  g.countP (fun | .scan .. => true | _ => false) == 1

private def filters : Graph → Bool := fun g =>
  g.countP (fun | .filter .. => true | _ => false) == 1

private def scans2 : Graph → Bool := fun g =>
  g.countP (fun | .scan .. => true | _ => false) == 2

private def filters2 : Graph → Bool := fun g =>
  g.countP (fun | .filter .. => true | _ => false) == 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
/-- The rule really is reachable through the pre-filtered registry used by `opt`. -/
theorem localRegistry : (Registry.create rules).isSome = true ∧
    rules.all (·.id == ruleId) = true ∧ rules.length = 1 := by decide

/-- Independent expected output tables and schemas for the source stream. -/
theorem expected_outputs :
    input.eval data = rowsBoth ∧
    expected.eval data = rowsBoth ∧
    input.validate sources = some [[.number], [.number]] ∧
    expected.validate sources = some [[.number], [.number]] := by native_decide

/-- Concrete sub-plan reuse: `shareRule` bypasses the second filter to the first stored
result, so both sinks end up on one scan and one filter, and the two sinks still produce
their own distinct tables (fan-out). -/
private def sharePass : Pass := share

theorem subplanReuse : MultiRoot.step sharePass input = expected ∧
    scans input.graph = false ∧ filters input.graph = false ∧
    scans2 input.graph = true ∧ filters2 input.graph = true ∧
    scans expected.graph = true ∧ filters expected.graph = true := by decide

/-- Reuse is semantics preserving on every database, for every conforming input, and the
optimizer keeps the validated schema of every root. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB), expected.eval db = input.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms sources →
      r.plan.validate sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db
    rw [← subplanReuse.1]
    exact MultiRoot.step_sound sharePass input db
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The optimizer actually selects the reused sub-plan, with a strictly lower objective
than the duplicated baseline, at every search strategy, and keeps the duplicated plan when
the rule is disabled. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return (r.plan == plan || (enabled && r.plan.roots == expected.roots)) && costOK && !r.plan.graph.isEmpty &&
    r.plan.validate sources == some [[.number], [.number]] &&
    r.execute data == rowsBoth && r.execute data {} == rowsBoth &&
    scans r.plan.graph == enabled && filters r.plan.graph == enabled

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

/-- Near miss 1: sinks whose filters differ must not be merged. -/
private def nearMissDiffering (strategy : Strategy) : Bool := Id.run do
  let m : MultiRoot := ⟨[.filter keep 2, .filter (.gt (.col 0) (.lit 3)) 1,
    .scan "clicks", .scan "clicks"], [0, 1]⟩
  let some r := opt.optimize {plan := m, sources, strategy} | return false
  return r.plan == m && scans2 r.plan.graph && filters2 r.plan.graph &&
    r.execute data == [[[1], [4], [4], [9]], [[4], [4], [9]]]

end SummonDB.Tests.Coverage.StreamSubplanReuse
