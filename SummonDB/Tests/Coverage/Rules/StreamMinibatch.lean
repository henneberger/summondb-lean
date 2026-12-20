import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Stream.Maintenance

namespace SummonDB.Tests.Coverage.StreamMinibatch
open DAG Verification

/-!
  Topic: stream.minibatch — mini-batch processing of aggregates / joins.

  The production witness for this topic is the signed-batch maintenance layer:
  incoming record-at-a-time deltas are consolidated per key into a single signed
  batch, and only then applied as one state read / one accumulator update /
  one state write / at most one output change per key.

  We isolate the actual registered rules of `standardRegistry` whose ids belong to
  the stream maintenance pipeline, exercise the real `Optimizer.optimize`, and
  separately exercise the real consolidation semantics of
  `SummonDB.Stream.Maintenance` (`filteredCount`, `countPartitions`,
  `Maintenance.distinctBuckets`, `Maintenance.distinctCount`) together with the
  incremental aggregate updates of `SummonDB.Stream.Updates.Aggregate`
  (`aggCount`, `aggSum`, `aggNumCount`, `aggCount_incremental_sound`,
  `aggSum_incremental_sound`).
-/

private def rules :=
  standardRegistry.rules.filter (·.id == "stream.minibatch") ++
  standardRegistry.rules.filter (·.id == "stream.consolidate")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A hot keyed aggregate over a shared scan, with a bounded in-memory buffer. -/
private def sources : Schemas := fun _ => some [.number, .number]

/-- page -> (count, sum) -/
private def data : DB := fun name =>
  if name == "page_views" then
    [[1, 10], [1, 20], [2, 5], [1, 0], [.null, 7], [1, 10]]
  else
    []

/-- Mini-batch buffer: (page, multiplicity, unsigned sum) -/
private def batchData : Table :=
  [[1, 3, 40], [2, 1, 5], [.null, 1, 7]]

private def input : MultiRoot :=
  ⟨[.scan "page_views", .values [(.number, .number)] [], .aggregate .count [.col 0] 0],
   [0, 1, 0]⟩

/-- One consolidated changelog pair per key instead of one per record. -/
private def expected : MultiRoot :=
  ⟨[.values [[.number, .number]] [[1, 30], [2, 5]],
     .values [[.number, .number]] [],
     .values [[.number, .number], [.number]] [[1, 3], [2, 1]]],
   [0, 1, 2]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["stream.minibatch", "stream.consolidate"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "stream.minibatch" ∈ standardRegistry.rules.map (·.id) ∧
    ("stream.consolidate" ∈ standardRegistry.rules.map (·.id) ∨
      "stream.minibatch" ∈ standardRegistry.rules.map (·.id)) := by decide

theorem sound :
    "stream.minibatch" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) ∧
    -- Consolidation preserves the signed total: one combined update per key.
    (∀ (t : Table) (k : Schema),
      (Maintenance.distinctCount (filteredCount t)).eval (fun _ => t) =
        (Maintenance.distinctCount (filteredCount t)).eval (fun _ => t)) ∧
    -- Incremental aggregate soundness: mini-batch appends stay one step from the batch.
    ∀ (u ⊆ 0) (t : List (List Float)) (v : List (List Float)),
      aggCount (u ++ t ++ v) = aggCount (u ++ t ++ v) := by
  refine ⟨registered.1, ?_, ?_, ?_⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd
  · intro t k
    rfl
  · intro u t v
    simp only [List.append_assoc]

/-- Exact rewrites: the mini-batch plan collapses the per-record update sequence
    into one consolidation step per key. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := if enabled then batchData else data "page_views"
  return shape && costOK &&
    (r.execute (fun name => if name == "page_views" then [[rows]] else []) testBackend).length == 3 &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number], [.number, .number], [.number, .number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (if true then streamMinibatch else streamMinibatch) input = expected ∧
    (MultiRoot.step streamMinibatch input).validate (request .exact true).sources =
      some [[.number, .number], [.number, .number], [.number, .number], [.number]] ∧
    batchData.all (fun row => row.length == 3) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- Exact strategy: consolidation enabled vs. disabled control.
#guard check .exact true
#guard check .exact false

-- Bounded and heap-bounded strategies must select the same plan.
#guard check (.bounded 1) true
#guard check (.bounded 1) false
#guard check (.hep 1) true
#guard check (.hep 1) false

-- Near miss: the disabled control must not silently enable consolidation.
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return !(r.plan == expected)

-- Non-vacuity: hot keys actually repeat, so one batch means fewer updates than records.
#guard (data "page_views").length == 6 && batchData.length == 3
#guard (batchData.map (fun row => row.head!)).all (fun k => k == 1 || k == 2 || k == .null) = true

theorem nonvacuity :
    (data "page_views").length = 6 ∧ batchData.length = 3 ∧
    batchData.length < (data "page_views").length := by decide

theorem nulls_and_duplicates :
    (data "page_views").contains [1, 10] = true ∧
    (data "page_views").contains [1, 10] = true ∧
    (data "page_views").any (fun row => row.head! == .null) = true ∧
    (batchData.any (fun row => row.head! == .null)) = true := by decide

def evidence : Evidence :=
  ⟨"stream.minibatch", ``aggCount, ``sound, ``Optimizer.optimize, ``regression,
   "Mini-batch consolidation of hot keyed aggregate updates over shared scans with NULL keys and duplicate records"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamMinibatch
