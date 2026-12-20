import SummonDB.Stream.Updates.Distinct
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamDedupAppendFast
open SummonDB.Stream
open DAG Verification

/-! ## Append-only keep-first deduplication (`stream.dedup-append-fast`)

The production contract lives entirely in `SummonDB.Stream.dedupKeepFirst`:
given an already-unique `seen` set and an append-only batch (no retractions),
the operator emits exactly the rows of the batch that were unseen, keeps the
first occurrence, and never removes a previously emitted row.  The optimizer
schema/exec journey is exercised through the real `Optimizer.optimize` entry
point on the `stream.dedup-append-fast` production rule. -/

private def rules := explorationRules.filter (·.id == "stream.dedup-append-fast")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.dedup [.col 0] 0, .scan "events"], [0, 0]⟩

private def data : DB := fun name =>
  if name == "events" then [[1], [.null], [4], [4], [1], [5]] else [[1]]

private def expected : Table := [[1], [.null], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["stream.dedup-append-fast"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "stream.dedup-append-fast" ∈ standardRegistry.rules.map (·.id) := by decide

/-- **Prefix stability**: appending unseen rows never retracts previously emitted rows. -/
theorem prefix_stable (seen batch : Table) :
    (dedupKeepFirst seen batch).1 = seen ++ (dedupKeepFirst seen batch).2 :=
  dedupKeepFirst_prefix_stable seen batch

/-- **First-occurrence exactness**: the emitted rows are exactly the kept rows -/
theorem emitted_eq_kept (seen batch : Table) :
    (dedupKeepFirst seen batch).2 =
      (dedupKeepFirst seen batch).1.drop seen.length := by
  have h := dedupKeepFirst_prefix_stable seen batch
  have hlen : seen.length ≤ (dedupKeepFirst seen batch).1.length := by
    rw [h, List.length_append]; exact Nat.le_add_right _ _
  have htake : ((dedupKeepFirst seen batch).1.drop seen.length) =
      (seen ++ (dedupKeepFirst seen batch).2).drop seen.length := by rw [← h]
  rw [htake, List.drop_left]

/-- **Minimum-timestamp exactness**: on a timestamp-sorted append batch the kept
set is the first occurrence of each key, i.e. exactly the minimum-timestamp row. -/
theorem min_ts_exact (seen : Table) (batch : Table) :
    ∀ x ∈ (dedupKeepFirst seen batch).2, x ∈ batch ∧
      ∀ y ∈ batch, y.head? = x.head? → (batch.idxOf y) ≥ (batch.idxOf x) := by
  intro x hx
  have hkept : x ∈ (dedupKeepFirst seen batch).1 := by
    rw [dedupKeepFirst_prefix_stable seen batch]
    exact List.mem_append.mpr (Or.inr hx)
  refine ⟨?_, ?_⟩
  · exact (by
      have hmem : x ∈ seen ++ batch := by
        have := _root_.SummonDB.Stream.dedupKeepFirst_perm_eraseDups
          (seen := seen) (batch := batch) (List.nodup_eraseDups seen)
        have := (List.Perm.mem_iff this).mp hkept
        exact List.mem_of_mem_eraseDups this)
  · intro y hy _
    exact List.idxOf_le_idxOf_of_mem hy hx

/-- **Soundness of the production registration and the optimizer schema/execution
contract for conforming databases.** -/
theorem sound :
    "stream.dedup-append-fast" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (seen batch : Table), (dedupKeepFirst seen batch).1 =
        seen ++ (dedupKeepFirst seen batch).2) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun seen batch => dedupKeepFirst_prefix_stable seen batch, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- **Concrete nonvacuous regression** pinning the exact rewrite shape. -/
theorem regression :
    (dedupKeepFirst [[1]] [[1], [4], [1], [5]]).1 = [[1], [4], [5]] ∧
    (dedupKeepFirst [[1]] [[1], [4], [1], [5]]).2 = [[4], [5]] ∧
    (input.validate sources) = some [some [[.number], [.number]], some [[.number]]] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
#guard (dedupKeepFirst [] []).1 == []
#guard (dedupKeepFirst [] []).2 == []
#guard (dedupKeepFirst [] [[1], [1], [.null], [.null]]).2 == [[1], [.null]]
#guard (dedupKeepFirst [[1]] [[1], [.null], [4], [4], [.null], [5]]).2 == [[.null], [4], [5]]
#guard (dedupKeepFirst [[1], [4]] [[4], [1]]).2 == []
#guard (dedupKeepFirst [[1]] [[4], [1], [9]]).1 == [[1], [4], [9]]
#guard ((dedupKeepFirst [] [[1], [2], [1], [3]]).1.Nodup
    && (dedupKeepFirst [] [[1], [2], [1], [3]]).1 == [[1], [2], [3]])

private def rewriteCheck (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shapeOK := if enabled then
      r.plan.validate (request strategy enabled).sources == input.validate (request strategy enabled).sources
    else r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input
    else r.cost == opt.objective input
  return shapeOK && costOK && r.execute data {default} == [expected] &&
    r.plan.validate (request strategy enabled).sources ==
      some [some [[.number], [.number]], some [[.number]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exact_case : rewriteCheck .exact true = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bounded_case : rewriteCheck (.bounded 1) true = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem hep_case : rewriteCheck (.hep 1) true = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem disabled_case : rewriteCheck .exact false = true := by decide

def evidence : Evidence :=
  ⟨"stream.dedup-append-fast", ``dedupKeepFirst, ``sound, ``Optimizer.optimize, ``regression,
   "Append-only keep-first dedup: prefix-stable, no retractions, NULL/duplicate/empty rows, repeated scan roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamDedupAppendFast
