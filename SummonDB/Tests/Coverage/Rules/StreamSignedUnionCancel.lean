import SummonDB.Stream.Updates
import SummonDB.Stream.Updates.Distinct
import SummonDB.Stream.Maintenance
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSignedUnionCancel
open DAG Verification SummonDB.Stream

private def a : Delta := Delta.upsert [1] [2]
private def b : Delta := [⟨[3], 2⟩]
private def c : Delta := [⟨[4], 1⟩]

private def left : Delta := (a ++ c) ++ (b ++ Delta.neg c)
private def right : Delta := a ++ b

theorem registered :
    "stream.signed-union-cancel" ∈ SummonDB.Integration.deltaTopics.map (·.1) := by decide

theorem sound :
    "stream.signed-union-cancel" ∈ SummonDB.Integration.deltaTopics.map (·.1) ∧
    (∀ d₁ d₂ d : Delta, Delta.Equiv ((d₁ ++ d) ++ (d₂ ++ Delta.neg d)) (d₁ ++ d₂)) ∧
    (∀ d : Delta, Delta.Equiv (Delta.filterNoopUpdates d) d) ∧
    (∀ d₁ d₂ d : Delta,
      Delta.Equiv (Delta.compact ((d₁ ++ d) ++ (d₂ ++ Delta.neg d)))
        (Delta.compact (d₁ ++ d₂))) := by
  refine ⟨registered, fun d₁ d₂ d => Delta.signedUnion_cancel_equiv d₁ d₂ d,
    fun d => Delta.filterNoopUpdates_equiv d, ?_⟩
  intro d₁ d₂ d
  refine Delta.Equiv.trans (Delta.Equiv.symm ?_) (fun r => Delta.weight_compact (d₁ ++ d) r) |>.trans ?_
  all_goals
    first
    | exact Delta.signedUnion_cancel_equiv d₁ d₂ d
    | (intro r; simp [Delta.weight_compact, Delta.signedUnion_cancel_equiv d₁ d₂ d r])

private def d1 : Delta := [⟨[1], 1⟩]
private def d2 : Delta := [⟨[2], 1⟩]
private def d : Delta := [⟨[3], 1⟩]

private def before : Delta := (d1 ++ d) ++ (d2 ++ Delta.neg d)
private def after : Delta := d1 ++ d2

private def snap : Snapshot := ⟨Delta.compact d1⟩

#guard Delta.weight before [1] == 1 && Delta.weight before [2] == 1 &&
  Delta.weight before [3] == 0
#guard Delta.weight after [1] == 1 && Delta.weight after [2] == 1 &&
  Delta.weight after [3] == 0
#guard Delta.sameWeights before after
#guard Delta.sameWeights (Delta.compact before) (Delta.compact after)
#guard Delta.sameWeights ((d1 ++ d) ++ (d2 ++ Delta.neg d) ++ d) after

#guard Delta.weight ((d1 ++ d1) ++ (d2 ++ Delta.neg d)) [1] == 2
#guard Delta.weight ((d1 ++ d) ++ (d2 ++ Delta.neg d)) [1] == 1
#guard Delta.weight ((d1 ++ d) ++ (d2 ++ Delta.neg d)) [2] == 1
#guard Delta.weight ((d1 ++ d) ++ (d2 ++ Delta.neg d)) [3] == 0
#guard Delta.weight (Delta.compact ((d1 ++ d) ++ (d2 ++ Delta.neg d))) [3] == 0

private def committed : Commit :=
  { base := Snapshot.ofTable [[1], [2], [.null], [.null]],
    batches := [⟨1, d⟩, ⟨2, Delta.neg d⟩] }

#guard committed.changes == [] && committed.fresh.length == 2
#guard committed.current.toTable.Perm committed.base.toTable
#guard committed.mode [] == .append
#guard committed.sink [] == committed.base.toTable ++ []

private def replay : Commit :=
  { base := Snapshot.ofTable [[1]],
    delivery := .atLeastOnce,
    batches := [⟨1, d⟩, ⟨1, Delta.neg d⟩, ⟨2, d2⟩] }

#guard replay.fresh == [d, d2]
#guard Delta.sameWeights replay.changes (Delta.compact (d ++ d2))
#guard replay.mode [] == .append

private def pairOnly : Commit :=
  { base := Snapshot.ofTable [[1]], batches := [⟨1, d⟩, ⟨2, Delta.neg d⟩] }

#guard pairOnly.changes == [] && Delta.sameWeights pairOnly.changes []

private def emptyCommit : Commit := { base := Snapshot.empty, batches := [] }
#guard emptyCommit.changes == [] && emptyCommit.current.toTable == [] &&
  emptyCommit.sink [] == []

private def filtered (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨[.scan "items"], [0]⟩, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["stream.signed-union-cancel"] }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    Delta.Equiv before after ∧
    Delta.sameWeights before after = true ∧
    Delta.sameWeights (Delta.compact before) (Delta.compact after) = true ∧
    Delta.sameWeights (Delta.append before d) after = true ∧
    Delta.weight before [3] = 0 ∧
    Delta.weight after [3] = 0 := by
  decide

def evidence : Evidence :=
  ⟨"stream.signed-union-cancel", ``Delta.compact, ``sound, ``Optimizer.optimize, ``regression,
   "Signed union cancellation over paired positive and negative change batches, shared snapshots, NULLs, duplicates and empty input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamSignedUnionCancel
