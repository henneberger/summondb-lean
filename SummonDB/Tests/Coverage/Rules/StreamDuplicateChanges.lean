import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamDuplicateChanges
open DAG SummonDB.Stream Verification

private def sources : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.scan "items"], [0]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled := [] }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create explorationRules).get (by decide) }

private def delivery := Delivery.atLeastOnce

private def base : Snapshot :=
  Snapshot.ofTable [[1], [2], [2]]

private def replay : Commit :=
  { base, delivery,
    batches := [⟨1, Delta.insert [3]⟩, ⟨1, Delta.insert [3]⟩, ⟨2, Delta.insert [4]⟩] }

private def mixed : Commit :=
  { base, delivery,
    batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.delete [3]⟩, ⟨3, Delta.insert [5]⟩] }

private def noReplay : Commit :=
  { base, delivery,
    batches := [⟨1, Delta.upsert [2] [7]⟩, ⟨2, Delta.upsert [1] [2]⟩] }

private def emptyCommit : Commit := { base, delivery, batches := [] }

private def onlyOne (c : Commit) : Commit :=
  { base, delivery, batches := [⟨9, Delta.insert [8]⟩, ⟨9, Delta.insert [8]⟩] }

private def flattened (c : Commit) : Delta := c.fresh.flatten

theorem production_delivery :
    ∂(Commit.fresh replay) ∧
    replay.allowDuplicate := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

end SummonDB.Tests.Coverage.StreamDuplicateChanges
