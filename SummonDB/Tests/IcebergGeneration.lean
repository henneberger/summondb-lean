import SummonDB.Adapters.Iceberg.Generation
import SummonDB.Optimizer.Evidence

namespace SummonDB.Tests.IcebergGeneration
open SummonDB.Adapters.Iceberg.Generation

private def binding : SnapshotBinding := { tableUuid := "id", snapshotId := 1 }
#guard !(binding.matchesLive { binding with formatVersion := 2 })

private def visible : Visibility := {
  formatVersion := 3, dataIdentity := "seq:4", schemaMapping := "1->a",
  partitionSpecAndTuple := "day:1", applicableDeletes := #["dv:1:0:100"],
  dependencyPins := #["dim:42"], policy := "user1" }

private def a : FileKey := ⟨"uuid", "a", "sum", some visible.encode⟩
private def b : FileKey := { a with file := "b" }
private def unknown : FileKey := { a with visibility := none }
private def changed (v : Visibility) := { a with visibility := some v.encode }

private def rejects {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

#guard rejects (reconcile #[a,a] #[a])
#guard rejects (reconcile #[a] #[a,a])
#guard !reusable unknown unknown
#guard !reusable a { a with tableUUID := "other" }
#guard !reusable a { a with producer := "sum2" }
#guard !reusable a (changed { visible with applicableDeletes := #["dv:1:100:100"] })
#guard !reusable a (changed { visible with dependencyPins := #["dim:43"] })
#guard !reusable a (changed { visible with schemaMapping := "2->a" })
#guard !reusable a (changed { visible with partitionSpecAndTuple := "month:1" })
#guard !reusable a (changed { visible with dataIdentity := "seq:5" })
#guard !reusable a (changed { visible with policy := "user2" })
#guard frame ["a","bc"] != frame ["ab","c"]

private def check (p : Bool) (msg : String) : Except String Unit :=
  if p then .ok () else .error msg

private def trace : Except String Unit := do
  let empty : Cache Nat := { limit := 30 }
  let one : Inventory := ⟨"one", #[a]⟩
  let two : Inventory := ⟨"two", #[b,a]⟩
  let first : Contribution Nat := ⟨a, 12, 10⟩
  let zero : Contribution Nat := ⟨b, 0, 10⟩
  let (staging, job) ← empty.beginRefresh one 10
  check (rejects (staging.publish job.token none #[first])) "missing observation"
  check (rejects (staging.publish job.token (some "two") #[first])) "stale observation"
  check (rejects (staging.publish job.token (some "one") #[])) "incomplete"
  check (rejects (staging.publish job.token (some "one") #[zero])) "wrong identity"
  let (restart, next) ← (staging.cancel job.token).beginRefresh one 10
  check (rejects (restart.publish job.token (some "one") #[first])) "late completion"
  let live ← restart.publish next.token (some "one") #[first]
  check (live.caughtUp (some "one") && !live.caughtUp none) "freshness"
  check (rejects (live.publish next.token (some "one") #[first])) "replay"
  check (rejects (live.beginRefresh two 21)) "budget"
  let some (leased, lease, _) := live.acquire "one" 7 | throw "lease"
  check ((leased.evictCold 15 2).retained == 10) "leased eviction"
  let (refresh, append) ← leased.beginRefresh two 10
  check (!refresh.caughtUp (some "one") && append.sources == #[none,some 0]) "append"
  let updated ← refresh.publish append.token (some "two") #[zero]
  check (updated.retained == 30 && (updated.acquire "one" 8).isNone) "retired"
  let some (_, _, parts) := updated.acquire "two" 8 | throw "new lease"
  check (parts.map (·.value) == #[0,12]) "empty contribution"
  let freed := (updated.release lease).release lease
  check (freed.retained == 20) "release"
  let (back, rollback) ← freed.beginRefresh one 0
  check (rollback.sources == #[some 1]) "rollback"
  let prior ← back.publish rollback.token (some "one") #[]
  check (prior.retained == 10 && (prior.evictCold 8 2).retained == 10) "coldness"
  check ((prior.evictCold 9 2).retained == 0) "idle eviction"
  let (removed, wipe) ← prior.beginRefresh ⟨"empty", #[]⟩ 0
  let noFiles ← removed.publish wipe.token (some "empty") #[]
  check (noFiles.retained == 0 && noFiles.caughtUp (some "empty")) "empty snapshot"

#guard !rejects trace
end SummonDB.Tests.IcebergGeneration
