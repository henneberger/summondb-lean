import Lean.Data.Json
import SummonDB.Adapters.Iceberg.Generation

/-!
Validation at the benchmark's publication boundary. The executor re-observes
the pin, verifies file checksums and measures the complete packed output of
each producer. The file witness is an unambiguous encoding of table UUID,
bound producer semantics and reader visibility. The owner serializes this
check and the atomic manifest replacement.
-/
namespace SummonDB.Portfolio.Publish
open Lean SummonDB.Adapters.Iceberg.Generation

private structure Item where
  id : String
  old : Array (String × String)
  target : Array (String × String)
  sources : Array (Option Nat)
  bytes : Nat
  checksum : String
  deriving FromJson

private structure Request where
  budget : Nat
  items : Array Item
  observed : String
  pin : String
  deriving FromJson

-- Use a single logical file namespace per packed item so that aliases
-- with the same name and different witnesses are rejected as duplicates.
private def keys (id : String) (xs : Array (String × String)) : Array FileKey :=
  xs.map fun (file, witness) => ⟨id, file, id, some witness⟩

/-- Transfer a coverage ledger, including entries for empty contributions.
Payload bytes are charged once per packed producer by validate. -/
private def validateItem (item : Item) (pin observed : String) : Except String Unit := do
  if item.checksum.isEmpty then throw "missing checksum"
  let old := keys item.id item.old
  let target := keys item.id item.target
  let part := fun k => Contribution.mk k () 0
  let cache : Cache Unit := {
    limit := 0
    head := some { inventory := ⟨"previous", old⟩, parts := old.map part } }
  let (pending, job) ← cache.beginRefresh ⟨pin, target⟩ 0
  unless job.sources == item.sources do throw "incorrect transfer plan"
  let mut rebuilt := #[]
  for key in target, src in item.sources do
    if src.isNone then rebuilt := rebuilt.push (part key)
  let next ← pending.publish job.token (some observed) rebuilt
  unless next.caughtUp (some observed) do throw "incomplete publication"

/-- Return the exact aggregate size of the new manifest's producer files. -/
def validate (j : Lean.Json) : Except String Nat := do
  let req : Request ← fromJson? j
  if req.pin.isEmpty || req.pin != req.observed then throw "stale publication pin"
  let mut ids : Std.HashSet String := {}
  let mut total := 0
  for item in req.items do
    if item.id.isEmpty || ids.contains item.id then throw "missing or duplicate producer id"
    ids := ids.insert item.id
    total := total + item.bytes
    if total > req.budget then throw "publication exceeds byte budget"
    match validateItem item req.pin req.observed with
    | .ok () => pure ()
    | .error e => throw s!"{item.id}: {e}"
  return total

private def sample := json% {
  "id": "q", "old": [["a", "key"]], "target": [["b", "other"], ["a", "key"]],
  "sources": [null, 0], "bytes": 80, "checksum": "abc"
}

private def accepts (items : Array Json) (observed : String := "p") : Option Nat :=
  (validate (Json.mkObj [("items", toJson items), ("budget", toJson 80),
    ("pin", toJson "p"), ("observed", toJson observed)])).toOption

#guard accepts #[sample] == some 80
#guard accepts #[sample] "other" == none
#guard accepts #[sample, sample.setObjVal! "bytes" (toJson 0)] == none
#guard accepts #[sample, sample.setObjVal! "id" (toJson "r")] == none
#guard accepts #[sample.setObjVal! "sources" (json% [null])] == none
#guard accepts #[sample.setObjVal! "sources" (json% [0, null])] == none
#guard accepts #[sample.setObjVal! "old" (json% [["a","different"]])] == none
#guard accepts #[sample.setObjVal! "target" (json% [["a","other"],["a","key"]])] == none

end SummonDB.Portfolio.Publish
