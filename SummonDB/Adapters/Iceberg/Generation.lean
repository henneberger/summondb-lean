import Std.Data.HashMap
import Std.Data.HashSet

/-!
Maintenance of immutable, independently mergeable contributions. One inventory
per producer. The reader must enumerate *every* live data file under one pin,
including files with zero qualifying rows. A failed listing is never #[].
-/
namespace SummonDB.Adapters.Iceberg.Generation

/-- The file is a whole data-file occurrence. The producer identifies exact
bound semantics, including filters, measure types, parameter values and scope.
Visibility is an exact canonical witness from the reader. Use none when the
reader cannot establish an immutable identity or complete delete applicability. -/
structure FileKey where
  tableUUID : String
  file : String
  producer : String
  visibility : Option String := none
  deriving Repr, DecidableEq

/-- Variable-length fields are framed to avoid delimiter and prefix collisions. -/
def frame (parts : List String) : String :=
  parts.foldl (fun out s => out ++ toString s.utf8ByteSize ++ ":" ++ s) ""

/-- Each delete token must encode content identity, kind, sequence, equality
field IDs and any deletion-vector offset and length. The dependency vector
covers all other sources read by the producer. Data identity includes any
row-ID defaults, sequence numbers and file ranges that influence evaluation. -/
structure Visibility where
  formatVersion : Nat
  dataIdentity : String
  schemaMapping : String
  partitionSpecAndTuple : String
  applicableDeletes : Array String
  dependencyPins : Array String
  policy : String
  deriving Repr

def Visibility.encode (v : Visibility) : String :=
  frame ["v1", toString v.formatVersion, v.dataIdentity, v.schemaMapping,
    v.partitionSpecAndTuple, frame v.applicableDeletes.toList,
    frame v.dependencyPins.toList, v.policy]

def reusable (a b : FileKey) : Bool :=
  a.visibility.isSome && decide (a = b)

theorem reusable_sound {a b : FileKey} (h : reusable a b) :
    a = b ∧ a.visibility.isSome := by
  simp [reusable, and_comm] at h
  exact h

private def indexFiles (files : Array FileKey) :
    Except String (Std.HashMap (String × String) Nat) := do
  let mut index := {}
  for i in [:files.size] do
    let some k := files[i]? | throw "invalid index"
    if k.tableUUID.isEmpty || k.file.isEmpty || k.producer.isEmpty || k.visibility == some "" then
      throw "missing Iceberg identity"
    let id := (k.tableUUID, k.file)
    if index.contains id then throw s!"duplicate Iceberg file {k.file}"
    index := index.insert id i
  return index

private def source (published : Array FileKey) (index : Std.HashMap (String × String) Nat)
    (k : FileKey) : Option Nat :=
  match index[(k.tableUUID, k.file)]? with
  | none => none
  | some i =>
    match published[i]? with
    | none => none
    | some a => if reusable a k then some i else none

private theorem source_sound {p : Array FileKey} {idx : Std.HashMap (String × String) Nat}
    {k : FileKey} {j : Nat} (h : source p idx k = some j) :
    p[j]? = some k ∧ k.visibility.isSome := by
  unfold source at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · rename_i hread hsafe
        obtain ⟨rfl, hv⟩ := reusable_sound hsafe
        cases h
        exact ⟨hread, hv⟩
      · contradiction

/-- In target order, an old slot to transfer or none for a rebuild. A removed
file contributes nothing. Hashing locates a candidate, equality licenses reuse. -/
def reconcile (published target : Array FileKey) : Except String (Array (Option Nat)) :=
  match indexFiles published with
  | .error msg => .error msg
  | .ok index =>
    match indexFiles target with
    | .error msg => .error msg
    | .ok _ => .ok (target.map (source published index))

/-- Every target has one decision. Every transfer identifies an equal published
key carrying reader evidence. Independent of the hash table implementation. -/
theorem reconcile_sound {p t : Array FileKey} {plan : Array (Option Nat)}
    (h : reconcile p t = .ok plan) :
    plan.size = t.size ∧ ∀ i j : Nat, plan[i]? = some (some j) →
      ∃ k : FileKey, t[i]? = some k ∧ p[j]? = some k ∧ k.visibility.isSome := by
  unfold reconcile at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      refine ⟨Array.size_map, ?_⟩
      intro i j hij
      rw [Array.getElem?_map] at hij
      cases hi : t[i]? with
      | none => simp [hi] at hij
      | some k =>
        simp only [hi, Option.map, Option.some.injEq] at hij
        exact ⟨k, rfl, source_sound hij⟩

/-- The pin covers the full dependency vector, binding and producer. It is
required even for an empty inventory. File witnesses allow transfer between
different pins. A leader may serve a pin directly without such transfers. -/
structure Inventory where
  pin : String
  files : Array FileKey
  deriving Repr, DecidableEq

/-- Immutable payloads. Zero rows is a valid completed contribution. -/
structure Contribution (α : Type) where
  key : FileKey
  value : α
  bytes : Nat
  deriving Repr

structure Snapshot (α : Type) where
  inventory : Inventory
  parts : Array (Contribution α)
  leases : Std.HashSet Nat := {}
  deriving Repr

/-- The staging token prevents replay after cancellation, supersession or
publication. The owner serializes all transitions including the final pin check. -/
structure Job where
  token : Nat
  inventory : Inventory
  sources : Array (Option Nat)
  reservation : Nat
  deriving Repr

structure Cache (α : Type) where
  limit : Nat
  next : Nat := 0
  head : Option (Snapshot α) := none
  retired : List (Snapshot α) := []
  pending : Option Job := none
  lastRead : Nat := 0
  deriving Repr

namespace Cache
variable {α : Type}

private def charge (s : Snapshot α) : Nat :=
  s.parts.foldl (fun n p => n + p.bytes) 0

/-- Conservative during lease overlap. Shared buffers can be counted twice. -/
def retained (c : Cache α) : Nat :=
  c.retired.foldl (fun n s => n + charge s) ((c.head.map charge).getD 0)

/-- Unknown head, outstanding work and no published head all imply non-idle. -/
def caughtUp (c : Cache α) (observed : Option String) : Bool :=
  c.pending.isNone && observed.isSome && c.head.map (·.inventory.pin) == observed

/-- Reserve an upper bound for new payloads and scratch before running the
builder. A worker must honor this reservation and drain before cancellation. -/
def beginRefresh (c : Cache α) (target : Inventory) (reserve : Nat) :
    Except String (Cache α × Job) := do
  if c.pending.isSome then throw "outstanding refresh"
  if target.pin.isEmpty then throw "unknown pin"
  if c.retained + reserve > c.limit then throw "refresh budget exceeded"
  let old := (c.head.map (·.inventory.files)).getD #[]
  let sources ← reconcile old target.files
  let job := { token := c.next, inventory := target, sources, reservation := reserve : Job }
  return ({ c with next := c.next + 1, pending := some job }, job)

def cancel (c : Cache α) (token : Nat) : Cache α :=
  if c.pending.map (·.token) == some token then { c with pending := none } else c

/-- Supply exactly the rebuilt parts in target order. No partial result
escapes. On failure the owner can retry or drain and cancel the pending job. -/
def publish (c : Cache α) (token : Nat) (observed : Option String)
    (rebuilt : Array (Contribution α)) : Except String (Cache α) := do
  let some job := c.pending | throw "no refresh"
  if token != job.token || observed != some job.inventory.pin then throw "stale refresh"
  let old := (c.head.map (·.parts)).getD #[]
  let mut n := 0
  let mut bytes := 0
  let mut parts := #[]
  for i in [:job.inventory.files.size] do
    let some key := job.inventory.files[i]? | throw "missing target"
    let some src := job.sources[i]? | throw "missing decision"
    match src with
    | some j =>
      let some part := old[j]? | throw "missing old part"
      if !reusable part.key key then throw "invalid transfer"
      parts := parts.push part
    | none =>
      let some part := rebuilt[n]? | throw "incomplete build"
      if part.key != key then throw "incorrect build identity"
      bytes := bytes + part.bytes
      n := n + 1
      parts := parts.push part
  if n != rebuilt.size || bytes > job.reservation then throw "unexpected build output"
  let retired := match c.head with
    | some h => if h.leases.isEmpty then c.retired else h :: c.retired
    | none => c.retired
  let next := { c with pending := none, head := some { inventory := job.inventory, parts }, retired }
  if next.retained > c.limit then throw "lease overlap exceeds budget"
  return next

/-- A reader must present its own bound pin. The lease token is single-use. -/
def acquire (c : Cache α) (pin : String) (epoch : Nat) :
    Option (Cache α × Nat × Array (Contribution α)) := do
  let h ← c.head
  guard (h.inventory.pin == pin)
  let head := some { h with leases := h.leases.insert c.next }
  return ({ c with head, next := c.next + 1, lastRead := max epoch c.lastRead }, c.next, h.parts)

def release (c : Cache α) (lease : Nat) : Cache α :=
  let drop := fun (s : Snapshot α) => { s with leases := s.leases.erase lease }
  { c with head := c.head.map drop
           retired := (c.retired.map drop).filter (fun h => !h.leases.isEmpty) }

/-- Coldness is measured in foreground read epochs, independent of freshness. -/
def evictCold (c : Cache α) (epoch ttl : Nat) : Cache α :=
  if c.pending.isNone && c.head.any (·.leases.isEmpty) && epoch >= c.lastRead + ttl then
    { c with head := none }
  else c

end Cache
end SummonDB.Adapters.Iceberg.Generation
