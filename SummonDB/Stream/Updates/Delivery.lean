import SummonDB.Stream.Updates.Snapshot

namespace SummonDB.Stream

/-! ## Delivery Guarantees, Batches, and Replay Boundaries -/

/-- Declared stream delivery guarantee. Never assume exactly-once unconditionally. -/
inductive Delivery where
  | atMostOnce
  | atLeastOnce
  | exactlyOnce
  deriving Repr, DecidableEq, Hashable

/-- A committed delta tagged with a logical batch identifier. -/
structure Batch where
  id : Nat
  delta : Delta
  deriving Repr, DecidableEq, Hashable

/-- Committed boundary state pairing a snapshot with the set of applied batch IDs. -/
structure Boundary where
  snapshot : Snapshot
  committed : List Nat := []
  deriving Repr, DecidableEq, Hashable

namespace Boundary

def empty : Boundary := ⟨Snapshot.empty, []⟩

def ofTable (t : Table) : Boundary := ⟨Snapshot.ofTable t, []⟩

/-- Boundary state invariant: snapshot is valid and committed batch IDs have no duplicates. -/
def Valid (st : Boundary) : Prop :=
  st.snapshot.Valid ∧ st.committed.Nodup

/-- Unconditional batch application (sound only when duplicates are ruled out externally). -/
def applyRaw (st : Boundary) (b : Batch) : Boundary :=
  ⟨st.snapshot.apply b.delta, b.id :: st.committed⟩

/-- Deduplicated batch application safe under at-least-once replay of already-committed IDs. -/
def applyDedup (st : Boundary) (b : Batch) : Boundary :=
  if st.committed.contains b.id then st
  else ⟨st.snapshot.apply b.delta, b.id :: st.committed⟩

/-- Dispatch batch application according to declared delivery semantics. -/
def applyFor (mode : Delivery) (st : Boundary) (b : Batch) : Boundary :=
  match mode with
  | .exactlyOnce | .atMostOnce => st.applyRaw b
  | .atLeastOnce => st.applyDedup b

def applyDedupList (st : Boundary) (bs : List Batch) : Boundary :=
  bs.foldl applyDedup st

def applyRawList (st : Boundary) (bs : List Batch) : Boundary :=
  bs.foldl applyRaw st

theorem valid_empty : empty.Valid :=
  ⟨Snapshot.valid_empty, List.nodup_nil⟩

theorem valid_ofTable (t : Table) : (ofTable t).Valid :=
  ⟨Snapshot.valid_ofTable t, List.nodup_nil⟩

theorem applyDedup_mem {st : Boundary} {b : Batch} (h : b.id ∈ st.committed) :
    st.applyDedup b = st := by
  have hc : st.committed.contains b.id = true := List.contains_iff_mem.mpr h
  unfold applyDedup
  rw [hc]
  rfl

theorem applyDedup_fresh {st : Boundary} {b : Batch} (h : b.id ∉ st.committed) :
    st.applyDedup b = ⟨st.snapshot.apply b.delta, b.id :: st.committed⟩ := by
  have hc : st.committed.contains b.id = false := by
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    exact h
  unfold applyDedup
  rw [hc]
  rfl

/-- Replay idempotence under at-least-once delivery with batch-ID tracking. -/
theorem applyDedup_replay (st : Boundary) (b : Batch) :
    (st.applyDedup b).applyDedup b = st.applyDedup b := by
  by_cases h : b.id ∈ st.committed
  · rw [applyDedup_mem h, applyDedup_mem h]
  · rw [applyDedup_fresh h]
    exact applyDedup_mem (List.mem_cons_self ..)

theorem applyDedup_valid {st : Boundary} {b : Batch}
    (hst : st.Valid) (happ : b.id ∉ st.committed → b.delta.Applicable st.snapshot) :
    (st.applyDedup b).Valid := by
  by_cases h : b.id ∈ st.committed
  · rw [applyDedup_mem h]
    exact hst
  · rw [applyDedup_fresh h]
    exact ⟨Snapshot.apply_valid (happ h), List.nodup_cons.mpr ⟨h, hst.2⟩⟩

/-- When a batch ID is fresh (e.g., under exactly-once delivery), deduplicated and raw
application agree on the resulting snapshot. -/
theorem applyDedup_eq_applyRaw_of_fresh {st : Boundary} {b : Batch} (h : b.id ∉ st.committed) :
    (st.applyDedup b).snapshot = (st.applyRaw b).snapshot := by
  rw [applyDedup_fresh h]
  rfl

theorem applyDedupList_nil (st : Boundary) : st.applyDedupList [] = st := rfl

theorem applyDedupList_cons (st : Boundary) (b : Batch) (bs : List Batch) :
    st.applyDedupList (b :: bs) = (st.applyDedup b).applyDedupList bs := rfl

theorem applyDedupList_append (st : Boundary) (bs₁ bs₂ : List Batch) :
    st.applyDedupList (bs₁ ++ bs₂) = (st.applyDedupList bs₁).applyDedupList bs₂ :=
  List.foldl_append

theorem applyDedup_committed_subset {st : Boundary} {b : Batch} {id : Nat}
    (h : id ∈ st.committed) : id ∈ (st.applyDedup b).committed := by
  by_cases hb : b.id ∈ st.committed
  · rwa [applyDedup_mem hb]
  · rw [applyDedup_fresh hb]
    exact List.mem_cons_of_mem b.id h

theorem applyDedupList_committed_subset {st : Boundary} {bs : List Batch} {id : Nat}
    (h : id ∈ st.committed) : id ∈ (st.applyDedupList bs).committed := by
  induction bs generalizing st with
  | nil => exact h
  | cons b rest ih => exact ih (applyDedup_committed_subset h)

/-- Replaying a batch later in a stream after it has already been committed is a no-op. -/
theorem applyDedupList_replay_later (st : Boundary) (b : Batch) (between : List Batch) :
    ((st.applyDedup b).applyDedupList between).applyDedup b =
      (st.applyDedup b).applyDedupList between := by
  have hb : b.id ∈ (st.applyDedup b).committed := by
    by_cases h : b.id ∈ st.committed
    · rwa [applyDedup_mem h]
    · rw [applyDedup_fresh h]
      exact List.mem_cons_self ..
  exact applyDedup_mem (applyDedupList_committed_subset hb)

/-- Counterexample against unconditional exactly-once claims: replaying a non-zero batch via
`applyRaw` double-counts the inserted row. -/
theorem applyRaw_replay_not_idempotent :
    ∃ (st : Boundary) (b : Batch),
      ¬ ((st.applyRaw b).applyRaw b).snapshot.Equiv (st.applyRaw b).snapshot := by
  refine ⟨Boundary.empty, ⟨1, Delta.insert [1]⟩, ?_⟩
  intro h
  have hr := h [1]
  simp [Boundary.empty, applyRaw, Snapshot.weight_apply, Delta.weight_insert] at hr

end Boundary

end SummonDB.Stream
