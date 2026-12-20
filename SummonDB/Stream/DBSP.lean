import SummonDB.Stream.DBSP.Trace

namespace SummonDB.Stream.DBSP
open DAG

structure Batch where
  id : Nat
  changes : DBDelta
  offsets : String → Nat
  watermark : Nat

def sources (m : MultiRoot) : List String :=
  (m.graph.filterMap fun | .scan name => some name | _ => none).eraseDups

structure Receipt where
  id : Nat
  watermark : Nat
  inputs : List (String × Nat × Delta)
  deriving DecidableEq

def receipt (m : MultiRoot) (b : Batch) : Receipt :=
  ⟨b.id, b.watermark, (sources m).map fun k => (k, b.offsets k, b.changes k)⟩

structure Frontier where
  offsets : String → Nat := fun _ => 0
  watermark : Nat := 0
  history : List Receipt := []
  origin : List (String × Table) := []

def Frontier.committed (f : Frontier) := f.history.map Receipt.id

structure Checkpoint where
  state : State
  frontier : Frontier := {}

def commit (m : MultiRoot) (c : Checkpoint) (b : Batch) : Checkpoint :=
  if b.id ∈ c.frontier.committed then c else
    ⟨step m c.state b.changes, ⟨b.offsets, b.watermark, receipt m b :: c.frontier.history, c.frontier.origin⟩⟩

def replay (m : MultiRoot) (c : Checkpoint) (bs : List Batch) := bs.foldl (commit m) c

theorem restore (m : MultiRoot) (c : Checkpoint) (xs ys : List Batch) :
    replay m (replay m c xs) ys = replay m c (xs ++ ys) := by
  simp [replay]

theorem retry (m : MultiRoot) (c : Checkpoint) (b : Batch) (bs : List Batch)
    (h : b.id ∈ c.frontier.committed) :
    commit m (replay m c bs) b = replay m c bs := by
  induction bs generalizing c with
  | nil => simp [replay, commit, h]
  | cons a bs ih =>
    apply ih (commit m c a)
    unfold commit
    split <;> simp [Frontier.committed, receipt, show b.id ∈ c.frontier.history.map Receipt.id from h]

def accepted : List Nat → List Batch → List DBDelta
  | _, [] => []
  | ids, b :: bs =>
    if b.id ∈ ids then accepted ids bs else b.changes :: accepted (b.id :: ids) bs

theorem replay_state (m : MultiRoot) (c : Checkpoint) (bs : List Batch) :
    (replay m c bs).state = run m c.state (accepted c.frontier.committed bs) := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    change (replay m (commit m c b) bs).state = _
    rw [ih, accepted]
    unfold commit
    split <;> rfl

/-- Stable batch IDs, complete ordered delivery of fresh batches, and a consistent starting cut. -/
theorem recovered {m : MultiRoot} {c : Checkpoint} (hc : Sound m c.state) (bs : List Batch)
    (hv : ValidFrom c.state.input (accepted c.frontier.committed bs)) :
    let next := (replay m c bs).state
    Sound m next ∧ roots m next = m.eval next.db ∧
    ∀ i, net (read c.state.ports i).current.entries +
      net (emitted m i c.state (accepted c.frontier.committed bs)) =
      net (Delta.ofTable (read (tables next.db m.graph) i)) := by
  rw [replay_state]
  obtain ⟨hs, hi⟩ := prefix_sound hc _ hv
  refine ⟨hs, roots_exact hs, fun i => ?_⟩
  rw [hi, net_eq]
  intro r
  rw [Delta.weight_ofTable]
  exact (hs.2 i).fits r

/-- Restrict function-valued inputs to the finite source domain checked below. -/
def restrictBatch (m : MultiRoot) (b : Batch) : Batch :=
  { b with changes := fun k => if k ∈ sources m then b.changes k else [] }

def accepts (m : MultiRoot) (c : Checkpoint) (b : Batch) : Bool :=
  if b.id ∈ c.frontier.committed then c.frontier.history.contains (receipt m b)
  else b.id == c.frontier.history.length + 1 && c.frontier.watermark ≤ b.watermark &&
    (sources m).all fun k =>
      c.frontier.offsets k ≤ b.offsets k &&
      ((b.changes k).isEmpty || c.frontier.offsets k < b.offsets k) &&
      (b.changes k).applicableBool (c.state.input k)

def checkedReplay (m : MultiRoot) : Checkpoint → List Batch → Option Checkpoint
  | c, [] => some c
  | c, b :: bs =>
    if accepts m c b then checkedReplay m (commit m c (restrictBatch m b)) bs else none

theorem checkedReplay_sound {m : MultiRoot} {c next : Checkpoint} {bs : List Batch}
    (hc : Sound m c.state) (ok : checkedReplay m c bs = some next) :
    Sound m next.state ∧ next = replay m c (bs.map (restrictBatch m)) := by
  induction bs generalizing c with
  | nil =>
    simp [checkedReplay] at ok
    subst next
    exact ⟨hc, rfl⟩
  | cons b bs ih =>
    rw [checkedReplay] at ok
    split at ok
    · rename_i ha
      apply ih _ ok
      unfold commit
      split
      · exact hc
      · rename_i fresh
        change b.id ∉ c.frontier.committed at fresh
        simp only [accepts, if_neg fresh, Bool.and_eq_true, List.all_eq_true] at ha
        apply step_sound hc
        intro k
        by_cases hk : k ∈ sources m
        · simp only [restrictBatch, if_pos hk]
          exact (Snapshot.applicableBool_iff _ _).mp (ha.2 k hk).2
        · simp only [restrictBatch, if_neg hk]
          intro r
          simpa using (hc.1.1 k).2 r
    · contradiction

structure Version where
  plan : MultiRoot
  frontier : Frontier
  rows : List Table

def version (m : MultiRoot) (c : Checkpoint) : Version := ⟨m, c.frontier, roots m c.state⟩

inductive Write where
  | interrupted | lostAck | acknowledged
  deriving DecidableEq

def Version.extendsHistory (candidate old : Version) : Bool :=
  candidate.plan == old.plan && candidate.frontier.origin == old.frontier.origin &&
    old.frontier.history.isSuffixOf candidate.frontier.history &&
    old.frontier.watermark ≤ candidate.frontier.watermark &&
    (sources old.plan).all fun k => old.frontier.offsets k ≤ candidate.frontier.offsets k

theorem checkedReplay_frontier {m : MultiRoot} {c next : Checkpoint} {bs : List Batch}
    (ok : checkedReplay m c bs = some next) :
    (version m next).extendsHistory (version m c) := by
  simp only [Version.extendsHistory, version, Bool.and_eq_true, beq_iff_eq,
    List.isSuffixOf_iff_suffix, decide_eq_true_eq, List.all_eq_true]
  induction bs generalizing c with
  | nil =>
    simp [checkedReplay] at ok
    subst next
    exact ⟨⟨⟨⟨trivial, rfl⟩, List.suffix_refl _⟩, le_rfl⟩, fun _ _ => le_rfl⟩
  | cons b bs ih =>
    rw [checkedReplay] at ok
    split at ok
    · rename_i ha
      unfold commit at ok
      split at ok
      · exact ih ok
      · rename_i fresh
        change b.id ∉ c.frontier.committed at fresh
        simp only [accepts, if_neg fresh, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at ha
        obtain ⟨⟨⟨h, tail⟩, hw⟩, ho⟩ := ih ok
        exact ⟨⟨⟨h, (List.suffix_cons _ _).trans tail⟩, le_trans ha.1.2 hw⟩,
          fun k hk => le_trans (ha.2 k hk).1.1 (ho k hk)⟩
    · contradiction

/-- One atomic swap, with capacity measured in rows across all roots. -/
def publish (capacity : Nat) (w : Write) (old candidate : Version) : Version :=
  if w != .interrupted && candidate.rows.flatten.length ≤ capacity &&
      candidate.extendsHistory old &&
      old.frontier.committed.length < candidate.frontier.committed.length
  then candidate else old

theorem atomic {m : MultiRoot} {c : Checkpoint} (hc : Sound m c.state)
    (capacity : Nat) (w : Write) (old : Version) :
    publish capacity w old (version m c) = old ∨
    publish capacity w old (version m c) =
      ⟨m, c.frontier, m.eval c.state.db⟩ := by
  unfold publish
  split
  · exact Or.inr (congrArg (Version.mk m c.frontier) (roots_exact hc))
  · exact Or.inl rfl

theorem stale (capacity : Nat) (w : Write) (old candidate : Version)
    (h : candidate.frontier.committed.length ≤ old.frontier.committed.length) :
    publish capacity w old candidate = old := by
  simp [publish, Nat.not_lt.mpr h]

theorem lost_ack (capacity : Nat) (old next : Version)
    (fits : next.rows.flatten.length ≤ capacity)
    (extendsLog : next.extendsHistory old)
    (newer : old.frontier.committed.length < next.frontier.committed.length) :
    publish capacity .acknowledged (publish capacity .lostAck old next) next = next := by
  simp at fits
  simp [publish, fits, newer, extendsLog]

/-- Versions come from one ordered log. An acknowledged write after recovery publishes
all roots at the recovered frontier when there is room and the sink is behind. -/
theorem publish_recovered {m : MultiRoot} {c : Checkpoint} (hc : Sound m c.state)
    (bs : List Batch) (hv : ValidFrom c.state.input (accepted c.frontier.committed bs))
    (old : Version) (capacity : Nat)
    (fits : (roots m (replay m c bs).state).flatten.length ≤ capacity)
    (extendsLog : (version m (replay m c bs)).extendsHistory old)
    (newer : old.frontier.committed.length < (replay m c bs).frontier.committed.length) :
    publish capacity .acknowledged old (version m (replay m c bs)) =
      ⟨m, (replay m c bs).frontier, m.eval (replay m c bs).state.db⟩ := by
  unfold publish
  unfold version at extendsLog
  rw [if_pos (by simp only [extendsLog, version, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true,
    decide_eq_true_eq, Bool.and_eq_true, fits, newer, and_self])]
  exact congrArg (Version.mk m _) (recovered hc bs hv).2.1

end SummonDB.Stream.DBSP
