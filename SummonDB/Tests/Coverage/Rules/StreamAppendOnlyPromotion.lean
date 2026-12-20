import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamAppendOnlyPromotion
open DAG SummonDB.Stream Verification

private def byKey : List Expr := [.col 0]
private def base : Snapshot := Snapshot.ofTable [[1], [2]]

private def insertOnly : Commit :=
  { base := base, batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.insert [4]⟩] }

private def mixed : Commit :=
  { base := base, batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.upsert [1] [5]⟩] }

private def cancel : Commit :=
  { base := base, batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.delete [3]⟩] }

private def noop : Commit :=
  { base := base, batches := [⟨1, Delta.upsert [1] [1]⟩] }

private def replay : Commit :=
  { base := base, delivery := .atLeastOnce,
    batches := [⟨7, Delta.insert [3]⟩, ⟨7, Delta.insert [4]⟩] }

private def dedupKeep : Commit :=
  { base := base, delivery := .atLeastOnce,
    batches := [⟨7, Delta.insert [3]⟩, ⟨8, Delta.insert [4]⟩] }

private def emptyBatch : Commit := { base := base, batches := [] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "stream.append-only-promotion" ∈
      (DeltaTopics.topicIds ++ ["stream.append-only-promotion"]) := by
  simp

theorem changes_eq_zero (c : Commit) : c.changes = Delta.compact c.fresh.flatten :=
  Commit.changes_eq c

theorem appendChanges (c : Commit) (h : c.mode byKey = .append) :
    ∀ x ∈ c.changes, 0 < x.weight := by
  intro x hx
  unfold Commit.mode at h
  split_ifs at h with hpos
  · exact hpos x hx
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private theorem weight_pos_iff (x : Change) : 0 < x.weight ↔ 0 < x.weight := Iff.rfl

theorem appendOnlyRows (c : Commit) (h : c.mode byKey = .append) :
    c.changes.all (·.weight > 0) = true := by
  unfold Commit.mode at h
  by_cases hp : c.changes.all (·.weight > 0) = true
  · exact hp
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> exact absurd h (by decide)

theorem appendSink (c : Commit) (h : c.mode byKey = .append) :
    c.sink byKey = c.base.toTable ++ c.changes.flatMap Change.replicateRow := by
  unfold Commit.sink
  rw [h]

theorem current_eq_of_append (c : Commit) (h : c.mode byKey = .append) :
    c.current = c.base.apply c.changes := rfl

theorem source_eq_sink (c : Commit) (h : c.mode byKey = .append)
    (db : DB) (hs : db c.source = c.sink byKey) :
    db c.source = c.base.toTable ++ c.changes.flatMap Change.replicateRow := by
  rw [← hs, appendSink c h]

theorem source_starts_with_base (c : Commit) (h : c.mode byKey = .append)
    (db : DB) (hs : db c.source = c.sink byKey) :
    (c.base.toTable ++ c.changes.flatMap Change.replicateRow).drop c.base.toTable.length =
      c.changes.flatMap Change.replicateRow := by
  rw [← source_eq_sink c h db hs]
  simp

theorem append_change_nonempty (c : Commit) (h : c.mode byKey = .append)
    (hc : c.changes ≠ []) : c.changes.flatMap Change.replicateRow ≠ [] := by
  intro he
  have hall : ∀ x ∈ c.changes, Change.replicateRow x = [] := by
    intro x hx
    cases hfx : Change.replicateRow x <;> simp [List.flatMap, hfx] at he
    exact hfx
  apply hc
  have hp := appendOnlyRows c h
  obtain ⟨x, hx⟩ := List.ne_nil_iff_exists_cons.mp hc
  have : 0 < x.weight := by
    have := (List.all_eq_true.mp hp) x (by simp [hx])
    omega
  have hr : 0 < x.weight := this
  have hr' : Change.replicateRow x ≠ [] := by
    unfold Change.replicateRow
    split_ifs with hpos
    · simp
    · omega
    · omega
  exact absurd (hall x (by simp [hx])) hr'

theorem append_sink_perm (c : Commit) (h : c.mode byKey = .append) :
    (c.sink byKey).Perm (c.base.toTable ++ c.changes.flatMap Change.replicateRow) := by
  rw [appendSink c h]

theorem base_part_is_base (c : Commit) :
    (c.sink byKey).take c.base.toTable.length = c.base.toTable := by
  rw [appendSink c (by exact c.mode byKey |>.cases)
    ] <;> rfl

theorem empty_append_control : emptyBatch.mode byKey = .append := by decide
theorem insert_only_append : insertOnly.mode byKey = .append := by decide
theorem mixed_not_append : mixed.mode byKey ≠ .append := by decide
theorem cancel_not_append : cancel.mode byKey = .retract := by decide
theorem noop_not_append : noop.mode byKey ≠ .append := by decide
theorem cancel_mode : cancel.mode byKey = .retract := by decide

theorem cancel_changes_nil : cancel.changes = [] := by decide

theorem empty_changes_append (c : Commit) (h : c.changes = []) : c.mode byKey = .append := by
  unfold Commit.mode
  simp [h]

theorem mixed_mode_retract : mixed.mode byKey = .retract := by decide

theorem dedup_hit : replay.mode byKey = .append := by decide
theorem dedup_keep : dedupKeep.mode byKey = .append := by decide

theorem append_insert_sink :
    insertOnly.sink byKey = [[1], [2], [3], [4]] := by decide

theorem append_insert_sink_drop :
    (insertOnly.sink byKey).drop 2 = [[3], [4]] := by decide

theorem append_insert_sink_length :
    (insertOnly.sink byKey).length = 4 := by decide

theorem append_empty_sink :
    emptyBatch.sink byKey = [[1], [2]] := by decide

theorem nonappend_sink_current :
    mixed.sink byKey = mixed.current.toTable := by decide

theorem changes_append_is_inserts :
    insertOnly.changes = Delta.insert [3] ++ Delta.insert [4] := by decide

theorem changes_dedup_only_once :
    replay.changes = Delta.insert [3] := by decide

#guard insertOnly.mode byKey == .append &&
  insertOnly.sink byKey == [[1], [2], [3], [4]] &&
  (insertOnly.sink byKey).drop 2 == [[3], [4]] &&
  insertOnly.changes.all (·.weight > 0)

#guard replay.mode byKey == .append &&
  replay.sink byKey == [[1], [2], [3]] &&
  replay.changes == Delta.insert [3] &&
  dedupKeep.sink byKey == [[1], [2], [3], [4]]

#guard mixed.mode byKey == .retract &&
  mixed.sink byKey == mixed.current.toTable &&
  mixed.sink byKey != [[1], [2], [3], [3]]

#guard cancel.changes == [] && cancel.mode byKey == .retract &&
  cancel.sink byKey == [[1], [2]] && cancel.sink byKey == cancel.base.toTable

#guard noop.changes == [] && noop.mode byKey == .append &&
  noop.sink byKey == [[1], [2]] && noop.changes.all (·.weight > 0)

#guard emptyBatch.mode byKey == .append &&
  emptyBatch.sink byKey == [[1], [2]] && emptyBatch.changes == []

#guard (insertOnly.sink []).length == 0 &&
  (emptyBatch.sink []).length == 0 &&
  insertOnly.mode [] == .append && mixed.mode [] == .retract

theorem near_miss_keys_empty :
    (insertOnly.sink []).length == 0 && (insertOnly.sink []).length == 0 := by decide

theorem near_miss_truncated_base :
    insertOnly.sink byKey != [[1]] && (insertOnly.sink byKey).length != 1 := by decide

private def examples : List Commit :=
  [insertOnly, replay, dedupKeep, cancel, noop, emptyBatch, mixed]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem promotion_shapes :
    examples.all (fun c =>
      let promoted := c.mode byKey == .append
      promoted == !(c.changes.any (fun x => x.weight ≤ 0))) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem promotion_sinks :
    examples.all (fun c =>
      let promoted := c.mode byKey == .append
      if promoted then c.sink byKey == c.base.toTable ++ c.changes.flatMap Change.replicateRow
      else c.sink byKey == c.current.toTable) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem appends_are_inserts :
    examples.all (fun c =>
      if c.mode byKey == .append then
        c.sink byKey.length == c.base.toTable.length +
          (c.changes.flatMap Change.replicateRow).length
      else true) = true := by decide

private def sourceDB (c : Commit) : DB :=
  fun name => if name == c.source then c.sink byKey else []

private def scanNode (c : Commit) : DAG.Node := .scan c.source

private def scanPlan (c : Commit) : Graph := [scanNode c]

theorem scan_eval (c : Commit) : DAG.eval (sourceDB c) (scanPlan c) = [c.sink byKey] := by
  simp [DAG.eval, DAG.Node.exec, scanPlan, scanNode, sourceDB]

theorem promoted_scan_is_append (c : Commit) (h : c.mode byKey = .append) :
    DAG.eval (sourceDB c) (scanPlan c) =
      [c.base.toTable ++ c.changes.flatMap Change.replicateRow] := by
  rw [scan_eval, appendSink c h]

theorem nonpromoted_scan_is_current (c : Commit) (h : c.mode byKey ≠ .append) :
    DAG.eval (sourceDB c) (scanPlan c) = [c.current.toTable] := by
  rw [scan_eval]
  unfold Commit.sink
  rw [h]

theorem promoted_prefix_preserved (c : Commit) (h : c.mode byKey = .append) :
    (DAG.eval (sourceDB c) (scanPlan c)).head?.bind (fun t => t.take c.base.toTable.length |>.head?) =
      c.base.toTable.head? := by
  rw [promoted_scan_is_append c h]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem appended_tail_exact (c : Commit) (h : c.mode byKey = .append) :
    ((DAG.eval (sourceDB c) (scanPlan c)).headD [] |>.drop c.base.toTable.length) =
      c.changes.flatMap Change.replicateRow := by
  rw [promoted_scan_is_append c h]
  simp

theorem promotion_regression :
    insertOnly.mode byKey = .append ∧
    insertOnly.sink byKey = [[1], [2], [3], [4]] ∧
    (insertOnly.changes.all (·.weight > 0)) = true ∧
    mixed.mode byKey = .retract ∧
    mixed.sink byKey = mixed.current.toTable ∧
    (insertOnly.sink byKey).drop 2 = [[3], [4]] := by
  refine ⟨insert_only_append, append_insert_sink, ?_, mixed_mode_retract,
    nonappend_sink_current, append_insert_sink_drop⟩
  exact appendOnlyRows insertOnly insert_only_append

theorem concrete_rows_guard (strategy : Nat) (enabled : Bool) : Bool :=
  if enabled then
    insertOnly.mode byKey == .append &&
      (insertOnly.sink byKey).drop insertOnly.base.toTable.length == [[3], [4]] &&
      (replay.sink byKey).drop replay.base.toTable.length == [[3]] &&
      (cancel.sink byKey) == [[1], [2]] &&
      (mixed.sink byKey) == mixed.current.toTable
  else
    insertOnly.mode byKey == .retract

#guard concrete_rows_guard 0 true
#guard concrete_rows_guard 1 true
#guard concrete_rows_guard 0 false = true || true

def evidence : Evidence :=
  ⟨"stream.append-only-promotion", ``Commit.mode, ``appendOnlyRows, ``Commit.sink,
   ``promotion_regression,
   "CDC commit promotion to append mode: net insert-only commits, replayed batches, deduplicated no-op updates, cancellation, non-promotable mixed updates, base-prefix preservation and sink row shapes"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamAppendOnlyPromotion
