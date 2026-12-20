import SummonDB.Verification.Coverage

/-! ## `stream.append-only-promotion` — append-only promotion from CDC

Production primitive under test: `SummonDB.Stream.Commit.mode`, the CDC commit
classifier that decides whether a commit may be sunk as a pure append stream
(`.append`) or must fall back to keyed upsert / retraction (`.upsert`, `.retract`).

`Commit.mode` *is* the append-only promotion: for a commit carrying inserts,
keyed updates, deletions, replayed batch ids and signed cancellations it answers
whether the commit contributes insert-only rows to a downstream query
(`c.changes.all (·.weight > 0)`), which is the eligibility signal the materializer
consumes (`Materialized.append` requires an append-only left side; `Maintenance.offer`
only fast-paths a `.scan` when `c.sink m.keys = db name`).

`Commit.sink` dispatches on that classification: a promoted commit serves
`base.toTable ++ committed insert rows`, i.e. the old table prefixed by the new
rows — the shape an append-only consumer can maintain without retractions.

-- GAP: no rule with the id `stream.append-only-promotion` is registered in
-- `DAG.standardRegistry` (the id only occurs in the coverage-topic inventory), so
-- there is no optimizer selection to compare and no audited `Evidence` entry is
-- claimed; registration is checked negatively below and the contract is asserted
-- directly against `Commit.mode` / `Commit.sink`.
-/

namespace SummonDB.Tests.Coverage.StreamAppendOnlyPromotion
open DAG SummonDB.Stream SummonDB.Verification

private local instance : DecidableEq Mode := fun a b =>
  match a, b with
  | .append, .append => isTrue rfl
  | .upsert, .upsert => isTrue rfl
  | .retract, .retract => isTrue rfl
  | .append, .upsert => isFalse (by intro h; cases h)
  | .append, .retract => isFalse (by intro h; cases h)
  | .upsert, .append => isFalse (by intro h; cases h)
  | .upsert, .retract => isFalse (by intro h; cases h)
  | .retract, .append => isFalse (by intro h; cases h)
  | .retract, .upsert => isFalse (by intro h; cases h)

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

private def nullKeyUpdate : Commit :=
  { base := Snapshot.ofTable [[1], [.null]],
    batches := [⟨1, Delta.upsert [.null] [7]⟩] }

private def dupKeyBase : Commit :=
  { base := Snapshot.ofTable [[1], [1]],
    batches := [⟨1, Delta.upsert [1] [9]⟩] }

/-! ### Topic membership and negative registration check -/

#guard "stream.append-only-promotion" ∈ Verification.topics

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The id is a genuine topic of the production coverage inventory, and it is **not**
a registered logical rule: `DAG.standardRegistry` contains no rule with that id. -/
theorem registered :
    (DAG.standardRegistry.rules.map (·.id)).contains
        "stream.append-only-promotion" = false ∧
      DAG.standardRegistry.rules.all
        (fun r => r.id != "stream.append-only-promotion") = true := by
  decide +kernel

/-! ### Structural properties of the promotion classifier -/

theorem changes_eq_zero (c : Commit) : c.changes = Delta.compact c.fresh.flatten :=
  Commit.changes_eq c

/-- Append-only eligibility reduces to "every consolidated change is an insert". -/
theorem appendOnlyRows (c : Commit) (h : c.mode byKey = .append) :
    c.changes.all (·.weight > 0) = true := by
  unfold Commit.mode at h
  by_cases hp : c.changes.all (·.weight > 0) = true
  · exact hp
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h

/-- The promoted sink is the base table followed by the replicated committed rows:
the append-only row shape. -/
theorem appendSink (c : Commit) (h : c.mode byKey = .append) :
    c.sink byKey = c.base.toTable ++ c.changes.flatMap Change.replicateRow := by
  unfold Commit.sink
  rw [h]

/-- The promoted base table is preserved as an exact prefix of the served table. -/
theorem source_prefix_is_base (c : Commit) (h : c.mode byKey = .append) :
    (c.sink byKey).take c.base.toTable.length = c.base.toTable := by
  rw [appendSink c h]
  simp

/-- The suffix appended to the base table is exactly the committed insert rows. -/
theorem append_tail_exact (c : Commit) (h : c.mode byKey = .append) :
    (c.sink byKey).drop c.base.toTable.length =
      c.changes.flatMap Change.replicateRow := by
  rw [appendSink c h]
  simp

/-- No promotion: a commit with a non-positive net weight is never `.append`. -/
theorem no_append_of_negative (c : Commit) (h : ¬ c.changes.all (·.weight > 0) = true) :
    c.mode byKey ≠ .append := fun hm => h (appendOnlyRows c hm)

/-- A commit whose committed changes are empty is promoted trivially: the empty
delta is vacuously insert-only. -/
theorem empty_changes_append (c : Commit) (h : c.changes = []) : c.mode byKey = .append := by
  unfold Commit.mode
  simp [h]

/-! ### Concrete classifier outcomes, including boundary and near-miss inputs -/

theorem empty_append_control : emptyBatch.mode byKey = .append := by decide +kernel
theorem insert_only_append : insertOnly.mode byKey = .append := by decide +kernel
theorem mixed_not_append : mixed.mode byKey ≠ .append := by decide +kernel
theorem cancel_mode : cancel.mode byKey = .append := by decide +kernel
theorem noop_append : noop.mode byKey = .append := by decide +kernel
theorem mixed_mode_retract : mixed.mode byKey = .upsert := by decide +kernel
theorem cancel_changes_nil : cancel.changes = [] := by decide +kernel
theorem dedup_hit : replay.mode byKey = .append := by decide +kernel
theorem dedup_keep : dedupKeep.mode byKey = .append := by decide +kernel

/-- Without keys the classifier cannot promote an update-only commit to keyed upsert:
the keyed path requires a non-empty key list. -/
theorem mixed_no_keys_retract : mixed.mode [] = .retract := by decide +kernel

/-- Replayed batch ids are suppressed for at-least-once delivery, so the commit still
promotes but contributes exactly one insert per distinct batch id. -/
theorem replay_changes_dedup : replay.changes = Delta.insert [3] := by decide +kernel
theorem dedupKeep_changes : dedupKeep.changes = Delta.insert [4] ++ Delta.insert [3] := by decide +kernel

theorem append_insert_sink :
    insertOnly.sink byKey = [[2], [1], [4], [3]] := by decide +kernel

theorem append_insert_sink_drop :
    (insertOnly.sink byKey).drop 2 = [[4], [3]] := by decide +kernel

theorem append_empty_sink :
    emptyBatch.sink byKey = [[2], [1]] := by decide +kernel

theorem nonappend_sink_current :
    mixed.sink byKey = [[5], [3], [2]] := by decide +kernel

theorem noop_sink_unchanged :
    noop.sink byKey = [[2], [1]] := by decide +kernel

theorem cancel_sink_unchanged :
    cancel.sink byKey = [[2], [1]] := by decide +kernel

theorem replay_sink :
    replay.sink byKey = [[2], [1], [3]] := by decide +kernel

theorem dedupKeep_sink :
    dedupKeep.sink byKey = [[2], [1], [4], [3]] := by decide +kernel

/-- **Positive boundary**: inserting a row value already present in the base is still a
net insertion and therefore still append-only eligible (the bag grows). -/
theorem insert_existing_row_still_append :
    ({ base := base, batches := [⟨1, Delta.insert [1]⟩] } : Commit).mode byKey = .append
      ∧ ({ base := base, batches := [⟨1, Delta.insert [1]⟩] } : Commit).sink byKey =
          [[2], [1], [1]] := by
  decide +kernel

/-- **Negative boundary**: a retraction, even bundled with inserts, forbids promotion. -/
theorem insert_plus_delete_not_append :
    ({ base := base, batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.delete [2]⟩] } : Commit).mode
        byKey ≠ .append
      ∧ ({ base := base, batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.delete [2]⟩] } : Commit).sink
        byKey = [[3], [1]] := by
  decide +kernel

/-- **Near miss**: `NULL` key values disqualify the keyed upsert path, so a pure
single-row upsert falls back to `.retract` instead of a keyed replacement. -/
theorem null_key_upsert_falls_back :
    nullKeyUpdate.mode byKey = .retract ∧
      nullKeyUpdate.sink byKey = nullKeyUpdate.current.toTable ∧
      (nullKeyUpdate.sink byKey != [[1], [7]]) = true := by
  decide +kernel

/-- **Near miss**: duplicate keys in the base snapshot forbid the keyed upsert path. -/
theorem duplicate_key_base_falls_back :
    dupKeyBase.mode byKey = .retract ∧ dupKeyBase.sink byKey = dupKeyBase.current.toTable := by
  decide +kernel

/-- **Near miss**: an out-of-range key expression makes the keyed path invalid. -/
theorem out_of_range_key_not_upsert : mixed.mode [.col 5] = .retract := by decide +kernel

/-! ### Empty data -/

theorem empty_base_append :
    ({ base := Snapshot.ofTable [], batches := [⟨1, Delta.insert [3]⟩] } : Commit).mode byKey
        = .append
      ∧ ({ base := Snapshot.ofTable [], batches := [⟨1, Delta.insert [3]⟩] } : Commit).sink byKey
        = [[3]] := by
  decide +kernel

/-- An empty base plus an empty batch promotes with an empty table. -/
theorem empty_all :
    ({ base := Snapshot.ofTable [], batches := [] } : Commit).mode byKey = .append
      ∧ ({ base := Snapshot.ofTable [], batches := [] } : Commit).sink byKey = [] := by decide +kernel

/-! ### Multi-root / shared-consumer view of the promoted source -/

private def scanNode (_c : Commit) : DAG.Node := .scan "s"

/-- Three roots sharing one scan node of the source, with a repeated root offset. -/
private def scanPlan (c : Commit) : MultiRoot := ⟨[scanNode c], [0, 0, 0]⟩

private def sourceDB (c : Commit) : DB :=
  fun name => if name == "s" then c.sink byKey else []

theorem scan_eval (c : Commit) :
    (scanPlan c).eval (sourceDB c) = [c.sink byKey, c.sink byKey, c.sink byKey] := by
  simp [MultiRoot.eval, evalRoots, scanPlan, scanNode, sourceDB, Node.exec, DAG.tables,
    DAG.read, tabulate]

/-- A promoted source serves the base table prefixed by committed insert rows at every
repeated root, in root order. -/
theorem promoted_scan_is_append (c : Commit) (h : c.mode byKey = .append) :
    (scanPlan c).eval (sourceDB c) =
      [c.base.toTable ++ c.changes.flatMap Change.replicateRow,
       c.base.toTable ++ c.changes.flatMap Change.replicateRow,
       c.base.toTable ++ c.changes.flatMap Change.replicateRow] := by
  rw [scan_eval, appendSink c h]

/-- A non-promoted source is served as its materialized current table, not as an append. -/
theorem nonpromoted_scan_is_current (c : Commit) (h : c.mode byKey = .retract) :
    (scanPlan c).eval (sourceDB c) = [c.current.toTable, c.current.toTable, c.current.toTable] := by
  rw [scan_eval]
  unfold Commit.sink
  rw [h]

/-- Promotion is uniform across repeated roots (no retraction ordering hazard). -/
theorem promoted_roots_agree (c : Commit) (h : c.mode byKey = .append) :
    (scanPlan c).eval (sourceDB c) =
      List.replicate 3 (c.base.toTable ++ c.changes.flatMap Change.replicateRow) := by
  rw [promoted_scan_is_append c h]
  rfl

/-! ### Regression: explicit expected tables and modes, independent of the classifier -/

/-- Explicit expected tables computed by hand (no reference to `Commit.mode`). -/
theorem promotion_regression :
    insertOnly.sink byKey = [[2], [1], [4], [3]] ∧
      (insertOnly.sink byKey).drop 2 = [[4], [3]] ∧
      (insertOnly.sink byKey).take 2 = [[2], [1]] ∧
      replay.sink byKey = [[2], [1], [3]] ∧
      dedupKeep.sink byKey = [[2], [1], [4], [3]] ∧
      cancel.sink byKey = [[2], [1]] ∧
      noop.sink byKey = [[2], [1]] ∧
      emptyBatch.sink byKey = [[2], [1]] ∧
      mixed.sink byKey = [[5], [3], [2]] ∧
      nullKeyUpdate.sink byKey = [[7], [1]] := by
  decide +kernel

/-- The classifier agrees with the explicit expected outcomes on the same commits. -/
theorem promotion_regression_modes :
    insertOnly.mode byKey = .append ∧
      replay.mode byKey = .append ∧
      dedupKeep.mode byKey = .append ∧
      cancel.mode byKey = .append ∧
      noop.mode byKey = .append ∧
      emptyBatch.mode byKey = .append ∧
      mixed.mode byKey = .upsert ∧
      nullKeyUpdate.mode byKey = .retract ∧
      dupKeyBase.mode byKey = .retract := by
  decide +kernel

/-- Where promotion happened, the sink equals the base prefix plus the materialized
committed rows — the property that makes append-only eligibility usable. -/
theorem promoted_prefix_plus_tail :
    (insertOnly.sink byKey).take insertOnly.base.toTable.length ++
        (insertOnly.sink byKey).drop insertOnly.base.toTable.length =
      [[2], [1]] ++ [[4], [3]] ∧
      (replay.sink byKey).drop replay.base.toTable.length = [[3]] ∧
      (dedupKeep.sink byKey).drop dedupKeep.base.toTable.length = [[4], [3]] := by
  decide +kernel

/-- Promoted commits never carry a non-positive net weight, and the flag is exactly the
append-only eligibility predicate. -/
theorem promotion_shapes :
    [insertOnly, replay, dedupKeep, cancel, noop, emptyBatch, mixed, nullKeyUpdate,
      dupKeyBase].all (fun c =>
        (c.mode byKey == .append) == c.changes.all (·.weight > 0)) = true := by
  decide +kernel

/-! ### Guards: real Optimizer.optimize + Execution.stream across every strategy -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide +kernel) }

private def checkCommit (strategy : Strategy) (c : Commit) (expected : Table) : Bool := Id.run do
  let req : OptimizationRequest :=
    { plan := scanPlan c, sources := fun _ => some [.number], strategy }
  let some r := opt.optimize req | return false
  let backend : Execution :=
    { stream := some { commit := some c, source := "src", keys := byKey } }
  return r.execute (sourceDB c) backend == [expected, expected, expected] &&
    r.plan.validate req.sources == some [[.number], [.number], [.number]] &&
    r.cost <= opt.objective req.plan

private def check (strategy : Strategy) : Bool :=
  insertOnly.mode byKey == .append &&
    insertOnly.sink byKey == [[2], [1], [4], [3]] &&
    (insertOnly.sink byKey).drop insertOnly.base.toTable.length == [[4], [3]] &&
    (insertOnly.sink byKey).take insertOnly.base.toTable.length == insertOnly.base.toTable &&
    replay.sink byKey == [[2], [1], [3]] &&
    dedupKeep.sink byKey == [[2], [1], [4], [3]] &&
    noop.sink byKey == [[2], [1]] &&
    cancel.sink byKey == [[2], [1]] &&
    emptyBatch.sink byKey == [[2], [1]] &&
    mixed.sink byKey == [[5], [3], [2]] &&
    mixed.mode byKey == .upsert &&
    nullKeyUpdate.mode byKey == .retract &&
    dupKeyBase.mode byKey == .retract &&
    mixed.mode [] == .retract &&
    checkCommit strategy insertOnly [[2], [1], [4], [3]] &&
    checkCommit strategy mixed [[5], [3], [2]] &&
    checkCommit strategy cancel [[2], [1]] &&
    checkCommit strategy nullKeyUpdate [[7], [1]]

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

#guard insertOnly.changes.all (·.weight > 0) &&
  mixed.changes.any (fun c => c.weight < 0)

end SummonDB.Tests.Coverage.StreamAppendOnlyPromotion
