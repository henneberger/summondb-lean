import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Stream.Maintenance

/-!
  Changelog-mode / update-kind inference: append, upsert, retract.

  -- GAP: topic `stream.changelog-infer` has no production *rewrite rule*.
  --      `DAG.standardRegistry` registers no rule for changelog inference (the
  --      concern appears only as a coverage label in
  --      `SummonDB.Tests.Integration.deltaTopics`), so `Optimizer.optimize` never
  --      infers or rewrites a changelog mode. The real production primitive
  --      implementing the topic is the streaming commit contract in
  --      `SummonDB.Stream`: `Commit.changes` (batch consolidation),
  --      `Commit.mode keys` (append / upsert / retract selection) and
  --      `Commit.sink keys` (the changelog each mode emits). The theorems and
  --      guards below pin that contract directly, including the exact emitted
  --      changelog table for each mode, and exercise the optimizer as an
  --      identity on the closest real plan primitive (an ordered multi-root
  --      scan of the item and changelog streams). `Evidence` is therefore
  --      omitted.
-/

namespace SummonDB.Tests.Coverage.StreamChangelogInfer
open DAG SummonDB.Stream

/-! ### Production surface under test -/

private def byKey : List Expr := [.col 0]
private def emptyKeys : List Expr := []

private def baseTable : Table := [[1], [2]]
private def base : Snapshot := Snapshot.ofTable baseTable

-- insert-only: every consolidated entry is a net insertion.
private def insOnly : Commit :=
  { base := base, batches := [⟨1, Delta.insert [3]⟩] }

-- update: a proper before/after image, keyed by a unique non-null key.
private def edited : Commit :=
  { base := base, batches := [⟨1, Delta.upsert [1] [3]⟩] }

-- retraction only: no positive entry survives consolidation.
private def retractOnly : Commit :=
  { base := base, batches := [⟨1, Delta.delete [2]⟩] }

-- opposite batches cancel before inference (signed union + noop filter).
private def cancelled : Commit :=
  { base := base, batches := [⟨1, Delta.insert [9]⟩, ⟨2, Delta.delete [9]⟩] }

-- no-op update `old = new` is filtered out, leaving an insert-only commit.
private def noopEdit : Commit :=
  { base := base, batches := [⟨1, Delta.upsert [2] [2]⟩, ⟨2, Delta.insert [5]⟩] }

-- non-unique key: two rows collide on the key in the current snapshot.
private def duplicatedKey : Commit :=
  { base := base, batches := [⟨1, Delta.upsert [1] [3]⟩, ⟨2, Delta.insert [1]⟩] }

-- NULL key on the base snapshot: keyed upsert is illegal, fall back to retract.
private def nullBase : Commit :=
  { base := Snapshot.ofTable [[1], [.null]], batches := [⟨1, Delta.upsert [1] [3]⟩] }

-- NULL key appearing in the *current* snapshot only.
private def nullCurrent : Commit :=
  { base := base, batches := [⟨1, Delta.upsert [1] [.null]⟩] }

-- two disjoint keyed updates; both keys stay unique.
private def editedTwice : Commit :=
  { base := Snapshot.ofTable [[1], [2], [4]]
    batches := [⟨1, Delta.upsert [1] [3]⟩, ⟨2, Delta.upsert [2] [6]⟩] }

-- duplicate row multiplicity in the base (key list is *not* duplicate-free).
private def dupBase : Commit :=
  { base := Snapshot.ofTable [[1], [1]], batches := [⟨1, Delta.upsert [1] [3]⟩] }

-- replayed batch id under at-least-once delivery.
private def replay : Commit :=
  { base := base, delivery := .atLeastOnce,
    batches := [⟨1, Delta.insert [3]⟩, ⟨1, Delta.insert [3]⟩] }

-- the same batches delivered exactly once.
private def replayTwice : Commit := { replay with delivery := .exactlyOnce }

-- empty commit: no batches at all.
private def emptyCommit : Commit := { base := Snapshot.ofTable [], batches := [] }

/-! ### Soundness of the production inference contract -/

theorem sound :
    -- (1) `append`: every consolidated entry is a net insertion, and the emitted
    --     changelog is the base table followed by the inserted copies.
    (∀ (c : Commit) (keys : List Expr),
      c.mode keys = .append →
        (∀ x ∈ c.changes, 0 < x.weight) ∧
        c.sink keys = c.base.toTable ++ c.changes.flatMap Change.replicateRow) ∧
    -- (2) `upsert`: the commit is not insert-only, the candidate key is non-empty,
    --     duplicate-free and NULL-free on both the base and the current snapshot,
    --     the commit really carries a retraction, and the emitted changelog is the
    --     keyed replacement form (new images plus untouched base rows).
    (∀ (c : Commit) (keys : List Expr),
      c.mode keys = .upsert →
        ¬ (c.changes.all (fun x => x.weight > 0) = true) ∧
        keys ≠ [] ∧
        (∀ s ∈ [c.base, c.current],
          s.toTable.map (SummonDB.project keys) =
              (s.toTable.map (SummonDB.project keys)).eraseDups ∧
            (s.toTable.map (SummonDB.project keys)).all
              (fun k => !k.contains .null) = true) ∧
        c.changes.any (fun x => decide (x.weight < 0)) = true ∧
        c.sink keys =
          (c.changes.filter (fun x => x.weight > 0)).map Change.row ++
            c.base.toTable.filter
              (fun r => !(c.changes.map (fun x => SummonDB.project keys x.row)).contains
                (SummonDB.project keys r))) ∧
    -- (3) `retract`: the emitted changelog is the consolidated current snapshot.
    (∀ (c : Commit) (keys : List Expr), c.mode keys = .retract →
        c.sink keys = c.current.toTable) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c keys h
    have hcond : c.changes.all (fun x => x.weight > 0) = true := by
      unfold Commit.mode at h
      by_cases hc : c.changes.all (fun x => x.weight > 0) = true
      · exact hc
      · simp [hc] at h
        split at h <;> cases h
    refine ⟨?_, by simp [Commit.sink, h]⟩
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hcond x hx)
  · intro c keys h
    unfold Commit.mode at h
    by_cases hc : c.changes.all (fun x => x.weight > 0) = true
    · simp [hc] at h
    · have hcf : c.changes.all (fun x => x.weight > 0) = false := Bool.eq_false_iff.mpr hc
      rw [hcf] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next hk =>
        have hk_unpacked : keys ≠ [] ∧
            ∀ s ∈ [c.base, c.current],
              s.toTable.map (SummonDB.project keys) =
                  (s.toTable.map (SummonDB.project keys)).eraseDups ∧
                (s.toTable.map (SummonDB.project keys)).all
                  (fun k => !k.contains .null) = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.all_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hk
          refine ⟨hk.1, fun s hs => ?_⟩
          have hs' := hk.2 s hs
          exact ⟨hs'.1.symm, List.all_eq_true.mpr (fun k hk' => by
            simpa [List.contains_eq_mem] using hs'.2 k hk')⟩
        refine ⟨hc, hk_unpacked.1, hk_unpacked.2, ?_, ?_⟩
        · -- a canonical commit with a non-positive entry must carry a retraction
          have hcan : Delta.Canonical c.changes := by
            unfold Commit.changes
            split
            · next a b _ =>
              split
              · simp [Delta.Canonical, List.Nodup]
              · simp only [Delta.filterNoopUpdates]
                exact Delta.canonical_compact _
            · simp only [Delta.filterNoopUpdates]
              exact Delta.canonical_compact _
          by_cases hneg : c.changes.any (fun x => decide (x.weight < 0)) = true
          · exact hneg
          · have hall : c.changes.all (fun x => x.weight > 0) = true := by
              rw [List.all_eq_true]
              intro x hx
              have hnz := hcan.2 x hx
              have hnot := Bool.eq_false_iff.mpr ((List.any_eq_false.mp (Bool.eq_false_iff.mpr hneg)) x hx)
              have hge : ¬ x.weight < 0 := of_decide_eq_false hnot
              exact decide_eq_true (by omega : 0 < x.weight)
            exact absurd hall hc
        · unfold Commit.sink Commit.mode; rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte, hk]
      · cases h
  · intro c keys h
    simp [Commit.sink, h]

/-! ### Independent regression: explicit mode and changelog tables -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- insert-only ⇒ append, and the changelog appends the inserted rows
    (insOnly.mode byKey == .append) &&
    (insOnly.mode emptyKeys == .append) &&
    (insOnly.sink byKey == base.toTable ++ [[3]]) &&
    (insOnly.sink byKey == [[2], [1], [3]]) &&
    -- keyed update ⇒ upsert; the changelog replaces the old row, while dropping
    -- the candidate key degrades the very same commit to retract
    (edited.mode byKey == .upsert) &&
    (edited.mode emptyKeys == .retract) &&
    (edited.sink byKey == [[3], [2]]) &&
    -- pure deletion ⇒ upsert; the current snapshot is the changelog
    (retractOnly.mode byKey == .upsert) &&
    (retractOnly.sink byKey == [[1]]) &&
    -- cancelled batches consolidate to nothing ⇒ trivially insert-only
    (cancelled.changes == []) &&
    (cancelled.mode byKey == .append) &&
    (cancelled.sink byKey == base.toTable) &&
    -- the no-op update is filtered, the second batch is an insert ⇒ append
    (noopEdit.changes == [⟨[5], 1⟩]) &&
    (noopEdit.mode byKey == .append) &&
    (noopEdit.sink byKey == [[2], [1], [5]]) &&
    -- non-unique key in the current snapshot ⇒ append
    (duplicatedKey.mode byKey == .append) &&
    (duplicatedKey.sink byKey == [[2], [1], [3]]) &&
    -- NULL key on the base ⇒ retract
    (nullBase.mode byKey == .retract) &&
    (nullBase.sink byKey == [[3], [.null]]) &&
    -- NULL key materialising in the current snapshot ⇒ retract
    (nullCurrent.mode byKey == .retract) &&
    (nullCurrent.sink byKey == [[.null], [2]]) &&
    -- two disjoint keyed updates, keys stay unique ⇒ upsert
    (editedTwice.mode byKey == .upsert) &&
    (editedTwice.sink byKey == [[6], [3], [4]]) &&
    -- duplicate base rows ⇒ the key list is not duplicate-free ⇒ retract
    (dupBase.mode byKey == .retract) &&
    (dupBase.sink byKey == [[1], [3]]) &&
    -- at-least-once replay collapses to a single insertion ⇒ append
    (replay.fresh.length == 1) &&
    (replay.mode byKey == .append) &&
    (replay.sink byKey == [[2], [1], [3]]) &&
    -- exactly-once delivery keeps both copies: insert-only ⇒ append, and
    -- the changelog is the double-inserted current snapshot
    (replayTwice.mode byKey == .append) &&
    (replayTwice.sink byKey == [[2], [1], [3], [3]]) &&
    -- empty commit: vacuously insert-only, changelog is the empty base
    (emptyCommit.mode byKey == .append) &&
    (emptyCommit.sink byKey == []) = true := by decide

/-! ### Guards: optimizer identity over the real streaming changelog plan -/

private def plan : MultiRoot :=
  ⟨[.scan "items", .scan "changes"], [0, 1, 1, 0]⟩

private def db : DB :=
  fun name => if name == "items" then baseTable else [[7], [.null]]

private def sources : Schemas := fun
  | "items" => some [.number]
  | "changes" => some [.number]
  | _ => none

private def expectedRows : List Table :=
  [baseTable, [[7], [.null]], [[7], [.null]], baseTable]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize { plan := plan, sources := sources, strategy } | return false
  let baseline := opt.objective plan
  -- No rule is registered for changelog inference, so the optimizer must leave
  -- the plan, its root order (including the repeated root 0), its cost and its
  -- evaluation exactly at the baseline.
  let kept := r.plan == plan && r.plan.roots == [0, 1, 1, 0] &&
    r.plan.graph.length == 2
  let priced := r.cost == baseline && r.cost ≤ baseline
  let typed := r.plan.validate sources == plan.validate sources &&
    plan.validate sources == some [[.number], [.number], [.number], [.number]]
  let rows := r.execute db == expectedRows && plan.eval db == expectedRows
  let changelog := insOnly.mode byKey == .append &&
    edited.mode byKey == .upsert &&
    retractOnly.mode byKey == .upsert &&
    insOnly.sink byKey == [[2], [1], [3]] &&
    edited.sink byKey == [[3], [2]] &&
    retractOnly.sink byKey == [[1]]
  return kept && priced && typed && rows && changelog

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

-- boundary: an empty plan produces no changelog rows, and no standard rule
-- mentions this concern, so nothing can fire on the plan above
#guard ((MultiRoot.empty).eval db).length == 0
#guard (standardRegistry.rules.filter (fun r => (r.id.splitOn "changelog").length > 1)).length == 0

end SummonDB.Tests.Coverage.StreamChangelogInfer
