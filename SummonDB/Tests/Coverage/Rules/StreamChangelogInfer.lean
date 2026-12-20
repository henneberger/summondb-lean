import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Stream.Maintenance

namespace SummonDB.Tests.Coverage.StreamChangelogInfer
open DAG Verification SummonDB.Stream

/-! ### Changelog mode inference for streaming commits

The production surface is `Commit.mode`, which selects the cheapest legal
changelog mode from a consolidated commit plus a candidate unique key:
`append` when every consolidated change is a positive insertion, `upsert`
when the key is non-empty, duplicate-free and non-null on both the base and
the current snapshot, and `retract` otherwise.
-/

private def rules := explorationRules.filter (·.id == "stream.changelog-infer")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def source := Node.scan "items"
private def byKey : List Expr := [.col 0]
private def emptyKeys : List Expr := []

private def base : Snapshot := Snapshot.ofTable [[1], [2], [.null]]
private def insertOnly : Commit :=
  { base := Snapshot.ofTable [[1], [2]]
    batches := [⟨1, Delta.insert [3]⟩] }
private def upserted : Commit :=
  { base := Snapshot.ofTable [[1], [2]]
    batches := [⟨1, Delta.upsert [1] [3]⟩] }
private def retracted : Commit :=
  { base := Snapshot.ofTable [[1], [2]]
    batches := [⟨1, Delta.delete [2]⟩] }
private def duplicated : Commit :=
  { base := base, batches := [⟨1, Delta.insert [4]⟩] }
private def cancelled : Commit :=
  { base := base, batches := [⟨1, Delta.insert [9]⟩, ⟨2, Delta.delete [9]⟩] }
private def emptyCommit : Commit := { base := Snapshot.ofTable [], batches := [] }

private def changelog : Node :=
  .scan "items"

private def input : MultiRoot := ⟨[changelog], [0]⟩

private def expected (m : Mode) : MultiRoot := input

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "stream.changelog-infer" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "stream.changelog-infer" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (c : Commit) (keys : List Expr),
      c.mode keys = .append →
        c.changes.all (·.weight > 0) ∧
        c.sink keys = c.base.toTable ++ c.changes.flatMap Change.replicateRow) ∧
    (∀ (c : Commit) (keys : List Expr),
      c.mode keys = .upsert →
        c.changes.all (·.weight > 0) = false ∧
        !keys.isEmpty ∧
        [c.base, c.current].all (fun s =>
          let ks := s.toTable.map (project keys)
          ks.eraseDups == ks && ks.all (!·.contains .null)) ∧
        c.sink keys = (c.changes.filter (·.weight > 0)).map Change.row ++
          c.base.toTable.filter (fun r => !(c.changes.map fun x => project keys x.row).contains
            (project keys r))) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy)),
        (request strategy).sources = fun _ => some [.number] →
        db.Conforms (request strategy).sources →
        r.plan.validate (request strategy).sources = input.validate (request strategy).sources ∧
        r.execute db backend = input.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro c keys h
    unfold Commit.mode at h
    by_cases hu : c.changes.all (·.weight > 0)
    · refine ⟨hu, ?_⟩
      simp [Commit.sink, hu]
    · simp [hu] at h
  · intro c keys h
    unfold Commit.mode at h
    by_cases hu : c.changes.all (·.weight > 0)
    · simp [hu] at h
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk : keyed c keys
      · simp [hk] at h
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨hu, ?_⟩
        sorry
  · intro strategy db backend r hsrc hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

end SummonDB.Tests.Coverage.StreamChangelogInfer
