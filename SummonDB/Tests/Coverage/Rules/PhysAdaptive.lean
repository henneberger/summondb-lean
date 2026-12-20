import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysAdaptive
open DAG Verification SummonDB.Physical

/-!
# `phys.adaptive` — runtime adaptive join dispatch driven by observed row counts

Production primitive: `Physical.Adaptive` / `Adaptive.offer`, reached at run time
through `Execution.adaptive` (`SummonDB/Physical/Join/Adaptive.lean`,
`SummonDB/Optimizer/Execution/Dispatch.lean`).

## Scope limitation

-- GAP: phys.adaptive is a runtime dispatch contract on the real production
-- primitive `Physical.Adaptive.offer`. No logical rewrite rule (registered rule
-- ID or offer position) implements this topic in the production sources, so no
-- `Evidence` entry is supplied.
-/

/-- Small run configuration that separates every adaptive branch. -/
private def cfg : Physical.Adaptive :=
  { buffer := 2, parallelThreshold := 1000, denseSlots := 0, broadcastLimit := 2 }

private def key : Pred := .eq (.col 0) (.col 1)

private def leftRows : Table := [[1], [1], [2], [.null]]
private def rightBig : Table := [[1], [1], [1], [2]]
private def rightSmall : Table := [[1], [2]]

/-- Independent expected inner join over `leftRows`/`rightBig`. -/
private def expectedInner : Table :=
  [[1, 1], [1, 1], [1, 1], [1, 1], [1, 1], [1, 1], [2, 2]]

private def dbPair (l r : Table) : DB := fun name =>
  if name == "l" then l else if name == "r" then r else []

private def execAt (n : Node) (l r : Table) : Table :=
  n.exec (dbPair l r) (fun k => if k == 0 then l else r)

private def offerAt (c : Physical.Adaptive) (n : Node) (l r : Table) :
    Option {out : Table // out = execAt n l r} :=
  c.offer (dbPair l r) (fun k => if k == 0 then l else r) n

/-- Installing the adaptive runtime layer never changes the selected plan, the
    objective, the root schemas, or the rows produced. -/
theorem sound :
    (∀ (n : Node) (l r : Table) (o : {out : Table // out = execAt n l r}),
        cfg.offer (dbPair l r) (fun k => if k == 0 then l else r) n = some o →
        o.val = execAt n l r) ∧
    ∀ (opt : Optimizer) (input : OptimizationRequest) (db : DB) (backend : Execution)
      (r : OptimizationResult opt input),
      db.Conforms input.sources →
      r.plan.validate input.sources = input.plan.validate input.sources ∧
      r.execute db backend = input.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun n l r o _ => o.property, ?_⟩
  · intro opt input db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Observed-count branch controls and end-to-end agreement. -/
theorem regression :
    (cfg.bufferJoin 1 key leftRows rightBig (fun a ha => by
        have : ∀ x ∈ leftRows, x.length = 1 := by decide
        exact this a ha)).val == nestedLoopInnerJoin key leftRows rightBig ∧
    expectedInner == nestedLoopInnerJoin key leftRows rightBig ∧
    (offerAt cfg (.join .inner key 0 1) leftRows rightBig).map (fun o => o.val) =
      some expectedInner ∧
    (offerAt cfg (.join .inner key 0 1) leftRows rightSmall).map (fun o => o.val) =
      some (execAt (.join .inner key 0 1) leftRows rightSmall) ∧
    (offerAt cfg (.scan "l") leftRows rightBig) = none ∧
    (offerAt cfg (.join .inner key 0 1) [[1, 2], [3]] rightBig) = none ∧
    (offerAt cfg (.join .inner key 0 1) leftRows []).map (fun o => o.val) = some [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(cfg.bufferJoin 1 key leftRows rightBig _).property]; simp; decide
  · decide
  · cases h : offerAt cfg (.join .inner key 0 1) leftRows rightBig with
    | none => exact absurd h (by decide)
    | some o => simp [o.property]; decide
  · cases h : offerAt cfg (.join .inner key 0 1) leftRows rightSmall with
    | none => exact absurd h (by decide)
    | some o => simp [o.property]
  · rfl
  · rfl
  · rfl

#guard (offerAt cfg (.join .inner key 0 1) leftRows rightBig).isSome
#guard (offerAt cfg (.join .inner key 0 1) leftRows rightBig).map (fun o => o.val) ==
  some expectedInner
#guard (offerAt cfg (.scan "l") leftRows rightBig) == none
#guard (offerAt cfg (.join .inner key 0 1) [[1, 2], [3]] rightBig) == none

end SummonDB.Tests.Coverage.PhysAdaptive
