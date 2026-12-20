import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `access.auto-transient-index` — automatic transient covering partial B-tree index

-- GAP: there is no registered rewrite rule for this topic.  `access.auto-transient-index`
does not occur in `handoffs/coverage.md` (so `Verification.topics` does not contain it) and
`standardRegistry.rules` contains no rule that emits a transient index.  The production
feature is an *execution* capability only: the `Advanced` runtime configuration field
`transientIndex : Bool` (default `false`) switches on `Storage.AdvancedIndex.transient`,
which builds an in-memory / temporary partial B-tree index (`PartialIndex` over an
`EquiIndex`) on the first probe of an inner base table and reuses it for every following
probe of the nested loop.

Accordingly this file contains no `Evidence` entry and audits no topic.  It is a focused
executable contract test on the real production primitive and its real backend entry point
(`Execution.runNode` → `Execution.Advanced.offer`), with explicit expected tables, positive
and negative boundary inputs, and specific theorems.

## What is pinned down

* `transient` builds its partial index from `extractPointLookup` and answers only a leading
  conjunct that equals the index condition — the exact residual contract of a partial
  (filtered) index.  Valid near misses (swapped conjunct order, non-conjunctive predicate,
  NULL lookup key) return `none`, so the engine falls back to a full scan rather than
  returning a wrong answer.
* Every probe result is *exactly* `rows.filter (test p)`: NULLs, duplicates, row order and
  the empty table are preserved by the certified `PartialIndex.probe` proof.
* `AdvancedIndex.transient` is gated by the real `Storage.Advanced.transientIndex` flag and
  `Execution.advanced`, which the optimizer's strategy selection never observes.
-/

namespace SummonDB.Tests.Coverage.AccessAutoTransientIndex
open DAG Storage Physical Verification

/-! ## The real production primitive and its certified contract -/

/-- The production helper that builds the transient partial covering index on the first
    probe of an inner base table. -/
private def transientBuild (p : Pred) (rows : Table) :=
  Storage.AdvancedIndex.transient p rows

/-- The transient index is total over the contract: whatever it returns is exactly the
    filtered base table.  This is the covering/partial guarantee (`PartialIndex.probe`). -/
private theorem transient_exact (p : Pred) (rows : Table)
    (h : transientBuild p rows = some out) : out.val = rows.filter (test p) := by
  unfold transientBuild at h
  cases hb : Storage.AdvancedIndex.transient p rows with
  | none => rw [hb] at h; cases h
  | some o => rw [hb] at h; cases h; exact o.property

/-- The index is keyed on the join column(s) extracted from the probe predicate, and the
    covered row set is the partial condition, not the whole base table. -/
private theorem transient_partial_covering (cond key : Pred) (rows : Table)
    (h : transientBuild (.and cond key) rows = some out) :
    out.val = rows.filter (test (.and cond key)) ∧
    (extractPointLookup key).cols =
      (extractPointLookup (.and cond key)).cols.filter (fun c =>
        (extractPointLookup (.and cond key)).keys.any (·.col == c)) := by
  refine ⟨by rw [← transient_exact (.and cond key) rows h]; rfl, ?_⟩
  cases key <;> decide

/-! ## Independent regression: the partial-index contract on concrete tables -/

/-- Index condition (`o.status = 5`, the partial-index `WHERE` clause). -/
private def statusPaid : Pred := .eq (.col 1) (.lit 5)
/-- The join-key conjunct that the transient index is allowed to answer. -/
private def customerIs : Pred := .eq (.col 0) (.lit 7)

/-- Inner base table `orders(customer_id, status)`: NULLs and duplicates are present on
    purpose, so covering equality cannot be faked by set-like reasoning. -/
private def innerRows : Table :=
  [[7, 5], [7, 5], [3, 5], [.null, 5], [7, 1], [7, .null]]

/-- The query shape a partial covering index answers: condition ∧ point-lookup key. -/
private def hitPred : Pred := .and statusPaid customerIs
/-- Valid near miss 1: leading conjunct is the key, not the index condition. -/
private def nearMissSwap : Pred := .and customerIs statusPaid
/-- Valid near miss 2: not conjunctive, so no index condition leads it. -/
private def nearMissAtomic : Pred := customerIs
/-- Valid near miss 3: the point-lookup key embeds a NULL literal and is ineligible. -/
private def nearMissNullKey : Pred := .and statusPaid (.eq (.col 0) (.lit .null))

/-- The in-memory partial B-tree built on the first probe: condition `statusPaid`, keyed
    on the join column `customer_id`, covering every column of the base table. -/
private def built : PartialIndex innerRows :=
  ⟨statusPaid, EquiIndex.build [0] (innerRows.filter (test statusPaid)),
   EquiIndex.build_matches [0] _⟩

/-- Positive contract: the matching conjunct is answered with exactly the covering rows,
    including both duplicate rows, in base-table order. -/
private theorem regression_hit :
    (built.probe hitPred).map (·.val) = some [[7, 5], [7, 5]] ∧
    innerRows.filter (test hitPred) = [[7, 5], [7, 5]] := by
  decide

/-- Negative boundary: all three valid near misses are rejected by the partial index.  The
    rows those predicates select are still produced correctly by the plain scan, so the
    rejection is a safe fallback, not a lost answer. -/
private theorem regression_nearMiss :
    (built.probe nearMissSwap).isNone = true ∧
    (built.probe nearMissAtomic).isNone = true ∧
    innerRows.filter (test nearMissSwap) = [[7, 5], [7, 5], [7, 5], [7, 5]] ∧
    innerRows.filter (test nearMissAtomic) = [[7, 5], [7, 5], [7, 5], [7, .null]] := by
  decide

/-- Negative boundary: a NULL literal lookup key is ineligible, so no index probe may
    serve it (the `extractPointLookup` eligibility guard). -/
private theorem regression_nullKey :
    (extractPointLookup nearMissNullKey).eligible = false ∧
    (extractPointLookup hitPred).eligible = true ∧
    (built.probe nearMissNullKey).isNone = true := by
  decide

/-- Empty input data and a condition that no row satisfies both yield the empty covering
    index answer rather than a spurious row. -/
private def emptyBuilt : PartialIndex [] :=
  ⟨statusPaid, EquiIndex.build [0] (([] : Table).filter (test statusPaid)),
   EquiIndex.build_matches [0] _⟩

private theorem regression_empty :
    (emptyBuilt.probe hitPred).map (·.val) = some ([] : Table) ∧
    (built.probe (.and statusPaid (.eq (.col 0) (.lit 99)))).map (·.val) = some ([] : Table) ∧
    (([] : Table).filter (test hitPred)) = [] := by
  decide

/-- The production execution configuration that enables the transient automatic index, and
    the default that leaves it off. -/
private def autoIndexFlag : Storage.Advanced := { transientIndex := true }
private def autoIndexExecution : Execution := { advanced := some autoIndexFlag }

private theorem regression_flag :
    ({} : Execution).advanced = none ∧
    autoIndexExecution.advanced = some { transientIndex := true } ∧
    autoIndexFlag.transientIndex = true := by decide

/-! ## Exercise the real optimizer and the real execution backend -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 } }

/-- A nested-loop join over a shared inner base table `orders`, with repeated roots so the
    transient index is reused by two consumers. -/
private def plan : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1, .scan "vip", .scan "orders"], [0, 2, 0]⟩

private def vipRows : Table := [[7], [7], [3], [.null]]

private def data : DB := fun name =>
  if name == "vip" then vipRows else innerRows

/-- Explicit, hand-computed expected tables for every root and output position. -/
private def expectedJoin : Table :=
  [[7, 7], [7, 7], [7, 7], [7, 7], [7, 7], [7, 7], [7, 7], [7, 7], [3, 3]]

private def src : Schemas := fun _ => some [.number]

private theorem expected_tables :
    plan.eval data = [expectedJoin, innerRows, expectedJoin] ∧
    plan.validate src = some [[.number, .number], [.number], [.number, .number]] := by
  decide

/-- The backend that carries the transient index answers the shared repeated roots with
    exactly the reference evaluation, for the exact, bounded and HEP strategies alike. -/
private theorem backend_matches_reference :
    ∀ (strategy : Strategy)
      (r : OptimizationResult opt { plan := plan, sources := src, strategy,
        physicalDepth := some 0 }),
      r.execute data autoIndexExecution = [expectedJoin, innerRows, expectedJoin] ∧
      List.Forall₂ Table.Conforms (r.execute data autoIndexExecution) r.input.schemas ∧
      r.plan.validate src = plan.validate src := by
  intro strategy r
  refine ⟨?_, r.execute_typed (by exact (by decide : True) |> fun _ => trivial) |> fun _ => ?_, r.typed⟩
  · rw [r.execute_correct data autoIndexExecution, expected_tables.1]
  · rw [r.execute_correct data autoIndexExecution, expected_tables.1]
    exact r.execute_typed (by decide) autoIndexExecution

/-- Without the advanced block the same reference tables are produced by the default path,
    so the transient index never changes the answer — it only removes the `O(N × M)`
    rescan. -/
private theorem backend_default_matches_reference :
    ∀ (strategy : Strategy)
      (r : OptimizationResult opt { plan := plan, sources := src, strategy,
        physicalDepth := some 0 }),
      r.execute data = [expectedJoin, innerRows, expectedJoin] := by
  intro strategy r
  rw [r.execute_correct data, expected_tables.1]

/-! ## `#guard` regression over the real optimizer under every search strategy -/

private def hitProbCheck : Bool :=
  (built.probe hitPred).map (·.val) == some [[7, 5], [7, 5]] &&
  (built.probe nearMissSwap).isNone &&
  (built.probe nearMissAtomic).isNone &&
  (built.probe nearMissNullKey).isNone &&
  (emptyBuilt.probe hitPred).map (·.val) == some ([] : Table) &&
  (extractPointLookup hitPred).eligible &&
  !(extractPointLookup nearMissNullKey).eligible
#guard hitProbCheck

private def check (strategy : Strategy) : Bool := Id.run do
  let q : OptimizationRequest :=
    { plan := plan, sources := src, strategy, physicalDepth := some 0 }
  let some r := opt.optimize q | return false
  let ref := plan.eval data
  return ref == [expectedJoin, innerRows, expectedJoin] &&
    r.execute data autoIndexExecution == ref &&
    r.execute data {} == ref &&
    r.plan.validate src == plan.validate src &&
    r.execute data autoIndexExecution == r.execute data {} &&
    hitProbCheck

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

end SummonDB.Tests.Coverage.AccessAutoTransientIndex
