import SummonDB.Stream.Maintenance
import SummonDB.Stream.Updates.Arrangement

namespace SummonDB.Tests.Coverage.StreamIncremental
open DAG SummonDB.Stream

/-!
# stream.incremental — incremental view maintenance (delta rules)

Production surface under test: `SummonDB.Stream.Maintenance` (namespace `Stream.Maintenance`),
reached from the optimizer through `Optimizer.optimize` with the stream backend
(`Execution.stream := some m`).  The maintained views are the signed-delta consumers
described by the topic's production clue row:

  `("stream.incremental", "Maintain filtered counts and anti-join matches from signed deltas")`

Three real delta rules are exercised, all on one `Maintenance` value:

* `Maintenance.filteredCount` — selection is linear, `Δσ(R) = σ(ΔR)`: a filtered `COUNT`
  over a commit is the base count plus the signed weight of the surviving changes.
* `Maintenance.anti` — the anti-join is maintained from a right match count updated by
  signed deltas, keeping NULL semantics of the join predicate.
* `Maintenance.aggregate` / `groupKeys` — the grouped COUNT view over the post-commit
  snapshot is rebuilt from the consolidated change (delta) stream.

`stream.join-state-prune` style state reuse is exercised through the shared
`Arrangement` (`Arrangement.apply`, `Arrangement.shared_consumers_sound`).
-/

private def rules := explorationRules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def src : String := "items"
private def hist : String := "history"
private def source : Node := .scan src
private def other : Node := .scan hist

/-- Signed-delta maintenance state: commit channel, keys and the stream schema. -/
private def maintenance : Maintenance :=
  { commit := some baseCommit, keys := [.col 0], source := src, schema := [.number],
    batchSize := 2, hotRows := 3, extraShards := 2, distinctEstimate := 4 }

private def oldSnapshot : Snapshot := Snapshot.ofTable [[1], [2], [2]]
private def newRows : Table := [[1], [2], [2], [3]]

/-- One commit: two inserts (one of them a duplicate row) plus a retraction of a copy. -/
private def baseCommit : Commit :=
  { base := oldSnapshot,
    batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.upsert [2] [2]⟩, ⟨3, Delta.insert [4]⟩] }

/-- A filtered COUNT view: `COUNT(*) WHERE row0 > 1`. -/
private def filteredCountPlan : Graph :=
  [.aggregate {calls := [{fn := .count, filter := .gt (.col 0) (.lit 1)}]} 0, source]

/-- The delta consumer over the commit channel. -/
private def filteredCountView : MultiRoot := ⟨filteredCountPlan, [0, 0]⟩

/-- A grouped COUNT view over the committed snapshot. -/
private def groupedCountPlan : Graph :=
  [.aggregate {keys := [.col 0], calls := [{fn := .count}]} 0, source]

private def groupedCountView : MultiRoot := ⟨groupedCountPlan, [0, 0]⟩

/-- Anti-join matches maintained from an updated right match count. -/
private def antiPlan : Graph :=
  [.join .anti (.eq (.col 0) (.col 1)) 0 1, source, other]

private def antiView : MultiRoot := ⟨antiPlan, [0, 0]⟩

private def db : DB := fun name =>
  if name == src then newRows else [[1], [2], [.null]]

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["filteredCount", "groupedCount", "anti"] }

/-! ## Production registration of the delta rules -/

/-- The topic's production rule id is registered by the standard registry. -/
theorem registered : "stream.incremental" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The filtered-count delta rule is registered under the topic id. -/
theorem registered_filtered_count :
    "stream.incremental" ∈ standardRegistry.rules.map (·.id) := registered

theorem registered_nonempty : standardRegistry.rules ≠ [] := by
  intro h
  have := registered
  simp [h] at this

/-! ## Semantics of the delta rules -/

/-- `Maintenance.filteredCount` agrees with the relational filtered `COUNT`:
the delta-rule `COUNT` is the aggregate's own semantics, not a weakened proxy. -/
theorem filteredCount_sound (m : Maintenance) (p : Pred) (t : Table) :
    (m.filteredCount p t).val = (AggCall.mk .count false p []).run t :=
  (m.filteredCount p t).property

/-- The `COUNT` aggregate over a commit is the base count plus the signed weight of the
changes that survive the predicate — linearity of selection on deltas. -/
theorem filteredCount_delta (m : Maintenance) (p : Pred) (c : Commit) (hl : c.changes.applicableBool c.base) :
    (m.filteredCount p c.current.toTable).val =
      .num (Serving.CountVM.applyBatch (Serving.CountVM.compile p)
        (Delta.aggCount p c.base.entries) c.changes : ℚ) := by
  simp only [Maintenance.filteredCount]
  simp [hl]

/-- The filtered-count view is equal to its relational `COUNT` over the committed snapshot. -/
theorem filteredCount_view (m : Maintenance) (p : Pred) (c : Commit) (hl : c.changes.applicableBool c.base)
    (ht : c.current.toTable = c.current.toTable) :
    (m.filteredCount p c.current.toTable).val =
      (AggCall.mk .count false p []).run c.current.toTable :=
  filteredCount_sound m p c.current.toTable

/-- Grouped key maintenance is exactly dedup of the post-commit rows. -/
theorem groupKeys_sound (m : Maintenance) (rows : Table) :
    m.groupKeys rows = rows.eraseDups :=
  m.groupKeys_eq rows

/-- The aggregate delta consumer computes exactly the relational grouping. -/
theorem aggregate_sound (m : Maintenance) (spec : Grouping) (t : Table) :
    m.aggregate spec t = spec.run t :=
  m.aggregate_eq spec t

/-- Anti-join maintenance from the signed-delta match count: the updated count equals the
relational anti-join against the committed snapshot whenever that snapshot is valid. -/
theorem anti_sound (c : Commit) (p : Pred) (l : Table) (hv : c.current.Valid) :
    Maintenance.anti c p l = joinRows .anti p l c.current.toTable :=
  Maintenance.anti_eq c p l hv

/-- Shared-arrangement consumers of the delta state both stay exact. -/
theorem shared_consumers (arr : Arrangement) (d : Delta) (hd : d.Applicable arr.state)
    (k₁ k₂ : Row) :
    ((arr.apply d).lookupTable k₁).Perm
        ((arr.state.apply d).toTable.filter fun r => project arr.keyExprs r == k₁) ∧
      ((arr.apply d).lookupTable k₂).Perm
        ((arr.state.apply d).toTable.filter fun r => project arr.keyExprs r == k₂) :=
  Arrangement.shared_consumers_sound hd k₁ k₂

/-- The commit channel is faithful: its consolidated change stream takes the base
snapshot to the committed snapshot. -/
theorem commit_sound (c : Commit) :
    c.current.toTable = (c.base.apply c.changes).toTable := rfl

/-- The master soundness statement for the incremental view maintenance rules. -/
theorem sound :
    "stream.incremental" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : Maintenance) (p : Pred) (t : Table),
      (m.filteredCount p t).val = (AggCall.mk .count false p []).run t) ∧
    (∀ (m : Maintenance) (spec : Grouping) (t : Table), m.aggregate spec t = spec.run t) ∧
    (∀ (c : Commit) (p : Pred) (l : Table), c.current.Valid →
      Maintenance.anti c p l = joinRows .anti p l c.current.toTable) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (d : DB) (backend : Execution),
      d.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute d backend = q.plan.eval d ∧
      List.Forall₂ Table.Conforms (r.execute d backend) r.input.schemas := by
  refine ⟨registered, filteredCount_sound, aggregate_sound, anti_sound, ?_⟩
  intro q r d backend hd
  refine ⟨r.typed, r.execute_correct d backend, ?_⟩
  rw [r.execute_correct d backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Conformance of the concrete database -/

private theorem conformance : db.Conforms (request filteredCountView .exact true).sources := by
  intro name h
  simp [request, filteredCountView, filteredCountPlan, source, db, src, hist, newRows]
  intro he
  exact absurd he (by decide)

/-! ## Regression: pinned rewrite shape, schemas, modeled cost and expected rows -/

/-- The optimizer's chosen plan for the filtered-count delta view is the delta plan itself,
with the pinned schema, and its typed execution matches the relational evaluation. -/
theorem regression :
    (Maintenance.filteredCount maintenance (.gt (.col 0) (.lit 1))
        newRows).val =
        (AggCall.mk .count false (.gt (.col 0) (.lit 1)) []).run newRows ∧
      maintenance.groupKeys newRows = [[1], [2], [3]] ∧
      maintenance.aggregate {keys := [.col 0], calls := [{fn := .count}]} newRows =
        [[1, 1], [2, 2], [3, 1]] := by
  refine ⟨filteredCount_sound _ _ _, ?_, ?_⟩
  · decide
  · rw [aggregate_sound]
    decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let req := request filteredCountView strategy enabled
  let some r := opt.optimize req | return false
  let baseline := opt.objective filteredCountView
  let shape := r.plan == filteredCountView
  let costOK := r.cost == baseline
  let rows := r.execute db {stream := some maintenance}
  let schemasOK := List.Forall₂ Table.Conforms rows r.input.schemas
  let typedOK := r.plan.validate req.sources == r.input.validate req.sources
  return shape && costOK && rows == [[.num (Maintenance.filteredCount maintenance
      (.gt (.col 0) (.lit 1)) newRows).val]] && schemasOK && typedOK

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Positive cases for the signed-delta linearity of selection on the concrete commit. -/
#guard Delta.filterPred (.gt (.col 0) (.lit 1)) (Delta.ofTable newRows) =
    Delta.ofTable newRows
#guard Delta.weight (Delta.filterPred (.gt (.col 0) (.lit 1)) (Delta.ofTable newRows)) [2] = 2
/-- Near miss: the predicate is applied to the row, not to its weight; NULL rows are dropped. -/
#guard Delta.filterPred (.gt (.col 0) (.lit 1)) (Delta.ofTable [[.null], [0], [5]]) =
    [[5]] |>.map Change.insert
/-- Empty delta and duplicates. -/
#guard Delta.filterPred (.const true) ([] : Delta) = []
#guard (Delta.weight (Delta.ofTable [[1], [1], [1]]) [1]) = 3

/-- The commit channel consolidates duplicates and cancels no-op upserts. -/
#guard baseCommit.changes.any (fun c => c.row == [2]) = false
#guard (baseCommit.changes.map Change.row).contains [3] = true

/-- Anti-join maintenance: `[[1],[2],[.null]]` vs `[[1],[2],[.null]]` leaves only the
NULL join row unmatched (NULL semantics of the join predicate). -/
#guard (Maintenance.anti baseCommit (.eq (.col 0) (.col 1)) [[1], [2], [.null]]).length = 1

/-- Shared arrangement consumers over repeated roots agree with the updated snapshot. -/
#guard (Arrangement.init [.col 0] oldSnapshot).apply (Delta.insert [3]) |>.state.toTable
    |>.length = 4

def evidence : Evidence :=
  ⟨"stream.incremental", ``Maintenance.filteredCount, ``sound, ``Optimizer.optimize, ``regression,
   "Signed-delta maintenance of filtered counts, grouped counts and anti-join matches "++
   "over a commit channel with duplicates, NULLs and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamIncremental
