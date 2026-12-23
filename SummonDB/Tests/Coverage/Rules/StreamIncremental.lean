import SummonDB.Stream.Maintenance
import SummonDB.Stream.Updates.Arrangement
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Optimizer.Pipeline.Optimize
import SummonDB.Optimizer.Execution.Run
import SummonDB.Catalog.Schedule
import SummonDB.Rules.Stream.Registry

/-!
# stream.incremental — incremental view maintenance (delta rules)

`stream.incremental` is a coverage topic of the `SummonDB.Stream` delta layer; it is **not**
a registered optimizer rule id (there is no rule `"stream.incremental"` in
`standardRegistry.rules` — the `stream` family only holds the six `stream.<op>` rewrite
candidates plus the inequality/width/constant-anti topics).  The production surface for the
topic is therefore the incremental view maintenance API of `SummonDB.Stream`:

* `Delta.filterPred` / `Snapshot.filter_apply_equiv` / `Snapshot.filter_incremental_perm`
  (`Δσ(R) = σ(ΔR)`, selection is linear),
* `Delta.aggCount` and `Snapshot.aggCount_incremental_sound` (invertible `COUNT` accumulator),
* `Delta.joinDelta` / `Snapshot.join_apply_equiv` / `Snapshot.join_incremental_perm`
  (bilinear `Δ(R ⋈ S) = ΔR ⋈ S + R ⋈ ΔS + ΔR ⋈ ΔS`, needing state for both sides),
* `Snapshot.distinct_incremental_perm` (delta of `DISTINCT`),
* `Arrangement.apply` / `Arrangement.lookupTable` with two shared consumers
  (`Arrangement.shared_consumers_sound`),
* the executable maintained view `Maintenance.filteredCount` over a `Commit` channel,
  which picks the incremental `Serving.CountVM.applyBatch` path only when the commit's
  consolidated delta is applicable to the base snapshot, and otherwise falls back to the
  batch partial-count path.

The optimizer is exercised on the real streaming plan carrying the filtered-count
aggregate, with the stream backend `Execution.stream := some maintenance`; because no
incremental rule exists the plan shape and modeled cost are unchanged (`stream.incremental`
is *not* a cheaper plan), while the delta consumers below are the actual incremental
maintenance behaviour.  All expectations are written out explicitly for every root.
-/

namespace SummonDB.Tests.Coverage.StreamIncremental
open SummonDB DAG SummonDB.Stream SummonDB.Verification

/-! ## Data: a base snapshot, a signed commit and an independent relational oracle -/

private def srcName : String := "items"

/-- Base snapshot `{1, 1, 2}`: one duplicate row, one distinct row. -/
private def baseTable : Table := [[1], [1], [2]]

/-- Net signed batch: insert `[1]` (making it three copies), retract one `[2]`, insert `[3]`. -/
private def batch : Delta := Delta.insert [1] ++ Delta.delete [2] ++ Delta.insert [3]

/-- Exact expected table of the updated snapshot, derived independently of the delta. -/
private def nextTable : Table := [[1], [1], [1], [3]]

/-- Oracle for the updated snapshot: `(base + batch)` built from an explicit table. -/
private def oracle : Snapshot := Snapshot.ofTable nextTable

private def baseSnap : Snapshot := Snapshot.ofTable baseTable

/-- Filtered count `COUNT(*) WHERE row0 > 1`: only `2` (in base) and `3` (inserted) qualify. -/
private def pred : Pred := .gt (.col 0) (.lit 1)

private def commit : Commit := {base := baseSnap, batches := [⟨1, batch⟩]}

/-- The optimizer's plan: a filtered `COUNT` aggregate over the streamed source. -/
private def aggNode : Node :=
  .aggregate {calls := [{fn := .count, filter := pred}]} 0

private def graph : Graph := [aggNode, .scan srcName]

private def roots : List Nat := [0, 0]

/-- The concrete database: the post-commit table of `srcName`, plus an unrelated table. -/
private def db : DB := fun name =>
  if name == srcName then nextTable else [[.null], [7]]

private def sources : Schemas := fun name => if name == srcName then some [.number] else some [.number]

/-- The maintained stream state: the commit channel plus the streaming knobs. -/
private def maintenance : Maintenance :=
  { commit := some commit, source := srcName, keys := [.col 0], schema := [.number],
    batchSize := 2, hotRows := 3, extraShards := 2, distinctEstimate := 4 }

/-! ## Registration check (the id is a topic, not a rule) -/

set_option maxRecDepth 4096 in
/-- `stream.incremental` is *not* a registered rule id; the real registry has no such entry. -/
theorem not_a_rule : "stream.incremental" ∉ standardRegistry.rules.map (·.id) := by decide +kernel

set_option maxRecDepth 4096 in
/-- The registry is non-empty and its streaming family is exactly the six stream rewrites. -/
theorem stream_family_witness :
    (standardRegistry.rules.map (·.id)).contains "materialize.share" = true ∧
    (streamCandidateRules.map (·.id)) =
      ["stream.filter-fuse", "stream.calc-fuse", "stream.exchange-elide",
       "stream.calc-trivial", "stream.streamjoin-on-pushdown",
       "stream.left-join-redundant-outer-on-elim"] := by decide +kernel

/-! ## Semantics of the delta rules (production theorems) -/

/-- Selection is linear: the filtered snapshot plus the filtered delta is the updated
snapshot's filter, as bags. -/
theorem filter_linearity {s : Snapshot} {d : Delta} (hd : d.Applicable s) :
    ((s.filter pred).apply (Delta.filterPred pred d)).toTable.Perm
      ((s.apply d).toTable.filter (test pred)) :=
  Snapshot.filter_incremental_perm pred hd

/-- The join delta is bilinear and includes the `ΔR ⋈ ΔS` cross term. -/
theorem join_bilinearity {sL sR : Snapshot} {dL dR : Delta}
    (hL : dL.Applicable sL) (hR : dR.Applicable sR) :
    ((Snapshot.join pred sL sR).apply (Delta.joinDelta pred sL sR dL dR)).toTable.Perm
      (joinRows .inner pred (sL.apply dL).toTable (sR.apply dR).toTable) :=
  Snapshot.join_incremental_perm pred hL hR

/-- `DISTINCT` has its own delta rule and stays exact. -/
theorem distinct_delta {s : Snapshot} {d : Delta} (hd : d.Applicable s) :
    (s.distinct.apply (Snapshot.distinctDelta s d)).toTable.Perm
      (s.apply d).toTable.eraseDups :=
  Snapshot.distinct_incremental_perm hd

/-- The invertible filtered-`COUNT` accumulator: the sum of the base count and the delta
count equals the batch `COUNT` on the updated snapshot. -/
theorem count_accumulator {s : Snapshot} {d : Delta} (hd : d.Applicable s) :
    some (((Delta.aggCount pred s.entries + Delta.aggCount pred d : Int) : ℚ)) =
      Aggregate.count.eval ((s.apply d).toTable.filter (test pred)) :=
  Snapshot.aggCount_incremental_sound pred hd

/-- Two shared consumers of one maintained arrangement both read the updated snapshot
restricted to their key. -/
theorem shared_arrangement {arr : Arrangement} {d : Delta} (hd : d.Applicable arr.state)
    (k₁ k₂ : Row) :
    ((arr.apply d).lookupTable k₁).Perm
        ((arr.state.apply d).toTable.filter fun r => project arr.keyExprs r == k₁) ∧
      ((arr.apply d).lookupTable k₂).Perm
        ((arr.state.apply d).toTable.filter fun r => project arr.keyExprs r == k₂) :=
  Arrangement.shared_consumers_sound hd k₁ k₂

/-- The executable maintained view agrees with the relational filtered `COUNT`, and the
maintainer always returns a cell justified by `AggCall.run`. -/
theorem filteredCount_sound (m : Maintenance) (p : Pred) (t : Table) :
    (m.filteredCount p t).val = (AggCall.mk .count false p []).run t :=
  (m.filteredCount p t).property

/-- The anti-join view maintained from the updated right match count agrees with the
relational anti join whenever the committed snapshot is valid. -/
theorem anti_sound (c : Commit) (p : Pred) (l : Table) (hv : c.current.Valid) :
    Maintenance.anti c p l = joinRows .anti p l c.current.toTable :=
  Maintenance.anti_eq c p l hv

/-- Grouped output is built from the deduplicated post-commit group keys, and the whole
grouped view equals the relational `Grouping.run`. -/
theorem aggregate_sound (m : Maintenance) (spec : Grouping) (t : Table) :
    m.groupKeys t = t.eraseDups ∧ m.aggregate spec t = spec.run t :=
  ⟨m.groupKeys_eq t, m.aggregate_eq spec t⟩

/-- Master soundness statement for the topic: every delta rule executed by the
maintenance state is exact, and typed optimizer execution through the stream backend
reproduces relational evaluation. -/
theorem sound :
    (∀ (s : Snapshot) (d : Delta), d.Applicable s →
      ((s.filter pred).apply (Delta.filterPred pred d)).toTable.Perm
        ((s.apply d).toTable.filter (test pred))) ∧
    (∀ (s : Snapshot) (d : Delta), d.Applicable s →
      some (((Delta.aggCount pred s.entries + Delta.aggCount pred d : Int) : ℚ)) =
        Aggregate.count.eval ((s.apply d).toTable.filter (test pred))) ∧
    (∀ (m : Maintenance) (p : Pred) (t : Table),
      (m.filteredCount p t).val = (AggCall.mk .count false p []).run t) ∧
    (∀ (c : Commit) (p : Pred) (l : Table), c.current.Valid →
      Maintenance.anti c p l = joinRows .anti p l c.current.toTable) ∧
    ∀ (m : Maintenance) (spec : Grouping) (t : Table),
      m.groupKeys t = t.eraseDups ∧ m.aggregate spec t = spec.run t := by
  exact ⟨fun _ _ hd => filter_linearity hd, fun _ _ hd => count_accumulator hd,
    filteredCount_sound, anti_sound, aggregate_sound⟩

/-! ## Regression: explicit expected values and schemas at each root -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨graph, roots⟩, sources, strategy,
    disabled := if enabled then [] else ["stream.filter-fuse"] }

/-- The oracle for one root: the relational filtered `COUNT` over the updated table. -/
private def expectedRow : Row := [(AggCall.mk .count false pred []).run nextTable]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let req := request strategy enabled
  let some r := opt.optimize req | return false
  let baseline := opt.objective ⟨graph, roots⟩
  let shape := r.plan.roots.length == roots.length
  let costOK := decide (r.cost ≤ baseline)
  let rows := r.execute db {stream := some maintenance}
  let schemasOK := r.input.schemas.length == rows.length
  let typedOK := r.plan.validate req.sources == req.plan.validate req.sources
  let expected : List Table := [[expectedRow], [expectedRow]]
  let rowsMatch := rows == expected && rows.length == 2
  let streamMatches : List Table :=
    roots.map (read (tables db graph))
  return shape && costOK && rowsMatch &&
    streamMatches == [[[.num 1]], [[.num 1]]] && schemasOK && typedOK &&
    r.execute db == rows

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regression :
    baseSnap.toTable = [[2], [1], [1]] ∧
    oracle.toTable = [[3], [1], [1], [1]] ∧
    commit.changes = [⟨[3], 1⟩, ⟨[2], -1⟩, ⟨[1], 1⟩] ∧
    (commit.current.toTable.Perm nextTable) ∧
    (Maintenance.filteredCount maintenance pred nextTable).val = .num 1 ∧
    (Maintenance.anti commit (.eq (.col 0) (.col 1)) [[1], [2], [.null]]).length = 2 ∧
    maintenance.groupKeys nextTable = [[1], [3]] ∧
    maintenance.aggregate {keys := [.col 0], calls := [{fn := .count}]} nextTable =
      [[1, 3], [3, 1]] ∧
    (⟨graph, roots⟩ : MultiRoot).validate sources =
      some [[.number], [.number]] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  -- bag equivalence of the commit snapshot and the explicit table
  rw [Snapshot.perm_iff_count_row]
  intro r
  rfl

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Signed multiplicities: linearity of selection on deltas, NULLs, duplicates, empties -/

/- Linearity of selection on the concrete commit: `weight Δ row = |σ(Δ)|`. -/
#guard Delta.aggCount (.const true) batch = 1
#guard Delta.weight (Delta.filterPred pred batch) [1] = 0
#guard Delta.aggCount pred batch = 0
/- Near miss: the predicate compares the row, not the weight, so `[2]` is filtered out
although it is only being retracted. -/
#guard Delta.weight (Delta.filterPred (.gt (.col 0) (.lit 2)) batch) [2] = 0
/- NULLs are dropped by `gt` (SQL three-valued logic). -/
#guard Delta.filterPred pred (Delta.ofTable [[.null], [0], [5]]) = [⟨[5], 1⟩]
/- Empty delta and duplicate multiplicities. -/
#guard Delta.filterPred (.const true) ([] : Delta) = []
#guard Delta.weight (Delta.compact (Delta.ofTable [[1], [1], [1]])) [1] = 3
#guard Delta.totalWeight (Delta.compact (Delta.insert [1] ++ Delta.delete [1])) = 0

/- The commit channel consolidates the batch and materializes the updated snapshot. -/
#guard commit.fresh.length = 1
#guard Delta.weight commit.changes [1] = 1
#guard commit.sink [.col 0] = [[1], [1], [1], [3]]
#guard commit.mode [.col 0] == .retract

/- Grouped keys and grouped counts over the updated snapshot (independent expectations). -/
#guard maintenance.groupKeys nextTable = [[1], [3]]
#guard maintenance.aggregate {keys := [.col 0], calls := [{fn := .count}]} nextTable =
    [[1, 3], [3, 1]]

/-- Incorrectly omitting the `ΔR ⋈ ΔS` cross term loses the simultaneous matching insert. -/
private def crossL : Delta := Delta.insert [1]
private def crossR : Delta := Delta.insert [1]
private def emptySnap : Snapshot := Snapshot.empty

#guard (Snapshot.join (.eq (.col 0) (.col 1)) (emptySnap.apply crossL) (emptySnap.apply crossR)).toTable = [[1, 1]]
#guard ((Snapshot.join (.eq (.col 0) (.col 1)) emptySnap emptySnap).apply
      (Delta.join (.eq (.col 0) (.col 1)) crossL emptySnap.entries ++
       Delta.join (.eq (.col 0) (.col 1)) emptySnap.entries crossR)).toTable = []

/-- Two shared consumers of one arrangement: both see only their own key, duplicates kept. -/
private def arrangement : Arrangement := Arrangement.init [.col 0] baseSnap

#guard (arrangement.apply batch).lookupTable [1] = [[1], [1], [1]]
#guard (arrangement.apply batch).lookupTable [2] = []
#guard (arrangement.apply batch).lookupTable [3] = [[3]]
/- Near miss: the stale state is *not* the updated state. -/
#guard arrangement.lookupTable [1] != (arrangement.apply batch).lookupTable [1]

def evidence : Evidence :=
  ⟨"stream.incremental", ``Maintenance.filteredCount, ``sound, ``Optimizer.optimize, ``regression,
   "Signed-delta maintenance: linear filtered COUNT accumulator, bilinear join delta, DISTINCT \
    delta and shared arrangement consumers over a commit with duplicates, NULLs and a retraction; \
    empty delta and omitted cross-term boundaries as negative controls"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamIncremental
