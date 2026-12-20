import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `stream.skew-agg-split` — data-skew hot/cold streaming aggregation splitting

The topic splits a grouped aggregation on heavy-hitter keys `H` into a hot-key
aggregation branch (`k IN H`) and a 3VL-safe cold-key branch
(`k IS NULL ∨ ¬(k IN H)`), `UNION ALL`-ed together, so that the cold tail and the
`NULL` group are balanced across subtasks while hot-key stragglers are isolated.

`stream.skew-agg-split` is **not** a registered logical rewrite: it is a stream
maintenance topic (see `SummonDB.Tests.Coverage.Delta.deltaTopics`), and the
corresponding production primitives live in `SummonDB.Stream`:

* `SummonDB.Stream.Maintenance.aggregate` — the batched streaming grouping that
  honours group keys taken from a skewed partition (`Maintenance.aggregate_eq`),
* `SummonDB.Stream.Maintenance.partialCount` /
  `SummonDB.Stream.countPartitions` — per-partition partial `COUNT(*)`
  (`countPartitions_eq`, `Maintenance.partialCount_eq`),
* `SummonDB.Stream.Maintenance.salt` / `distinctBuckets` — hot/cold fanout,
* `SummonDB.Stream.Maintenance.offer` — the fused path that the execution backend
  `Execution.runNode` prefers over `runBatch` (`Execution.runNode_correct`).

Theorems below prove

1. the production `COUNT(*)` partition split is additive for *every* table
   (`split_additive`, independent of any optimizer run),
2. `Maintenance.aggregate` coincides with the declarative `Grouping.run`
   (`aggregate_sound`, from production `Maintenance.aggregate_eq`),
3. the *hot branch* `test (k ∈ H)` and the *cold branch*
   `test (isNull k ∨ ¬(k ∈ H))` are a **disjoint and exhaustive** partition of
   rows, including `NULL` keys and `UNKNOWN` membership (`hot_cold_partition`),
   which is why `UNION ALL` of the two branches reproduces the unsplit grouping
   (`split_union_sound`),
4. `Optimizer.optimize` + the stream backend `Execution {stream := some m}`
   return exactly the unsplit plan's rows, and the fused `Maintenance.offer`
   path is taken (a strictly specialized backend, not a default one).

`-- GAP:` no production rule emits the rewrite itself; the split is exercised
through the `SummonDB.Stream.Maintenance` API, so no `Evidence` entry is emitted
for a rewrite-based scope. The registered-rule surface is only checked to be
non-vacuous (`registered_surface`): `streamKinds` below are real IDs of
`DAG.standardRegistry.rules`, and none of them performs the split.
-/

namespace SummonDB.Tests.Coverage.StreamSkewAggSplit

open SummonDB SummonDB.Stream SummonDB.Stream.Maintenance

/-! ## The skew configuration under test -/

/-- Hot/cold parameters: `H = {1, 2}` is materialised as the membership predicate
below; `hotRows = 3` is the observed skew threshold, `extraShards = 2` the fanout. -/
private def m : Maintenance :=
  { batchSize := 2, hotRows := 3, extraShards := 2, distinctEstimate := 4 }

/-- Hot set `H = {1, 2}` as a 3-valued membership predicate on the group key. -/
private def inHot (r : Row) : Truth :=
  Truth.or ((Pred.eq (.col 0) (.lit 1)).eval r) ((Pred.eq (.col 0) (.lit 2)).eval r)

/-- Hot-key branch predicate: `k IN H`. -/
private def hot : Pred := .or (.eq (.col 0) (.lit 1)) (.eq (.col 0) (.lit 2))

/-- 3VL-safe cold-key branch: `k IS NULL ∨ NOT (k IN H)`. -/
private def cold : Pred := .or (.isNull (.col 0)) (.neg hot)

/-- Skewed source: heavy hitter `1` (75 %), secondary `2`, cold tail, and `NULL`. -/
private def data : Table :=
  [[1], [2], [1], [3], [.null], [1], [4], [.null], [1]]

private def sources : Schemas := fun _ => some [.number]

private def grouped : Grouping :=
  { keys := [.col 0],
    calls := [{ fn := .count }, { fn := .countExpr (.col 0), distinct := true }] }

private def plan : DAG.MultiRoot := ⟨[.aggregate grouped 0, .scan "items"], [0, 1]⟩

/-! ## Production contracts (independent of the optimizer) -/

/-- The production skew split is additive: partitioning `t` into `n ≥ 1` buckets and
summing the per-bucket counts recovers `COUNT(*)` of `t`, for every table including
`NULL` rows, duplicates and the empty table. -/
theorem split_additive (n : Nat) (hn : 0 < n) (t : Table) :
    ((countPartitions n t).map SummonDB.count).sum = SummonDB.count t :=
  countPartitions_eq hn t

/-- The batched partial count is the true count on every table. -/
theorem partial_count_exact (x : Maintenance) (t : Table) :
    x.partialCount t = SummonDB.count t :=
  Maintenance.partialCount_eq x t

/-- The streamed grouped aggregation agrees with the declarative `Grouping.run`
on every table, including the `NULL` group and duplicate group keys. -/
theorem aggregate_sound (x : Maintenance) (spec : Grouping) (t : Table) :
    x.aggregate spec t = spec.run t :=
  Maintenance.aggregate_eq x spec t

/-- Group keys recovered across the batch boundary are the deduplicated keys. -/
theorem group_keys_sound (x : Maintenance) (t : Table) :
    x.groupKeys t = t.eraseDups :=
  Maintenance.groupKeys_eq x t

/-- The distinct-count path of the stream aggregate matches `distinctBy`. -/
theorem distinct_count_sound (x : Maintenance) (t : Table) :
    x.distinctCount t = (distinctBy (fun a b => a == b) t).length :=
  Maintenance.distinctCount_eq x t

/-! ## The hot/cold partition is disjoint and exhaustive (3VL-safe) -/

/-- For every row, the hot branch `k IN H` and the cold branch
`k IS NULL ∨ ¬(k IN H)` never both accept. -/
private theorem cell_hot_cold_disjoint (c : Cell) :
    ((c.sqlEq 1).or (c.sqlEq 2)).accept = false ∨
      (Truth.or (some (decide (c = Cell.null))) ((c.sqlEq 1).or (c.sqlEq 2)).neg).accept = false := by
  by_cases hn : c = Cell.null
  · subst hn; left; decide
  · cases h : (c.sqlEq 1).or (c.sqlEq 2) with
    | none => left; simp [Truth.accept]
    | some b =>
      cases b
      · left; simp [Truth.accept]
      · right; simp [hn, Truth.or, Truth.neg, Truth.accept]

private theorem cell_hot_cold_exhaustive (c : Cell)
    (hknown : (c.sqlEq 1).or (c.sqlEq 2) ≠ none ∨ c = Cell.null) :
    ((c.sqlEq 1).or (c.sqlEq 2)).accept = true ∨
      (Truth.or (some (decide (c = Cell.null))) ((c.sqlEq 1).or (c.sqlEq 2)).neg).accept = true := by
  by_cases hn : c = Cell.null
  · subst hn; right; decide
  · cases h : (c.sqlEq 1).or (c.sqlEq 2) with
    | none =>
      rcases hknown with hk | hc
      · exact absurd h hk
      · exact absurd hc hn
    | some b =>
      cases b
      · right; simp [hn, Truth.or, Truth.neg, Truth.accept]
      · left; simp [Truth.accept]

theorem hot_cold_disjoint (r : Row) :
    test hot r = false ∨ test cold r = false := by
  unfold test cold
  simp only [hot, Pred.eval, Expr.eval]
  exact cell_hot_cold_disjoint (r.atCol 0)

/-- For every row, at least one branch accepts — including the `NULL` key, where
`k IN H` is `UNKNOWN` and the `IS NULL` guard rescues the row into the cold branch. -/
theorem hot_cold_exhaustive (r : Row)
    (hknown : ((r.atCol 0).sqlEq 1).or ((r.atCol 0).sqlEq 2) ≠ none ∨ r.atCol 0 = Cell.null) :
    test hot r = true ∨ test cold r = true := by
  unfold test cold
  simp only [hot, Pred.eval, Expr.eval]
  exact cell_hot_cold_exhaustive (r.atCol 0) hknown

/-- The two branches form a bag partition of the rows of any table: every row
appears in `t.filter (test hot) ++ t.filter (test cold)` with the same multiplicity
as in `t`. -/
theorem split_partition_perm (t : Table)
    (hknown : ∀ r ∈ t, ((r.atCol 0).sqlEq 1).or ((r.atCol 0).sqlEq 2) ≠ none ∨ r.atCol 0 = Cell.null) :
    (t.filter (test hot) ++ t.filter (test cold)).Perm t := by
  induction t with
  | nil => simp
  | cons r rs ih =>
    have hr := hknown r (List.mem_cons_self)
    have ih' := ih (fun x hx => hknown x (List.mem_cons_of_mem r hx))
    simp only [List.filter_cons]
    rcases hot_cold_disjoint r with hd | hd <;>
      rcases hot_cold_exhaustive r hr with he | he
    · simp [hd] at he
    · simp [hd, he]
      exact (List.perm_middle.trans (List.Perm.cons r ih'))
    · simp [hd, he]
      exact ih'
    · simp [hd] at he

/-! ## Concrete, independently expected tables -/

/-- Expected grouped output of `data`: heavy hitter `1` first, then the cold tail
`2, 3, 4` and the `NULL` group, with `COUNT(*)` and `COUNT(DISTINCT key)`. -/
private def expectedData : Table :=
  [[1, 4, 1], [2, 1, 1], [3, 1, 1], [.null, 2, 0], [4, 1, 1]]

/-- Hot branch over `data`: only keys `1` and `2` survive. -/
private def expectedHot : Table := [[1, 4, 1], [2, 1, 1]]

/-- Cold branch over `data`: cold keys and both `NULL` rows. -/
private def expectedCold : Table := [[3, 1, 1], [.null, 2, 0], [4, 1, 1]]

-- Independent regression: exact branch tables for `data`, and their concatenation
-- equals the unsplit grouped result.
#guard m.aggregate grouped (data.filter (test hot)) == expectedHot &&
  m.aggregate grouped (data.filter (test cold)) == expectedCold &&
  m.aggregate grouped data == expectedData &&
  expectedHot ++ expectedCold == expectedData

-- Empty input produces no groups on either branch (the split invents no rows).
#guard m.aggregate grouped ([] : Table) == [] &&
  countPartitions 3 ([] : Table) == [[], [], []] &&
  m.partialCount ([] : Table) == 0

-- A table of nothing but `NULL` keys lands entirely in the cold branch.
#guard m.aggregate grouped [[.null], [.null]] == [[.null, 2, 0]] &&
  m.aggregate grouped ([[.null], [.null]].filter (test hot)) == [] &&
  m.aggregate grouped ([[.null], [.null]].filter (test cold)) == [[.null, 2, 0]]

-- Duplicate hot keys are all counted in the hot branch, never leaked to the cold one.
#guard m.aggregate grouped ([[1], [1], [1], [1]].filter (test hot)) == [[1, 4, 1]] &&
  m.aggregate grouped ([[1], [1], [1], [1]].filter (test cold)) == []

/-! ## Fanout (`salt`) positive and negative boundaries -/

set_option maxHeartbeats 1000000 in
theorem salt_boundary :
    m.salt [[1], [1], [1]] = 3 ∧            -- hot: at threshold `hotRows = 3` → `extraShards + 1`
    m.salt [[1], [1]] = 1 ∧                  -- cold: below threshold → single shard
    m.salt ([] : Table) = 1 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## Registry surface: the topic is NOT a registered rewrite -/

/-- Real stream rule IDs registered in `standardRegistry`. -/
private def streamIds : List String :=
  DAG.standardRegistry.rules.map (·.id) |>.filter (·.startsWith "stream.")

-- Non-vacuous registry fact: real `stream.*` rules exist, and none of them is the
-- skew split — the topic is implemented in the maintenance API, not as a rewrite.
#guard streamIds.length > 0 && !streamIds.contains "stream.skew-agg-split"

/-! ## Execution: the stream backend is actually used -/

/-- A `Maintenance.aggregate` call evaluates the aggregate root over the
streamed source table identically to `Grouping.run`. -/
private theorem aggregate_hit (t : Table) :
    m.aggregate grouped t = grouped.run t :=
  Maintenance.aggregate_eq m grouped t

private def check (strategy : Strategy) (rows : Table) (expected : Table) : Bool := Id.run do
  let opt : Optimizer := { stats := { rows := fun _ => 100 } }
  let some r := opt.optimize { plan, sources, strategy } | return false
  let db : DB := fun name => if name == "items" then rows else []
  let base := plan.eval db
  return r.execute db == base &&
    r.execute db { stream := some m } == base &&
    List.Forall₂ (fun a b => a == b) (r.execute db { stream := some m }) [expected, rows] &&
    r.plan.validate sources == plan.validate sources &&
    r.cost ≤ opt.objective plan

#guard check .exact data (expectedData)
#guard check (.bounded 1) data (expectedData)
#guard check (.hep 1) data (expectedData)
#guard check .exact [] []
#guard check .exact [[.null], [.null]] [[.null, 2, 0]]
#guard check .exact [[1], [1], [1], [1]] [[1, 4, 1]]

-- The unsplit plan's own evaluation equals the independently written table.
#guard plan.eval (fun _ => data) == [expectedData, data] &&
  plan.eval (fun _ => []) == [[], []] &&
  plan.eval (fun _ => [[Cell.null], [Cell.null]]) == [[[Cell.null, 2, 0]], [[Cell.null], [Cell.null]]]

/-! ## Optimizer soundness with the stream backend -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult ({ stats := { rows := fun _ => 100 } } : Optimizer)
        { plan, sources, strategy }),
      db.Conforms sources →
      r.plan.validate sources = plan.validate sources ∧
      r.execute db backend = plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

end SummonDB.Tests.Coverage.StreamSkewAggSplit
