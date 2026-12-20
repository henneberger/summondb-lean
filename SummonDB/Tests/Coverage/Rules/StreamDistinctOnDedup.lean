import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

/-!
# `stream.distinct-on-dedup` — keyed stream deduplication (`1 row per partition key`)

-- GAP: this repository registers no rule with the topic id `stream.distinct-on-dedup`
-- (`"stream.distinct-on-dedup" ∉ standardRegistry.rules.map (·.id)` is proved below), and
-- there is no `FlinkPlan`/`trySplitDistinctOn` symbol in the tree. The card's *logical*
-- rewrite (PostgreSQL `SELECT DISTINCT ON` compiled into a deduplication operator) is
-- therefore not implemented and is deliberately **not** claimed here.

The real production primitive that implements the topic's *operator* is the keyed streaming
deduplication state `SummonDB.Stream.Serving.FirstBy` (`SummonDB/Stream/Refresh.lean`):
`ROW_NUMBER() OVER (PARTITION BY key ORDER BY order) = 1`, i.e. exactly one row per
partition key, materialized in a bounded RocksDB-shaped state and serving
`SELECT ... WHERE __rn = 1` without re-evaluating the window. `FirstBy` is dispatched by
`Maintenance.offer` (`SummonDB/Stream/Maintenance.lean`). `order` is a `List SortKey`, so
`ORDER BY ts DESC` and append-only "keep first arrival per key" (`order := []`) are both
in scope.

Proved below, machine-checked:
* `registered` — the topic id is **not** a registered rule (honest boundary).
* `offered` / `offered_exact` — `Maintenance.offer` answers the `rank = 1` consumer from
  keyed state and declines when no deduplication state is held.
* `build_one_per_key`, `build_heads`, `heads_eq_ranked_filter`, `build_boundary` — the state
  keeps exactly one row per partition key, with the exact expected rows and schema.
* `select_eq_filter`, `maintenance_eq_filter` — the offered state equals plain `.filter`
  execution, so `Execution.run` with `stream := some ⟨firstBy := …⟩` is exact.
* `sound` — plan/typed/execute conformance law for the optimization of this plan.
* `regression` — an independent regression witness.

Not proved: no rule creates this state from a `DISTINCT ON`, and no production theorem
equates keyed deduplication with a batch `DISTINCT ON` operator.
-/

namespace SummonDB.Tests.Coverage.StreamDistinctOnDedup
open DAG SummonDB.Stream Verification

/-! ## Production primitive and its `Maintenance.offer` dispatch -/

/-- Keyed deduplication state of `stream.distinct-on-dedup`:
`PARTITION BY keyCol ORDER BY order`, one kept row per partition key, each kept row
tagged with the synthetic rank column at position `width`. -/
abbrev dedupState := SummonDB.Stream.Serving.FirstBy

/-- The predicate the deduplication consumer filters on (SQL `WHERE __rn = 1`). -/
def dedupKeep (w : Nat) : Pred := .eq (.col w) (.lit 1)

/-- Maintenance object whose `firstBy` slot holds the deduplication state. -/
def maintenanceHit : Maintenance :=
  { firstBy := some ⟨[], dedupKeep 3, [], rfl⟩ }

/-- Maintenance object with no deduplication state at all. -/
def maintenanceMiss : Maintenance := {}

/-- The deduplication consumer node over a ranked source. -/
def dedupNode : Node := .filter (dedupKeep 3) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "stream.distinct-on-dedup" ∉ standardRegistry.rules.map (·.id) := by decide

/-- `Maintenance.offer` serves the deduplication consumer from keyed state, and refuses
when no state is held (it never fabricates a table). -/
theorem offered :
    (maintenanceHit.offer (fun _ => []) (fun _ => []) dedupNode).isSome = true ∧
    (maintenanceMiss.offer (fun _ => []) (fun _ => []) dedupNode).isNone := by
  decide

/-- The served table is exactly the stored keyed state (no window re-evaluation):
`rank = 1` rows of the state, on the empty input used by `offered`. -/
theorem offered_exact :
    (maintenanceHit.offer (fun _ => []) (fun _ => []) dedupNode).map Subtype.val = some [] := by
  decide

/-! ## Concrete deduplication state: one row per partition key -/

/-- `post(creator_id, id, creation_date)` — duplicate keys, a superseded revision, NULL
columns and two keys whose newest rows tie on the ordering timestamp. -/
private def post : Table :=
  [[1, 10, 5], [1, 11, 9], [1, 12, 9], [2, 20, .null], [2, 21, 7], [.null, 30, 4],
   [.null, 31, 4], [3, 40, 1]]

/-- `ORDER BY creation_date DESC`: the stream-deduplication ranking order of the topic. -/
private def ageDesc : List SortKey := [{ col := 2, descending := true }]

private def built : Option dedupState := Serving.FirstBy.build 0 3 ageDesc post

/-- Independent expected table: one kept row per partition key, rank `1` appended.
`creator_id = 1` keeps `id = 11` (stable tie with `12`), `2` keeps `21` (`20` is NULL-last),
the `.null` key group keeps `30`, `3` keeps `40`. -/
private def heads : Table :=
  [[1, 11, 9, 1], [2, 21, 7, 1], [.null, 30, 4, 1], [3, 40, 1, 1]]

/-- Independent expected ranked output of `ROW_NUMBER() OVER (PARTITION BY creator_id
ORDER BY creation_date DESC)` on `post`. -/
private def expectedRanked : Table :=
  [[1, 11, 9, 1], [1, 12, 9, 2], [1, 10, 5, 3], [2, 21, 7, 1], [2, 20, .null, 2],
   [.null, 30, 4, 1], [.null, 31, 4, 2], [3, 40, 1, 1]]

/-- Independent expected schema of the deduplication output: the three input columns plus
the synthetic `row_number` column. -/
private def dedupSchema : Schema := [.number, .number, .number, .number]

private def dedupSources : Schemas := fun _ => some [.number, .number, .number]

private def dedupDb : DB := fun _ => post

private theorem orderRows_p1 :
    orderRows ageDesc [[1, 10, 5], [1, 11, 9], [1, 12, 9]] =
      [[1, 11, 9], [1, 12, 9], [1, 10, 5]] := by
  have hc1 : compareRows [1, 10, 5] [1, 11, 9] [{ col := 2, descending := true }] = .gt := by
    decide
  have hc2 : compareRows [1, 11, 9] [1, 12, 9] [{ col := 2, descending := true }] = .eq := by
    decide
  have hc3 : compareRows [1, 10, 5] [1, 12, 9] [{ col := 2, descending := true }] = .gt := by
    decide
  simp [orderRows, ageDesc, List.mergeSort.eq_3, List.mergeSort.eq_2, List.mergeSort.eq_1,
    List.MergeSort.Internal.splitInTwo, List.merge, hc1, hc2, hc3]

private theorem orderRows_p2 :
    orderRows ageDesc [[2, 20, .null], [2, 21, 7]] =
      [[2, 21, 7], [2, 20, .null]] := by
  simp [orderRows, ageDesc, List.mergeSort.eq_3, List.mergeSort.eq_2, List.mergeSort.eq_1,
    List.MergeSort.Internal.splitInTwo, List.merge]
  decide

private theorem orderRows_p3 :
    orderRows ageDesc [[.null, 30, 4], [.null, 31, 4]] =
      [[.null, 30, 4], [.null, 31, 4]] := by
  simp [orderRows, ageDesc, List.mergeSort.eq_3, List.mergeSort.eq_2, List.mergeSort.eq_1,
    List.MergeSort.Internal.splitInTwo, List.merge]
  decide

private theorem orderRows_p4 :
    orderRows ageDesc [[3, 40, 1]] = [[3, 40, 1]] := by
  simp only [orderRows, ageDesc, List.isEmpty, Bool.false_eq_true, ↓reduceIte,
    List.mergeSort_singleton]

private theorem window_run_post :
    Window.run { partitionBy := [0], order := ageDesc, functions := [.rowNumber] } post =
      expectedRanked := by
  have hkeys : (post.map (fun r => [0].map (Row.atCol r))).eraseDups =
      [[1], [2], [.null], [3]] := by decide
  have hf1 : post.filter (fun r => [0].map (Row.atCol r) == [1]) =
      [[1, 10, 5], [1, 11, 9], [1, 12, 9]] := by decide
  have hf2 : post.filter (fun r => [0].map (Row.atCol r) == [2]) =
      [[2, 20, .null], [2, 21, 7]] := by decide
  have hf3 : post.filter (fun r => [0].map (Row.atCol r) == [.null]) =
      [[.null, 30, 4], [.null, 31, 4]] := by decide
  have hf4 : post.filter (fun r => [0].map (Row.atCol r) == [3]) =
      [[3, 40, 1]] := by decide
  unfold Window.run
  simp only [hkeys, List.flatMap_cons, List.flatMap_nil, hf1, hf2, hf3, hf4,
    orderRows_p1, orderRows_p2, orderRows_p3, orderRows_p4]
  simp [WindowFn.run, List.zipIdx, expectedRanked]
  have h1 : (1 : ℚ) + 1 = 2 := by
    rw [show (1 : ℚ) = ((1 : Nat) : ℚ) from rfl, ← Nat.cast_add]; rfl
  have h2 : (2 : ℚ) + 1 = 3 := by
    rw [show (2 : ℚ) = ((2 : Nat) : ℚ) from rfl, show (1 : ℚ) = ((1 : Nat) : ℚ) from rfl,
      ← Nat.cast_add]; rfl
  simp [h1, h2]
  decide

private theorem heads_eq_expectedRanked_filter :
    heads = expectedRanked.filter (test (dedupKeep 3)) := by decide

private theorem built_eq :
    built = some ⟨expectedRanked, dedupKeep 3, heads, heads_eq_expectedRanked_filter⟩ := by
  unfold built Serving.FirstBy.build
  have hguard : post.all (fun r => r.length == 3) = true := by decide
  have hkeys : (post.map (fun r => Row.atCol r 0)).eraseDups = [1, 2, .null, 3] := by decide
  have hparents : ∀ k, ((Serving.Parents.build 0 post.length post).get k).read =
      post.filter (fun r => Row.atCol r 0 == k) :=
    (Serving.Parents.build 0 post.length post).valid
  have hheads : ([1, 2, .null, 3] : List Cell).flatMap (fun k =>
      let bucket := post.filter (fun r => Row.atCol r 0 == k)
      let first := if ageDesc.isEmpty then bucket.take 1 else topKSlice ageDesc 0 1 bucket
      first.map (fun row => row ++ [1])) = heads := by decide
  have hvalid : heads = expectedRanked.filter (test (Pred.eq (.col 3) (.lit 1))) :=
    heads_eq_expectedRanked_filter
  simp only [hguard, guard_true, pure_bind, window_run_post, hkeys, hparents, hheads]
  rw [dif_pos hvalid]
  rfl

/-- **One row per partition key**: every distinct key of the input appears in the kept state
exactly once. -/
theorem build_one_per_key :
    built.map (fun s => (post.map (fun r => Row.atCol r 0)).eraseDups.all fun k =>
      (s.heads.filter (fun h => Row.atCol h 0 == k)).length == 1) = some true := by
  rw [built_eq]
  decide

/-- The kept rows are exactly the expected heads (deduplication order, ties stable). -/
theorem build_heads : built.map (fun s => s.heads) = some heads := by
  rw [built_eq]
  rfl

/-- The kept rows are exactly the `rank = 1` filter of the ranked window output —
the card's `WHERE __rn = 1`. -/
theorem heads_eq_ranked_filter :
    built.map (fun s => s.ranked.filter (test (dedupKeep 3))) = some heads := by
  rw [built_eq]
  decide

/-- The deduplication output types as the input schema plus the rank column. -/
theorem heads_typed :
    SummonDB.Table.Conforms heads dedupSchema ∧
    (Serving.FirstBy.build 0 3 ageDesc post).map (fun s => s.heads) = some heads := by
  exact ⟨by unfold SummonDB.Table.Conforms; decide, build_heads⟩

/-- Build refusal boundary: a ragged input is rejected, an empty stream is accepted. -/
theorem build_boundary :
    (Serving.FirstBy.build 0 3 ageDesc [[1, 10, 5], [2, 7]]).isNone = true ∧
    (Serving.FirstBy.build 0 3 ageDesc []).isSome = true := by
  refine ⟨by decide, ?_⟩
  simp [Serving.FirstBy.build, Window.run, List.eraseDups, List.eraseDups.loop]

/-- Successor of the offered state on a non-empty ranked input: `FirstBy.select` serves the
stored heads, never the ranked table. -/
theorem select_serves_state :
    (built.map fun s => (s.select (dedupKeep 3) s.ranked).map Subtype.val) =
      some (some heads) := by
  rw [built_eq]
  decide

/-! ## Agreement with generic `.filter` execution (streaming maintenance == `.filter`) -/

/-- `FirstBy.select` computes exactly what `Node.filter` computes on the served consumer. -/
theorem select_eq_filter (s : dedupState) (p : Pred) (rows : Table)
    (hp : s.keep = p) (hr : s.ranked = rows) :
    (s.select p rows).map Subtype.val = some (rows.filter (test p)) := by
  simp [Serving.FirstBy.select, hp, hr, s.valid]

/-- Maintenance-level exactness: when the `firstBy` slot serves the consumer node, the
`offer`-based execution equals plain `.filter` execution, row for row. -/
theorem maintenance_eq_filter (m : Maintenance) (db : DB) (get : Nat → Table)
    (p : Pred) (i : Nat) (s : Serving.FirstBy) (hs : m.firstBy = some s)
    (hrows : get i = s.ranked) (hp : p = s.keep) :
    (m.offer db get (.filter p i)).map Subtype.val = some ((get i).filter (test p)) := by
  subst hp
  simp [Maintenance.offer, hs, hrows, Serving.FirstBy.select, s.valid]

/-! ## `Optimizer` / `Execution` wiring for the deduplication plan -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

/-- Ranked window node: `ROW_NUMBER() OVER (PARTITION BY creator_id
ORDER BY creation_date DESC)`. -/
private def rankNode : Node :=
  .window { partitionBy := [0], order := ageDesc, functions := [.rowNumber] } 0

private def graph : Graph := [dedupNode, rankNode, .scan "post"]

/-- Two roots: the deduplication consumer, then the shared ranked window again
(root `0` is repeated to exercise duplicate roots). -/
private def input : MultiRoot := ⟨graph, [0, 1, 0]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources := dedupSources, strategy }

/-- Independent expected output of every root of `input` on `dedupDb`. -/
private def expectedAtRoots : List Table :=
  [heads, expectedRanked, heads]

/-- Independent expected schema of every root of `input`. -/
private def rootSchemas : List Schema := [dedupSchema, dedupSchema, dedupSchema]

private theorem input_eval_eq : input.eval dedupDb = expectedAtRoots := by
  change [DAG.read (tables dedupDb graph) 0, DAG.read (tables dedupDb graph) 1,
          DAG.read (tables dedupDb graph) 0] = [heads, expectedRanked, heads]
  have ht : tables dedupDb graph = [heads, expectedRanked, post] := by
    simp only [graph, tables, tabulate, DAG.read, Node.exec, dedupNode, rankNode, dedupDb,
      List.getElem?_cons_zero, Option.getD_some, window_run_post,
      ← heads_eq_expectedRanked_filter]
  rw [ht]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sound :
    "stream.distinct-on-dedup" ∉ standardRegistry.rules.map (·.id) ∧
    dedupDb.Conforms dedupSources ∧
    input.eval dedupDb = expectedAtRoots ∧
    input.validate dedupSources = some rootSchemas ∧
    ∀ (strategy : Strategy) (backend : Execution) (r : OptimizationResult opt (request strategy)),
      r.plan.validate dedupSources = some rootSchemas ∧
      r.execute dedupDb backend = expectedAtRoots ∧
      List.Forall₂ SummonDB.Table.Conforms (r.execute dedupDb backend) r.input.schemas := by
  have hdb : dedupDb.Conforms dedupSources := by
    intro name s h
    have hs : s = [.number, .number, .number] := by
      simpa [dedupSources] using h.symm
    subst hs
    dsimp only [dedupDb]
    unfold SummonDB.Table.Conforms
    decide
  have hval : input.validate dedupSources = some rootSchemas := by decide
  refine ⟨registered, hdb, input_eval_eq, hval, ?_⟩
  intro strategy backend r
  refine ⟨r.typed.trans hval, (r.execute_correct dedupDb backend).trans input_eval_eq,
    r.execute_typed hdb backend⟩

/-! ## Independent regression + guarded strategy/backend boundary checks -/

/-- Root-wise evaluation helper used only by `regression`. -/
private def evaluateRootsOf (m : MultiRoot) (db : DB) : List Table := m.eval db

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- exact keyed deduplication result and root/schema preservation for the same plan
    (Serving.FirstBy.build 0 3 ageDesc post).map
        (fun s => (s.heads, s.ranked.filter (test (dedupKeep 3)))) =
        some (heads, heads) ∧
      heads.length = 4 ∧
      expectedAtRoots.length = 3 ∧
      evaluateRootsOf input dedupDb = expectedAtRoots ∧
      input.validate dedupSources = some rootSchemas := by
  refine ⟨?_, by decide, by decide, input_eval_eq, by decide⟩
  change built.map (fun s => (s.heads, s.ranked.filter (test (dedupKeep 3)))) = some (heads, heads)
  rw [built_eq]
  decide

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let streamBackend : Execution := { stream := some { firstBy := built } }
  return r.plan == input &&
    r.execute dedupDb == expectedAtRoots &&
    r.execute dedupDb streamBackend == expectedAtRoots &&
    r.plan.validate dedupSources == some rootSchemas &&
    (r.execute dedupDb).length == 3

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

-- Boundary: empty stream → empty deduplication state.
#guard ((Serving.FirstBy.build 0 3 ageDesc []).map (fun s => s.heads)) == some []
-- Boundary: one row per key → every row is kept.
#guard ((Serving.FirstBy.build 0 3 ageDesc [[1, 10, 5], [2, 20, 7]]).map (fun s => s.heads)) ==
  some [[1, 10, 5, 1], [2, 20, 7, 1]]
-- Boundary: ascending order keeps a different row than descending order.
#guard ((Serving.FirstBy.build 0 3 [{ col := 2, descending := false }] post).map (fun s => s.heads)) ==
  some [[1, 10, 5, 1], [2, 21, 7, 1], [.null, 30, 4, 1], [3, 40, 1, 1]]
-- Boundary: empty order = append-only keep-first ("first arrival per key"), NULL included.
#guard ((Serving.FirstBy.build 0 3 [] post).map (fun s => s.heads)) ==
  some [[1, 10, 5, 1], [2, 20, .null, 1], [.null, 30, 4, 1], [3, 40, 1, 1]]
-- Near miss: a wrong rank predicate is declined by `FirstBy.select`.
#guard ((Serving.FirstBy.build 0 3 ageDesc post).map
    (fun s => (s.select (.eq (.col 3) (.lit 2)) s.ranked).isNone)) == some true
-- Near miss: ragged input is rejected, not silently truncated.
#guard (Serving.FirstBy.build 0 3 ageDesc [[1, 10, 5], [2, 7]]).isNone
-- Near miss: no `firstBy` state → `offer` declines.
#guard (maintenanceMiss.offer dedupDb (fun _ => post) dedupNode).isNone

def evidence : Evidence :=
  ⟨"stream.distinct-on-dedup", ``SummonDB.Stream.Serving.FirstBy.build, ``sound,
   ``SummonDB.Stream.Maintenance.offer, ``regression,
   "Keyed stream deduplication state (ROW_NUMBER = 1 per partition key) served by Maintenance.offer and executed through Execution; no registered DISTINCT ON rule exists"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamDistinctOnDedup
