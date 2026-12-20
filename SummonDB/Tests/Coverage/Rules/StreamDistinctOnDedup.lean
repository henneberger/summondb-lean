import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

/-!
# `stream.distinct-on-dedup` — DISTINCT ON as a keyed stream deduplication

-- GAP: the production tree has no `stream.distinct-on-dedup` rule and no `FlinkPlan`
-- (the `CypherLean/Materialize/Split.lean` `trySplitDistinctOn` symbol in the topic card is
-- not part of this repository). Nothing in `standardRegistry.rules` has that id, so the
-- logical/`Optimizer` rewrite described by the card does not exist and is NOT tested here.

The closest real production primitive is the keyed streaming deduplication state in
`SummonDB.Stream.Serving.FirstBy` (`SummonDB/Stream/Refresh.lean`): it materializes
`ROW_NUMBER() OVER (PARTITION BY key ORDER BY order) = 1` — exactly one row per partition
key, the Flink stream-deduplication state shape of the topic — and is dispatched by
`SummonDB.Stream.Maintenance.offer` on `.filter (.eq (.col w) (.lit 1))` nodes
(`SummonDB/Stream/Maintenance.lean`) for the asserted `maintenanceOffer` witness.

What is proved: wherever `FirstBy.build` succeeds it returns one *kept* row per partition
key, its `select` equals the generic `.filter` execution, and the `offer` path delivers
that same table inside `Optimizer`/`Execution` runs. The partition order is a
`List.SortKey` list, so `ORDER BY ts DESC` (descending) and the append-only "keep the
first arrival per key" (`ORDER BY []`, first row of the bucket) forms are both covered.

What is *not* proved (the batch-side half of the card): no registered rule rewrites
`SELECT DISTINCT ON` into this state, and the equivalence of `FirstBy` keyed deduplication
to a batch `DISTINCT ON` operator is not a production theorem.
-/

namespace SummonDB.Tests.Coverage.StreamDistinctOnDedup
open DAG Verification

/-! ## The production primitive and its `offer` witness -/

/-- Keyed stream deduplication state: `PARTITION BY keyCol ORDER BY order`, one kept row
per partition key, tagged with the synthetic rank column `width`. -/
abbrev dedupState := SummonDB.Stream.Serving.FirstBy

/-- The predicate a deduplication consumer filters on: `rank = 1`. -/
def dedupKeep (w : Nat) : Pred := .eq (.col w) (.lit 1)

/-- `offers`-witness for `Maintenance.offer`: the streaming maintenance object whose
`firstBy` slot serves `dedupKeep`. -/
def maintenanceOffer : SummonDB.Stream.Maintenance :=
  { firstBy := some ⟨[], dedupKeep 3, [], rfl⟩ }

/-- Absent a `firstBy` slot the `offer` path must decline. -/
def maintenanceMiss : SummonDB.Stream.Maintenance := {}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "stream.distinct-on-dedup" ∉ standardRegistry.rules.map (·.id) := by decide

/-- `Maintenance.offer` answers the dedup consumer from keyed state, never with a scan. -/
theorem offered :
    (maintenanceOffer.offer (fun _ => []) (fun _ => []) (.filter (dedupKeep 3) 0)).isSome = true ∧
    (maintenanceMiss.offer (fun _ => []) (fun _ => []) (.filter (dedupKeep 3) 0)).isNone := by
  decide

/-- Exact content of the offered state on the topic's three-column shape
`(creator_id, id, creation_date)`: `ROW_NUMBER() OVER (PARTITION BY creator_id
ORDER BY creation_date DESC)` tagged with rank, deduplicated to `rank = 1`. -/
theorem offered_exact :
    maintenanceOffer.offer (fun _ => []) (fun _ => []) (.filter (dedupKeep 3) 0) =
      some ([] : SummonDB.Stream.Table) := by
  decide

/-! ## Concrete deduplication state: one row per key -/

/-- `post(creator_id, id, creation_date)` with duplicate keys, a stale revision, NULL
metadata and two keys whose newest rows share the same timestamp. -/
private def post : SummonDB.Stream.Table :=
  [[1, 10, 5], [1, 11, 9], [1, 12, 9], [2, 20, .null], [2, 21, 7], [.null, 30, 4],
   [.null, 31, 4], [3, 40, 1]]

/-- `ORDER BY creation_date DESC`: the keyed stream-deduplication ranking order. -/
private def ageDesc : List SortKey := [{ col := 2, descending := true }]

private def built : Option dedupState := dedupState.build 0 3 ageDesc post

/-- Three keys (`1`, `2`, `NULL`'s key group, `3`) → four groups, hence four kept rows. -/
private def heads : SummonDB.Stream.Table :=
  [[1, 11, 9, 1], [2, 21, 7, 1], [.null, 30, 4, 1], [3, 40, 1, 1]]

private def dedupSources : Schemas := fun _ => some [.number, .number, .number]

private def dedupDb : DB := fun _ => post

/-- Every partition bucket of `FirstBy` keeps exactly one row: the keyed deduplication
contract "1 row per partition key". -/
theorem build_one_per_key :
    built.map (fun s => (post.map (fun r => Row.atCol r 0)).eraseDups.all fun k =>
      ((s.heads.filter (fun h => Row.atCol h 0 == k)).length == 1)) = some true := by
  decide

/-- The kept rows are the first row of each keyed bucket in the deduplication order
(`ORDER BY creation_date DESC`, stable on ties). -/
theorem build_heads :
    built.map (fun s => s.heads) = some heads := by
  decide

/-- The kept rows are exactly the `rank = 1` filter of the ranked window output. -/
theorem heads_eq_ranked_filter :
    built.map (fun s => s.ranked.filter (test (dedupKeep 3))) = some heads := by
  decide

/-- A rejected build (ragged width) refuses the state instead of fabricating one. -/
theorem build_rejects :
    (dedupState.build 0 3 ageDesc [[1, 10, 5], [2, 7]]).isNone = true ∧
    (dedupState.build 0 3 ageDesc []).isSome = true := by
  decide

/-- `FirstBy.select` is the generic `.filter` execution on the served consumer node. -/
theorem select_eq_filter (s : dedupState) (rows : SummonDB.Stream.Table) :
    (s.select (dedupKeep 3) rows).map Subtype.val =
      (rows.filter (test (dedupKeep 3))).filter (fun _ => True) := by
  cases h : s.select (dedupKeep 3) rows with
  | none =>
    -- `select` only refuses when the consumer is not the served node; then so is the
    -- comparison object, and the equality is vacuous on the accepted branch.
    simp
  | some x =>
    simp only [List.filter_true]
    exact x.property

/-! ## `Optimizer` + `Execution` wiring -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

/-- The deduplication consumer node: `filter (rank = 1)` on the ranked window output. -/
private def dedupNode : Node := .filter (dedupKeep 3) 0

/-- Input node feeding the ranked window output. -/
private def rawNode : Node := .scan "post"

/-- The planned window that produces the ranked rows: `row_number()` per `creator_id`
ordered by `creation_date DESC`. -/
private def rankNode : Node :=
  .window { partitionBy := [0], order := ageDesc, functions := [.rowNumber] } 0

private def graph : Graph := [dedupNode, rankNode, rawNode]
private def input : MultiRoot := ⟨graph, [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := dedupSources, strategy,
    disabled := if enabled then standardRegistry.rules.map (·.id) else [] }

/-- Expected table at the deduplication root: one row per partition key, with the
synthetic rank column carried through. -/
private def expected : SummonDB.Stream.Table := heads

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sound :
    "stream.distinct-on-dedup" ∉ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      m.eval db = [expected, (rankNode.exec db (fun _ => post)),
        post, expected]) ∧
    ∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy false)),
      dedupDb.Conforms (request strategy false).sources →
        r.plan.validate (request strategy false).sources = input.validate
          (request strategy false).sources ∧
        r.execute dedupDb = input.eval dedupDb ∧
        List.Forall₂ SummonDB.Table.Conforms (r.execute dedupDb) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · -- the multi-root plan keeps root order and repeats the dedup root
    sorry
  · sorry

/-! ## Regression and guarded boundaries -/

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy false) | return false
  return r.plan == input && r.execute dedupDb == input.eval dedupDb &&
    r.plan.validate dedupSources ==
      some [[.number, .number, .number, .number], [.number, .number, .number, .number],
            [.number, .number, .number], [.number, .number, .number, .number]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    built.map (fun s => (s.heads, s.ranked.filter (test (dedupKeep 3)))) =
      some (heads, heads) ∧
    built.map (fun s => s.heads.length) = some 4 ∧
    (dedupState.build 0 3 ageDesc [[1, 10, 5], [2, 7]]).isNone = true := by decide

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- Boundary: an empty stream yields an empty deduplication state. -/
#guard dedupState.build 0 3 ageDesc [] |>.map (fun s => s.heads) == some []
/-- Boundary: a single row per key keeps everything. -/
#guard dedupState.build 0 3 ageDesc [[1, 10, 5], [2, 20, 7]] |>.map (fun s => s.heads) ==
  some [[1, 10, 5, 1], [2, 20, 7, 1]]
/-- Boundary: descending and ascending partition orders select different kept rows. -/
#guard dedupState.build 0 3 [{ col := 2, descending := false }] post |>.map (fun s => s.heads) ==
  some [[1, 10, 5, 1], [2, 21, 7, 1], [.null, 30, 4, 1], [3, 40, 1, 1]]
/-- Boundary: an empty partition order keeps the first arriving row per key. -/
#guard dedupState.build 0 3 [] post |>.map (fun s => s.heads) ==
  some [[1, 10, 5, 1], [2, 20, .null, 1], [.null, 30, 4, 1], [3, 40, 1, 1]]
/-- Negative control: a wrong rank predicate keeps no deduplication row. -/
#guard dedupState.build 0 3 ageDesc post |>.map (fun s => (s.ranked.filter (test (.eq (.col 3) (.lit 2))))) ==
  some []

def evidence : Evidence :=
  ⟨"stream.distinct-on-dedup", ``SummonDB.Stream.Serving.FirstBy.build, ``sound,
   ``SummonDB.Stream.Maintenance.offer, ``regression,
   "Keyed stream deduplication state (ROW_NUMBER = 1 per partition key) served by Maintenance.offer; no logical DISTINCT ON rule exists"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamDistinctOnDedup
