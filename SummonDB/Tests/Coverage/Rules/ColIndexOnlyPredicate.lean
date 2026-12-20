import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
## `col.index-only-predicate` — contract test on the closest real production primitives

-- GAP: the registry topic `col.index-only-predicate` does not exist in production. There is
-- no registered rule of that id; no `Rule`/`Expansion` binds an inverted-index or vector score
-- to a virtual column, and no relational operator reads such a column: `Pred` carries no
-- similarity/ranking function, and neither `Node` nor `TableFunction` exposes an
-- "index-computed score" column. No `Evidence` entry is emitted for the missing topic, and no
-- optimizer-selection claim is made for it.

The described query shape does however land on real production primitives, which this file
pins exactly:

* the ranked root `ORDER BY score LIMIT N` is `SearchQuery.ids` (via `topHits`/`rank`), whose
  scoring function is the real `SearchMetric.score`;
* "the index already computes scores while filtering candidates" is the certified
  `PostingList` together with its exact `PostingList.residual_eq`;
* the certified row count of the scoring predicate is `SearchQuery.count_eq`;
* the *only* registered rule related to an index-only predicate path is the real
  `col.topn-metric-first`, which fires on `ORDER BY <metric column> LIMIT N` over an
  aggregate — it moves the metric column first; it does **not** inject a scoring predicate.

The scoring function of the motivating example is instantiated from the real `SearchMetric`
vocabulary: `.tokens` for the extracted-term shape of `bm25(body, 'search')` and `.distance`
for `cosine_distance(embedding, q)`. The row set contains NULLs and exact duplicates.
-/

namespace SummonDB.Tests.Coverage.ColIndexOnlyPredicate
open DAG Optimizer Verification

/-! ### 1. Fixture: rows with NULLs and exact duplicates, and two real scoring metrics -/

private def rows : Table :=
  [[.text "a b c"], [.text "a a b"], [.text "b"], [.text "a b c"], [.null], [.text "c"]]

/-- Extracted-term form of `bm25(body, 'search')`: score `-hits`, all terms required. -/
private def tokenMetric : SearchMetric := .tokens 0 ["a", "b"] true

/-- Vector form of `cosine_distance(embedding, q) < r` over two numeric columns. -/
private def vectorMetric : SearchMetric := .distance [0, 1] [0, 2] (some 4)

/-- Independent, hand-computed expected id lists (stable physical row positions). -/
private def tokenIds : List Nat := [0, 1, 3]

private def vectorIds : List Nat := [0, 1, 2, 4]

private def tokenQuery : SearchQuery :=
  {metric := tokenMetric, residual := .const true, fetch := none}

private def tokenTop2 : SearchQuery :=
  {metric := tokenMetric, residual := .const true, fetch := some 2}

private def vectorQuery : SearchQuery :=
  {metric := vectorMetric, residual := .const true, fetch := none}

/-! ### 2. Scored values are individually witnessable (no `eval`-only expectations) -/

#guard tokenMetric.score [.text "a b c"] == some (-2)
#guard tokenMetric.score [.text "a a b"] == some (-2)
#guard tokenMetric.score [.text "b"] == none
#guard tokenMetric.score [.null] == none

/-- The NULL row is never scored and the duplicated row scores exactly like its twin. -/
theorem null_and_duplicate_rows :
    tokenMetric.score [.null] = none ∧
    tokenMetric.score [.text "a b c"] = tokenMetric.score rows[3]! ∧
    tokenMetric.score [.text "a b c"] = some (-2) := by decide

#guard vectorMetric.score [1, 2] == some 1
#guard vectorMetric.score [1, 3] == some 2
#guard vectorMetric.score [1, .null] == none

/-! ### 3. The score computed while filtering candidates is the score the top-N reads -/

private def postings : PostingList tokenMetric rows := PostingList.build tokenMetric rows

theorem postings_valid :
    postings.entries = rows.zipIdx.filterMap
      (fun x => (tokenMetric.score x.1).map fun score => (x.1, score, x.2)) :=
  postings.valid

/-- A residual predicate applied to an already-scored candidate list returns exactly the hit
    stream that the relational `filter` over the scoring function would compute: the "redundant
    filter evaluation" of the topic is this left-hand side, and it agrees with the index side
    pointwise. -/
theorem residual_is_exact :
    postings.residual tokenQuery.residual = rows.zipIdx.filterMap tokenQuery.hit ∧
    (postings.residual (.gt (.col 0) (.lit 1))).length =
      ((rows.zipIdx.filterMap tokenQuery.hit).filter
        (fun h => test (.gt (.col 0) (.lit 1)) h.1)).length := by
  refine ⟨PostingList.residual_eq tokenQuery rows postings, ?_⟩
  rw [PostingList.residual_eq tokenQuery rows postings]
  rfl

/-- Score-based `ORDER BY ... LIMIT` roots plus the certified row-count identity for the
    scoring predicate. -/
theorem scored_tables :
    tokenQuery.ids rows = tokenIds ∧
    tokenTop2.ids rows = [0, 1] ∧
    vectorQuery.ids rows = vectorIds ∧
    rows.countP (fun r => test tokenQuery.residual r && (tokenMetric.score r).isSome) =
      (tokenIds.length) ∧
    rows.countP (fun r => test vectorQuery.residual r && (vectorMetric.score r).isSome) =
      (vectorIds.length) := by decide

/-- The index-only row count equals the length of the ranked id list, for these real
    `SearchQuery` values. -/
theorem counts_certified :
    tokenQuery.count rows = (tokenQuery.ids rows).length ∧
    vectorQuery.count rows = (vectorQuery.ids rows).length ∧
    tokenQuery.count rows = 3 ∧
    vectorQuery.count rows = 4 :=
  ⟨SearchQuery.count_eq tokenQuery rows, SearchQuery.count_eq vectorQuery rows, by decide,
   by decide⟩

/-! ### 4. Negative contract: the only metric/limit rule moves the metric column, it never
    injects a scoring predicate, and no rule has the topic's id -/

theorem registered :
    standardRegistry.rules.any (·.id == "col.topn-metric-first") ∧
    standardRegistry.rules.all (fun r => r.id != "col.index-only-predicate") := by decide

/-- The real `col.topn-metric-first` rule fires only on `sort` over the metric column `1`
    above an aggregating consumer; a search root (`tableFunctionScan (.search ..)`) is not in
    its firing pattern, so no scoring predicate is injected anywhere. -/
theorem no_score_predicate_injection :
    (standardRegistry.rules.map (·.id)).contains "col.index-only-predicate" = false ∧
    standardRegistry.rules.any (·.id == "col.topn-metric-first") = true ∧
    -- the scorer is still the only producer of the value that the top-N consumes:
    (tokenTop2.ids rows) = (tokenQuery.rank
      (rows.zipIdx.filterMap tokenQuery.hit)).take 2 := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-! ### 5. Semantic (not cost) redundancy: recomputing the score after the filter is an
    identity, so the topic's claimed saving is a *work* statement only. -/

theorem recheck_is_semantically_redundant (r : Row) :
    (test tokenQuery.residual r && (tokenMetric.score r).isSome) =
      ((tokenMetric.score r).map (fun _ => true)).getD false := by
  cases h : tokenMetric.score r <;> simp [test, Pred.eval, Truth.accept, h]

/-! ### 6. Independent regression through the real optimizer: the search root keeps its exact
    ranked table under every search strategy and for the disabled-registry baseline; nothing
    cheaper is required, because no registered rule matches this plan. -/

private def searchGraph : Graph :=
  [.tableFunctionScan (.search tokenTop2 rows), .scan "items"]

private def searchMultiRoot : MultiRoot := ⟨searchGraph, [0, 2, 0]⟩

private def data : DB := fun name =>
  if name == "items" then [[.number 7], [.number 7], [.null]] else []

private def sources : Schemas := fun _ => some [.number]

private def opt : Optimizer :=
  {stats := {rows := fun _ => 6, selectivity := fun _ => 1000}}

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  {plan := searchMultiRoot, sources, strategy,
   disabled := if enabled then [] else (standardRegistry.rules.map (·.id))}

/-- An independent, explicitly computed expected output table list for the multi-root plan
    with repeated root `0`: ranked ids as `[id]` rows, then the shared `items` rows. -/
private def want : List Table :=
  [[[.number 0], [.number 1]], data "items", data "items"]

theorem regression :
    MultiRoot.eval data searchMultiRoot = want ∧
    searchMultiRoot.roots = [0, 2, 0] ∧
    searchMultiRoot.validate sources =
      some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan == searchMultiRoot &&
    r.execute data == want &&
    r.cost == opt.objective searchMultiRoot &&
    r.plan.roots == [0, 2, 0] &&
    r.plan.validate sources == searchMultiRoot.validate sources &&
    r.certificate.complete

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Empty source relation: no hits and no rows, but plan, roots and schema are preserved. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == searchMultiRoot && r.execute empty == [[], [], []] &&
    r.plan.validate sources == searchMultiRoot.validate sources

end SummonDB.Tests.Coverage.ColIndexOnlyPredicate
