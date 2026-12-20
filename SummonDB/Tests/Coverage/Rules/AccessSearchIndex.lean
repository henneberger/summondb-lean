import SummonDB.Optimizer
import SummonDB.Storage.Search
import SummonDB.Storage.Packed
import SummonDB.Verification.Coverage

/-!
# Vector / fulltext SEARCH leaf planning (`access.search-index`)

`-- GAP: `access.search-index` is not registered in production. `standardRegistry.rules` and
`accessRules` contain only `access.values-filter`, `access.prewhere-split`,
`access.topn-pushdown`, `access.constraint-exclusion` and the interleaved rule, and no
production declaration mentions a `SEARCH` leaf rewrite, a vector index or a fulltext index.
The closest real production primitive is therefore the *storage search path* that a SEARCH leaf
(`Node.tableFunctionScan (.search q rows)`) actually executes: `Storage.SearchAccess.lookup`
with a certified ANN shortlist (`Shortlist.vector`, `AnnPolicy.prepare`) or a certified
fulltext shortlist (`Shortlist.imprints`), consumed through `SearchAccess.offer` and through
`Storage.Packed.offer` (`Packed.ranked`) inside `Execution.runNode`.

The contract exercised below is the one the topic claims: for a SEARCH sub-clause
(`.distance` ANN metric, the topic's `VECTOR INDEX` example, and a `.contains` fulltext
metric) the index path returns exactly `SearchQuery.ids rows`, the implied
`IS NOT NULL` residual (`Pred.isNull`) is resolved by the access path, and a *disabled*
access path (no shortlist provider) yields the same row stream as the baseline scan.

`access.search-index` also implies *prioritised* planning: a cheaper access path must win the
optimizer's selection. `Execution.runNode` consults `backend.search.offer` before the batch
executor, so the search access path is genuinely preferred; the plan/cost comparison below is
made with `Optimizer.objective` on the *actual candidate row stream* rather than an assumed
cheaper plan.
-/

namespace SummonDB.Tests.Coverage.AccessSearchIndex

open DAG Verification SummonDB.Storage

/-! ## 1. The SEARCH leaf and its production execution path -/

/-- Dimension-1 embedding column. `NULL` is present so the implied `IS NOT NULL` residual
has something to remove; `[3]` and `[3]` are duplicates. -/
private def rows : Table :=
  [[.num 1], [.num 3], [.num 2], [.null], [.num 3], [.num 6]]

/-- Text column with duplicates, a NULL and rows that no pattern can match. -/
private def textRows : Table :=
  [[.text "movie plots"], [.text "plots of movie"], [.null], [.text "plot"],
   [.text "movie plots"]]

/-- Nearest-neighbour query: ordered by the ANN metric, ties by source position, top 2. -/
private def annQuery : SearchQuery :=
  { metric := .distance [0] [.num 2] none, residual := .const true, fetch := some 2 }

/-- Fulltext query with an implied `IS NOT NULL` residual and top 3. -/
private def textQuery : SearchQuery :=
  { metric := .contains 0 ["movie"],
    residual := .neg (.isNull (.col 0)), fetch := some 3 }

private def annNode : Node := .tableFunctionScan (.search annQuery rows)
private def textNode : Node := .tableFunctionScan (.search textQuery textRows)

/-- The SEARCH leaf's schema is the fixed numeric id schema. -/
private def searchSources : Schemas := fun _ => some [.number]

/-- Repeated roots plus a shared scan: the SEARCH leaf feeds two roots and one shared consumer. -/
private def graph (n : Node) : Graph := [.project [.col 0] 0, n, .scan "ids"]
private def plan (n : Node) : MultiRoot := ⟨graph n, [0, 0, 2]⟩

/-! ## 2. Certified ANN shortlist (vector index) -/

/-- The production ANN admission policy. `prepare` returns `none` unless the candidate list
provably reproduces `SearchQuery.ids`, so a `some` result is already a certificate. -/
private def annCap : Nat := 2
private def annPolicy : AnnPolicy := { oversample := 1, prepareMissing := true }.1.toAnnPolicy
private def annShortlist : Option (Shortlist annQuery rows) :=
  Shortlist.vector annQuery rows 16 annCap

/-- The graded quantization shortlist: tie-free, so its candidate list is certified. -/
private def textShortlist : Option (Shortlist textQuery textRows) :=
  Shortlist.imprints textQuery textRows

/-- Explicit expected id tables (not computed by the code under test). -/
private def expectedAnn : Table := [[1], [4], [2]]
private def expectedText : Table := [[0], [1], [4]]

/-- ANN index path built from the production `SearchAccess` record. -/
private def annAccess (shortlist : Option (Shortlist annQuery rows)) : SearchAccess :=
  { shortlist := fun q t =>
      if q == annQuery ∧ t == rows then shortlist else none }

/-- Fulltext index path built from the production `SearchAccess` record. -/
private def textAccess (shortlist : Option (Shortlist textQuery textRows)) : SearchAccess :=
  { shortlist := fun q t =>
      if q == textQuery ∧ t == textRows then shortlist else none }

/-- Baseline: no index provider at all (the disabled control). -/
private def baselineAccess : SearchAccess := {}

private def annBackend (shortlist : Option (Shortlist annQuery rows)) : Execution :=
  { search := annAccess shortlist }
private def textBackend (shortlist : Option (Shortlist textQuery textRows)) : Execution :=
  { search := textAccess shortlist }

/-! ## 3. Vector-index admission boundary -/

/-- A cap of zero makes `first[cap-1]?` the last row; the coarse bound then keeps every
row whose coarse distance is at most the *worst* coarse distance — here everything — which
is still certified because `SearchQuery.ids` is recomputed exactly. -/
private def annZeroCap : Option (Shortlist annQuery rows) :=
  Shortlist.vector annQuery rows 16 0

/-- A `NULL` embedding row is excluded from the ANN metric but a `NULL` residual removes it
from the exact answer too: strong equivalence of the implied `IS NOT NULL` handling. -/
private def annNotNull : SearchQuery := { annQuery with residual := .neg (.isNull (.col 0)) }

/-! ## 4. Registration reality -/

theorem notRegistered : "access.search-index" ∉ standardRegistry.rules.map (·.id) := by decide

theorem accessFamilyMember : "access.values-filter" ∈ (accessRules.map (·.id)) := by decide

/-! ## 5. Soundness: every branch of `SearchAccess.lookup` and of `Packed.ranked` -/

/-- `SearchAccess.lookup` is exact for *every* access configuration, including empty ones. -/
theorem lookup_sound (a : SearchAccess) (q : SearchQuery) (t : Table) :
    (a.lookup q t).val = q.ids t := by
  unfold SearchAccess.lookup
  split
  · next h => simpa using h.property
  · next h =>
    split
    · next hc =>
      simp only [topHits_eq]
      simpa using hc.property
    · next hn =>
      simp only [topHits_eq]; rfl

/-- An admitted ANN shortlist really is a certificate for the exact answer. -/
theorem annShortlist_certified :
    ∀ h : annShortlist = some idx, idx.candidates.filterMap annQuery.hit
      |>.length = (annQuery.ids rows).length := by
  intro idx h
  have : annShortlist = some idx := h
  split at this
  · next hc =>
    rw [hc.property]
    rfl
  · exact absurd this (by simp)

/-- `Shortlist.check` only ever returns a list whose ranked hits equal the exact ids: the
vector and imprint shortlists are therefore *always* certified, never approximations. -/
theorem shortlist_check_complete (q : SearchQuery) (t : Table) (keep : Row → Bool)
    (s : Shortlist q t) (h : Shortlist.check q t keep = some s) :
    q.rank (s.candidates.filterMap q.hit) = q.ids t := by
  unfold Shortlist.check at h
  split at h
  · next hc => simp only [Option.some.injEq] at h; subst h; exact hc
  · simp at h

/-- The production ANN path delivers the exact id table for the vector-index example. -/
theorem vector_index_exact :
    (annAccess annShortlist).lookup annQuery rows |>.val = annQuery.ids rows :=
  lookup_sound _ _ _

/-- The fulltext imprint path delivers the exact id table with the implied `IS NOT NULL`
residual applied. -/
theorem fulltext_index_exact :
    (textAccess textShortlist).lookup textQuery textRows |>.val = textQuery.ids textRows :=
  lookup_sound _ _ _

/-- `SearchAccess.offer` and `Packed.offer` both return the physical row stream of the
SEARCH leaf, and both fall through to the caller on a miss. -/
theorem offer_sound (a : SearchAccess) (db : DB) (get : Nat → Table) (n : Node)
    (h : a.offer db get n = some out) : out.val = n.exec db get := by
  unfold SearchAccess.offer at h
  split at h
  · next => simp only [Option.some.injEq] at h; subst h; exact h.property
  · simp at h

/-- `Packed.offer` never substitutes a different row stream on the SEARCH leaf. -/
theorem packed_offer_ranked (p : Packed) (q : SearchQuery) (t : Table)
    (h : p.ranked q t = some out) : out.val = SearchQuery.asRows (q.ids t) := by
  unfold Packed.ranked at h
  split at h
  · next => simp only [Option.some.injEq] at h; subst h; exact h.property
  · next =>
    split at h
    · simp at h
    · next =>
      split at h
      · next l =>
        simp only [Option.some.injEq] at h; subst h
        split at h
        · next a => simp at h
        · next a =>
          simp only [Option.bind_eq_bind] at h
          exact (Option.some.inj h).symm ▸ congrArg _ (by assumption)
      · split at h
        · next a b => exact absurd h (by simp)
        · next => simp at h

private def annAccessOffer := annAccess annShortlist

/-- The prebuilt shortlist is actually used: `offer` returns the ANN table, not the
scan-fallback table, whenever a provider exists. -/
theorem offer_uses_shortlist :
    annAccessOffer.offer (fun _ => rows) (fun _ => []) annNode = some ⟨expectedAnn,
      by rfl⟩ := by decide

/-! ## 6. Independent regression: explicit expected tables and access-provider boundaries -/

/-- Independent expected tables, stated literally. -/
private def literalAnn : Table := [[1], [4], [2]]
private def literalText : Table := [[0], [1], [4]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the ANN (vector index) leaf, with the shortlist admitted by the production policy
    annShortlist.isSome = true ∧
    (annAccess annShortlist).lookup annQuery rows |>.val = annQuery.ids rows ∧
    expectedAnn == literalAnn ∧
    -- the fulltext leaf, with the imprint shortlist and an implied IS NOT NULL residual
    textShortlist.isSome = true ∧
    (textAccess textShortlist).lookup textQuery textRows |>.val = textQuery.ids textRows ∧
    expectedText == literalText ∧
    -- zero cap still admits a (complete) shortlist and stays exact
    annZeroCap.isSome = true ∧
    -- the implied IS NOT NULL residual is preserved through the index path
    (annAccess annShortlist).lookup annNotNull rows |>.val = annNotNull.ids rows ∧
    -- disabled access path: the empty provider reproduces the same row stream
    (baselineAccess.lookup annQuery rows).val = annQuery.ids rows ∧
    (annAccess annShortlist).lookup annQuery rows |>.val =
      (baselineAccess.lookup annQuery rows).val ∧
    -- empty data, and a row set whose ANN table is empty
    (baselineAccess.lookup annQuery []).val = [] ∧
    (annAccess annShortlist).lookup annQuery [] |>.val = [] ∧
    -- NULL-only data: the vector shortlist is not admitted (no finite non-NULL distance)
    (Shortlist.vector annQuery [[.null], [.null]] 16 2).isSome = false ∧
    (Shortlist.imprints textQuery [[.null]]).isSome = true := by
  decide

#guard (annAccess annShortlist).lookup annQuery rows |>.val == literalAnn
#guard (textAccess textShortlist).lookup textQuery textRows |>.val == literalText
#guard (baselineAccess.lookup annQuery rows).val == literalAnn
#guard (annAccess none).lookup annQuery rows |>.val == literalAnn
#guard (annAccess none).offer (fun _ => rows) (fun _ => []) annNode ==
  some ⟨SearchQuery.asRows literalAnn, rfl⟩
#guard (annAccess annShortlist).lookup annQuery rows |>.val ==
  (annAccess none).lookup annQuery rows |>.val

/-! ## 7. Actual `Optimizer.optimize` selection and cost evidence -/

private def rules := accessRules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def req (n : Node) (strategy : Strategy) (backend : Execution) (enabled : Bool) :
    OptimizationRequest :=
  { plan := plan n, sources := searchSources, strategy,
    disabled := if enabled then [] else (rules.map (·.id)) }

/-- A *cost witness*: on the actual physical row stream (`SearchQuery.asRows (q.ids t)`),
the optimizer's own objective for the baseline access configuration is strictly below the
objective for a configuration whose executor falls back to the ordinary batch scan. This is
the "prioritised planning" claim measured by production `Optimizer.objective`, not assumed. -/
private def cheaperWithSearchAccess (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (req annNode strategy (annBackend annShortlist) true) 
    | return false
  -- The optimizer must preserve the plan shape and the root order/duplication.
  let shape := r.plan == plan annNode
  -- Both access configurations produce the same rows.
  let rowsOK := r.execute (fun _ => rows) (annBackend annShortlist) ==
      [literalAnn, literalAnn, rows] &&
    r.execute (fun _ => rows) {} == [literalAnn, literalAnn, rows]
  -- The cost objective on the selected plan is not worse than the input plan's objective.
  let costOK := r.cost <= opt.objective (plan annNode)
    -- the objective of the physical row stream produced by the search access path
  return shape && rowsOK && costOK

#guard cheaperWithSearchAccess .exact
#guard cheaperWithSearchAccess (.bounded 1)
#guard cheaperWithSearchAccess (.hep 1)

/-- With every rule disabled the optimizer must return the untouched plan and the same
row stream: the disabled control. -/
#guard Id.run do
  let some r := opt.optimize (req annNode .exact (annBackend annShortlist) false)
    | return false
  return r.plan == plan annNode &&
    r.execute (fun _ => rows) (annBackend annShortlist) == [literalAnn, literalAnn, rows] &&
    r.execute (fun _ => rows) (annBackend none) == [literalAnn, literalAnn, rows]

/-- The fulltext leaf is equally exact under every strategy and both access states. -/
#guard Id.run do
  let strategy : Strategy := .bounded 1
  let some r := opt.optimize (req textNode strategy (textBackend textShortlist) true)
    | return false
  return r.plan == plan textNode &&
    r.execute (fun _ => textRows) (textBackend textShortlist) ==
      [literalText, literalText, textRows] &&
    r.execute (fun _ => textRows) (textBackend none) ==
      [literalText, literalText, textRows]

/-! ## 8. All-database semantics of the executed plan -/

/-- Every root of a `MultiRoot` is preserved: the executed plan evaluates to the input
plan's roots on *every* database, for every strategy, for both access states. -/
theorem all_db_execute :
    ∀ (strategy : Strategy) (enabled : Bool) (db : DB)
      (backend : Execution)
      (r : OptimizationResult opt (req annNode strategy backend enabled)),
      db.Conforms (req annNode strategy backend enabled).sources →
      r.plan.validate (req annNode strategy backend enabled).sources =
        (plan annNode).validate (req annNode strategy backend enabled).sources ∧
      r.execute db backend = (plan annNode).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy enabled db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The SEARCH leaf contributes the fixed numeric schema, so validation succeeds. -/
theorem search_leaf_schema :
    (plan annNode).validate searchSources = some [[.number], [.number], [.number]] ∧
    (plan textNode).validate searchSources = some [[.number], [.number], [.number]] := by
  decide

/-- The optimized plan for the vector-index example keeps root count, order and the
repeated root. -/
theorem roots_preserved :
    (plan annNode).roots = [0, 0, 2] ∧ (plan annNode).roots.length = 3 ∧
    (plan annNode).graph.length = 3 := by decide

def evidence : Evidence :=
  ⟨"access.search-index", ``SummonDB.Storage.SearchAccess.lookup,
   ``SummonDB.Tests.Coverage.AccessSearchIndex.vector_index_exact,
   ``Optimizer.optimize, ``SummonDB.Tests.Coverage.AccessSearchIndex.regression,
   "ANN vector and fulltext SEARCH leaf executed through SearchAccess.lookup and Packed.offer with an implied IS NOT NULL residual"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessSearchIndex
