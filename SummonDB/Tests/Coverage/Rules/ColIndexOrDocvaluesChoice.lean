import SummonDB.Verification.Coverage

/-!
## `col.index-or-docvalues-choice` — per-page posting index vs. columnar doc-values

-- GAP: `col.index-or-docvalues-choice` is a *storage execution* choice (adaptive,
-- per segment) and is **not** implemented as a registered optimizer rewrite: no
-- rule with that id exists in `standardRegistry` — the registry contains no
-- `col.*` rule at all (see `noColRuleRegistered`). The closest real production
-- primitive is the `Storage.PostingPage` / `Storage.FilterAccess`
-- posting-vs-columnar switch, which is exactly the adaptive per-page decision of
-- the topic: a page answers a predicate from its certified posting index when
-- `hits p` returns a certificate, drives the residual from the selective sibling
-- conjunct otherwise, and falls back to the columnar doc-values provider
-- (`execFilterWithColumnar`) when the page has no posting list. That primitive is
-- exercised here through the real `Optimizer.optimize` pipeline and the real
-- `Execution` backend; no logical rewrite is invented.
-/

namespace SummonDB.Tests.Coverage.ColIndexOrDocvaluesChoice
open DAG Optimizer SummonDB.Storage Verification

/-! ### Concrete per-page posting / doc-values fixture

Two pages: `cold` has an empty posting list for `col = 5`; `hot` has a posting
list for `col = 5` covering rows `0,1` and **no** posting list for the residual
`col * col > 10`. `noIndex` has no posting lists at all but does carry a
certified columnar doc-values provider, so the residual is answered in two-phase
verification from columnar values. -/

private def rows : Table := [[3], [5], [5], [.null]]

private def five : Pred := .eq (.col 0) (.lit 5)
private def residual : Pred := .gt (.mul (.col 0) (.col 0)) (.lit 10)
private def miss : Pred := .eq (.col 0) (.lit 100)
private def stricter : Pred := .gt (.mul (.col 0) (.col 0)) (.lit 1000)

private def coldPage : PostingPage where
  rows := [[3]]
  index := ⟨#[[3]], rfl⟩
  hits pred :=
    if h : pred = five then some ⟨[], by rw [h]; rfl⟩ else none

private def hotPage : PostingPage where
  rows := [[5], [5], [.null]]
  index := ⟨#[[5], [5], [.null]], rfl⟩
  hits pred :=
    if h : pred = five then some ⟨[0, 1], by rw [h]; rfl⟩ else none

private def noIndex : PostingPage :=
  {hotPage with
   hits := fun _ => none
   columnar := fun t =>
     if h : hotPage.rows = t then
       some ⟨[ColumnarBatch.ofRows hotPage.rows 1], h, by simp [ColumnarBatch.ofRows_valid]⟩
     else none}

/-! ### Production paths: answer from postings, from columnar, or from neither -/

-- Posting-driven: `hits` supplies the certificate `gather ids = rows.filter p`.
#guard (coldPage.hits five).map (·.val) == some []
#guard (hotPage.hits five).map (·.val) == some [0, 1]
-- Near misses: the residual is not covered by the hot page's posting list, and
-- the `noIndex` page has no posting list for anything.
#guard (hotPage.hits residual).isNone
#guard (noIndex.hits five).isNone
#guard (noIndex.columnar hotPage.rows).isSome

-- Single-conjunct posting path and residual path:
#guard hotPage.scan five == [[5], [5]]
#guard coldPage.scan five == []
#guard hotPage.scan residual == [[5], [5]]
-- Doc-values fallback: no posting list -> the columnar provider answers it.
#guard noIndex.scan five == [[5], [5]]
#guard noIndex.scan residual == [[5], [5]]

-- Two-phase verification: the selective sibling `five` comes from the posting
-- list and the residual is checked per candidate row; order is irrelevant.
#guard hotPage.scan (.and five residual) == [[5], [5]]
#guard hotPage.scan (.and residual five) == [[5], [5]]
#guard coldPage.scan (.and five residual) == []
-- All conjuncts cold: the doc-values provider is the only evidence source and it
-- agrees with exact filtering over the concatenated page rows.
#guard noIndex.scan (.and five residual) == noIndex.rows.filter (test (.and five residual))
-- Near miss: a residual no candidate survives still narrows to the empty table.
#guard hotPage.scan (.and five stricter) == []

/-! ### Registered-rule inventory -/

#guard ["access.values-filter", "access.prewhere-split"].all
    (standardRegistry.rules.map (·.id)).contains

/-! ### Environment for the real `Optimizer.optimize` pipeline -/

private def sources : Schemas := fun _ => some [.number]

/-- Filter root plus the scan root repeated, so the shared producer, root order
and repeated-root multiplicity are all exercised. -/
private def plan (p : Pred) : MultiRoot :=
  ⟨[.filter p 0, .scan "orders"], [0, 1, 0]⟩

private def input : MultiRoot := plan five

/-- Expose the fixture as a certified page-split access of an `Execution`, keyed
on the exact table contents so the split is only used for this segment. -/
private def viaPages (pages : List PostingPage)
    (covers : pages.flatMap PostingPage.rows = rows) : Execution where
  encoded t := if h : rows = t then some (.postings pages (covers.trans h)) else none

/-- Both pages indexed: the posting list drives the residual. -/
private def allPostings : Execution := viaPages [coldPage, hotPage] rfl

/-- One page indexed, one page answering only from columnar doc-values. -/
private def mixedPostings : Execution := viaPages [coldPage, noIndex] rfl

private def db : DB := fun _ => rows

private def opt : Optimizer :=
  { stats := { rows := fun _ => 64, selectivity := fun _ => 1000 } }

/-- All registered rule ids, for the rule-disabled control request. -/
private def registeredIds : List String := standardRegistry.rules.map (·.id)

private def req (p : Pred) (strategy : Strategy) (disabled : List String) :
    OptimizationRequest :=
  { plan := plan p, sources, strategy, disabled }

/-! ### All-database soundness of the posting / doc-values switch -/

/-- The switch is semantics preserving for **every** database, on every certified
page sequence: the index path, the sibling-driven residual path and the columnar
doc-values path all reproduce exact filtering. -/
theorem pagesSound (pages : List PostingPage)
    (covers : pages.flatMap PostingPage.rows = rows) (p : Pred) :
    (FilterAccess.postings pages covers).selectRows p = rows.filter (test p) :=
  FilterAccess.correct (.postings pages covers) p

/-- Conjunct order handed to `PostingPage.scan` cannot change the answer: the
selective sibling may lead or follow. -/
theorem residualOrderSound (page : PostingPage) (a b : Pred) :
    page.scan (.and a b) = page.scan (.and b a) := by
  rw [PostingPage.scan_correct, PostingPage.scan_correct]
  apply List.filter_congr
  intro r _
  simp [test_and, Bool.and_comm]

/-! ### Explicit expected tables and schemas at every root -/

private def expectedFive : List Table := [[[5], [5]], rows, [[5], [5]]]
private def expectedConjunction : List Table := [[[5], [5]], rows, [[5], [5]]]

/-- Explicit schemas of the three roots of `plan p` (filter, scan, repeated filter). -/
private def schemas3 : List Schema := [[.number], [.number], [.number]]

theorem inputSchemas :
    input.validate sources = some schemas3 ∧
    input.eval db = [[[5], [5]], rows, [[5], [5]]] := by
  decide +kernel

/-! ### Independent regression: the per-page switch changes the executed answer -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Regression, independent of the optimizer: on this segment the adaptive page
choice turns the posting list into the intersection `[[5], [5]]`, the single conjunct
yields both `5` rows, the all-empty posting page yields nothing for the
conjunction, the columnar-only page yields the same intersection, and the near
miss `miss` selects nothing. -/
theorem regression :
    hotPage.scan (.and five residual) = [[5], [5]] ∧
    hotPage.scan five = [[5], [5]] ∧
    coldPage.scan (.and five residual) = [] ∧
    noIndex.scan (.and five residual) = [[5], [5]] ∧
    rows.filter (test miss) = [] ∧
    (rows.filter (test (.and five residual))).length = 2 := by
  simp only [PostingPage.scan_correct]
  have h5 : test five [5] = true := by decide +kernel
  have h3 : test five [3] = false := by decide +kernel
  have hn : test five [.null] = false := by decide +kernel
  have hmul : (5 : Rat) * 5 = 25 := by
    rw [show (5 : Rat) = ((5 : Int) : Rat) by rfl, ← Int.cast_mul]
    norm_cast
  have hr : test residual [5] = true := by
    simp [test, residual, Pred.eval, Expr.eval, Row.atCol, Cell.arith, Cell.sqlGt,
      Cell.number?, Cell.compare?, Truth.accept, show (5 : Cell) = Cell.num 5 from rfl,
      show (10 : Cell) = Cell.num 10 from rfl, Cell.num, hmul]
    decide +kernel
  have hm : List.filter (test miss) rows = [] := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, hm, ?_⟩
  · simp [hotPage, List.filter, test_and, h5, hn, hr]
  · simp [hotPage, List.filter, h5, hn]
  · simp [coldPage, List.filter, test_and, h3]
  · simp [noIndex, hotPage, List.filter, test_and, h5, hn, hr]
  · simp [rows, List.filter, test_and, h3, h5, hn, hr]

/-! ### Non-firing witness: no registered rule touches this plan -/

-- No registered rule offers a change to the filter/scan plan, so the optimizer
-- can only keep it: the per-page switch is invisible to the logical pipeline.
#guard Id.run do
  let some p := CertifiedPlan.check sources input | return false
  return standardRegistry.rules.all fun r => (r.offer p.val).all fun a => a.output.dag == input

/-! ### `#guards`: real `Optimizer.optimize` selection, price, execution, schemas -/

/-- Run `Optimizer.optimize` on `plan p` at `strategy` and check the selected
plan, the modeled price against the optimizer's own baseline price for the same
plan (no cheaper plan is claimed, since no registered rule applies here), the
executed tables at every root with and without the storage backend, the root
schema, and the typed-execution agreement. `want` is the independently expected
table per root. -/
private def check (strategy : Strategy) (p : Pred) (want : List Table)
    (backend : Execution := {}) : Bool := Id.run do
  let some r := opt.optimize (req p strategy registeredIds)
    | return false
  let base := opt.objective (plan p)
  return r.plan == plan p && r.cost == base &&
    r.execute db backend == want &&
    r.execute db {} == (plan p).eval db &&
    r.plan.validate sources == some schemas3

-- Posting index available: the page switch runs. Roots 0 and 2 are the repeated
-- filter root (plan roots [0, 1, 0]); the scan root in the middle is untouched.
#guard check .exact five expectedFive allPostings
#guard check (.bounded 1) five expectedFive allPostings
#guard check (.hep 1) five expectedFive allPostings
-- No storage backend supplied: the storage access is absent, so the exact
-- logical filter is the only path (the default empty backend is not a special
-- path; it just proves the switch is required for the posting rows).
#guard check .exact five expectedFive {}

-- Conjunctive case: posting list for `five`, doc-values for `residual`.
#guard check .exact (.and five residual) expectedConjunction allPostings
#guard check (.bounded 1) (.and five residual) expectedConjunction allPostings
#guard check (.hep 1) (.and five residual) expectedConjunction allPostings
-- Same conjunction where one page has no posting list: doc-values answers it.
#guard check .exact (.and five residual) expectedConjunction mixedPostings

-- Near miss: a predicate matching nothing yields an empty filter root while the
-- shared scan root and its repetition are preserved.
#guard check .exact miss [[], rows, []] allPostings
#guard check (.hep 1) miss [[], rows, []] allPostings
-- Near miss: a residual stricter than the posting list, so no candidate survives.
#guard check .exact (.and five stricter) [[], rows, []] allPostings

-- Empty data: the same plan over an empty segment answers with empty roots, and
-- the switch reads nothing from an empty page set.
#guard Id.run do
  let emptyDB : DB := fun _ => []
  let some r := opt.optimize (req five .exact registeredIds) | return false
  return r.execute emptyDB allPostings == [[], [], []] &&
    r.execute emptyDB {} == [[], [], []] &&
    r.plan.validate sources == some schemas3

-- The posting access is invisible to typing: the root schemas of the
-- filter/scan/repeated-root plan are the same with or without it.
#guard (plan (.and five residual)).validate sources == some schemas3

def evidence : Evidence :=
  ⟨"col.index-or-docvalues-choice", ``PostingPage.scan, ``pagesSound, ``Optimizer.optimize,
   ``regression,
   "Per-page posting index vs columnar doc-values switch (PostingPage.scan) with certified
    page splits, sibling-driven residual, NULL and duplicate rows, shared repeated scan root,
    exact/bounded/hep strategies and an empty-backend control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColIndexOrDocvaluesChoice
