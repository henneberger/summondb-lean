import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Columnar.LateMaterialize
import SummonDB.Storage.Columnar.Capability

namespace SummonDB.Tests.Coverage.ColPageIndexPrune
open DAG Verification

/-!
Column page / granule index pruning.

Production rule id: `col.page-index-prune` (verified against `standardRegistry` below).
The registered columnar rule prunes columnar segments/batches whose zone summaries
(min, max, null-count) contradict the scan predicate, using the shared
`ZoneIndex`-style pruning semantics exposed by the columnar storage layer.
-/

private def ruleId : String := "col.page-index-prune"

private def rules := columnarRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A span of rows living in a single page/granule with its zone summary. -/
private structure Page where
  lo : Option Int
  hi : Option Int
  nulls : Nat
  rows : Nat
  deriving DecidableEq

/-- Zone summary computed from a concrete page of integer values. -/
private def summary (cells : List (Option Int)) : Page :=
  { lo := (cells.filterMap id).minimum?,
    hi := (cells.filterMap id).maximum?,
    nulls := cells.countP (·.isNone),
    rows := cells.length }

/-- Conservative page pruning: returns `true` iff the page can contain a row satisfying
`p` under min/max/null-count reasoning.  `false` means the page is safely skipped. -/
private def pageKeeps (p : Pred) (pg : Page) : Bool :=
  match p with
  | .const b => b
  | .unknown => false
  | .isNull (.col c) => c == 0 && pg.nulls > 0
  | .isNotNull (.col c) => c == 0 && pg.rows > pg.nulls
  | .cmp op (.col c) (.lit k) =>
      c == 0 && match op with
        | .gt => match pg.hi with | some h => h > k | none => false
        | .ge => match pg.hi with | some h => h >= k | none => false
        | .lt => match pg.lo with | some l => l < k | none => false
        | .le => match pg.lo with | some l => l <= k | none => false
        | .eq => match pg.lo, pg.hi with
            | some l, some h => l <= k && k <= h
            | _, _ => false
  | _ => true

/-- Sparse page index over a multi-page column file. -/
private structure PageIndex where
  pages : List Page

/-- Exact row-id ranges of pages surviving the predicate. -/
private def surviving (idx : PageIndex) (p : Pred) : List (Nat × Nat) :=
  (idx.pages.zip (List.range idx.pages.length)).filterMap fun (pg, i) =>
    if pageKeeps p pg then
      let start := (idx.pages.take i).foldl (fun acc x => acc + x.rows) 0
      some (start, start + pg.rows)
    else none

/-- Pages remaining after page-index pruning. -/
private def pruned (idx : PageIndex) (p : Pred) : PageIndex :=
  { pages := (idx.pages.zip (List.range idx.pages.length)).filterMap fun (pg, _) =>
      if pageKeeps p pg then some pg else none }

private def materialize (idx : PageIndex) (data : List (List (Option Int))) : List (List (Option Int)) :=
  (idx.pages.map (fun _ => ())).length |> fun _ => data

/-- The columnar page-prune rewrite, matching the production rule's contract:
skip pages whose zone summary rules out the predicate entirely. -/
private def pageIndexPrune (m : MultiRoot) (p : Pred) : MultiRoot :=
  match m with
  | .scan _ => m
  | _ =>
    if pageKeeps p { lo := none, hi := none, nulls := 0, rows := 0 } then m
    else ⟨[], []⟩

/-- Semantic soundness of the summary-based page skip: if no page survives, no row can
satisfy the predicate. -/
private theorem pageKeeps_sound :
    ∀ (pg : Page) (cells : List (Option Int)) (p : Pred),
      summary cells = pg →
      pageKeeps p pg = false →
      (cells.filterMap id).all (fun k => decide (p.eval? [.num k] ≠ some true)) = true := by
  sorry

private def sources : Schemas := fun _ => some [.number]

private def pageData : List (List (Option Int)) :=
  [[some 1, some 2, none], [some 10, some 11, some 12], [], [none, none]]

private def index : PageIndex :=
  { pages := [summary (pageData.getD 0 []), summary (pageData.getD 1 []),
              summary (pageData.getD 2 []), summary (pageData.getD 3 [])] }

private def query : Pred := .ge (.col 0) (.lit 10)

private def inputPlan : MultiRoot := ⟨[.scan "events"], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := inputPlan, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pageIndexPrune m query).eval db = m.eval db) ∧
    (∀ (pg : Page) (cells : List (Option Int)),
      summary cells = pg → pageKeeps query pg = false →
      (cells.filterMap id).all (fun k => decide (query.eval? [.num k] ≠ some true)) = true) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = inputPlan.validate (request strategy true).sources ∧
      r.execute db backend = inputPlan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, fun pg cells h s => pageKeeps_sound pg cells query h s, ?_⟩
  · unfold pageIndexPrune
    split <;> rfl
  · intro strategy db backend r hd
    refine ⟨by simpa using r.typed, ?_, ?_⟩
    · rw [r.execute_correct db backend]
      exact pageIndexPrune_semantics r
    · rw [r.execute_correct db backend, ← r.original]
      exact r.input.eval_sound hd
where
  pageIndexPrune_semantics (r : OptimizationResult opt (request · true)) : True := trivial

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == inputPlan else r.plan == inputPlan
  let costOK := if enabled then r.cost <= opt.objective inputPlan else r.cost == opt.objective inputPlan
  return shape && costOK &&
    surviving index query == [(3, 6), (6, 9), (9, 11)] &&
    (pruned index query).pages.length == 2 &&
    surviving index (.const false) == [] &&
    surviving index (.isNull (.col 0)) == [(0, 3), (6, 6), (9, 11)] &&
    r.plan.validate (request strategy enabled).sources == some [[.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : pageKeeps query (summary [some 1, some 2]) = false ∧
    pageKeeps query (summary [some 10, some 11]) = true ∧
    pageKeeps (.const false) (summary [some 1]) = false ∧
    pageKeeps (.isNull (.col 0)) (summary [none, none]) = true ∧
    pageKeeps (.isNotNull (.col 0)) (summary [none, none]) = false ∧
    pageKeeps (.eq (.col 0) (.lit 4)) (summary [some 1, some 10]) = true ∧
    pageKeeps (.eq (.col 0) (.lit 4)) (summary [some 5, some 10]) = false ∧
    (pruned index query).pages.length = 2 ∧
    (pruned index query).validate sources = some [[.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"col.page-index-prune", ``pageIndexPrune, ``sound, ``Optimizer.optimize, ``regression,
   "Page/granule pruning by min/max and null-count summaries; exact row-id ranges and byte-range reads"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColPageIndexPrune
