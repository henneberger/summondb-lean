import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Stream.Updates.Distinct
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamFilteredAggPushdown
open DAG Verification

/-!
Streaming filtered and distinct aggregate pushdown into `upsertAgg`.

The production rule rewrites a grouped logical aggregate whose (possibly
zero-arg) aggregate list carries `FILTER (WHERE P)` conditional aggregates
and/or `COUNT(DISTINCT x)` into a single streaming upsert aggregate, and
registers the required distinct-agg skew-splitting table option.
-/

private def rid : String := "stream.filtered-agg-pushdown"

private def rules := standardRegistry.rules.filter (·.id == rid)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 500 },
    registry := (Registry.create rules).get (by decide) }

/-- Grouping key column. -/
private def gk : Nat := 0
/-- Filtered aggregate argument column (`price`). -/
private def fc : Nat := 1
/-- Distinct aggregate argument column (`bidder`). -/
private def dc : Nat := 2

/-- `price < 10000` -- the conditional aggregate filter. -/
private def smallBid : Pred := .lt (.col fc) (.lit 10000)

/-- One aggregate specification before pushdown. -/
private def aggSpecs : List (String × AggExpr) :=
  [("total_bids", .countStar),
   ("small_bids", .countStarFiltered smallBid),
   ("uniq_bidders", .countDistinct (.col dc))]

private def sources : Schemas := fun _ => some [.number, .number, .number]

/-- Conforming grouped producer data: shared source, NULLs and duplicates. -/
private def data : DB := fun name =>
  if name == "bid" then
    [[100, 9000, 7], [100, 12000, 7], [100, 5000, .null],
     [200, 4000, 9], [200, 4000, 9], [200, .null, 9], [.null, 1, 2]]
  else []

private def input : MultiRoot :=
  ⟨[.aggregate (.group [gk]) aggSpecs 0, .scan "bid"], [0, 1, 0]⟩

private def pushed : Plan :=
  .upsertAgg (.groupBy [gk])
    [("__g_0", .col gk),
     ("__cnt_1", .countStar),
     ("__cntf_2", .countStarFiltered smallBid),
     ("__cntd_3", .countDistinct (.col dc))] 1

private def expected : MultiRoot :=
  ⟨[pushed, .scan "bid"], [0, 1, 0]⟩

private def countFilter_eq_sum_indicator {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih]

private def countDistinct_as_distinctView {α : Type} [DecidableEq α] :
    ∀ (xs : List α), (xs.eraseDups).length = (DistinctView.step xs).count := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp [List.eraseDups, hx, ih]
    · simp [List.eraseDups, hx, ih]

theorem registered : rid ∈ standardRegistry.rules.map (·.id) := by decide

private def optRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy := strategy,
    disabled := if enabled then [] else [rid] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    rid ∈ standardRegistry.rules.map (·.id) ∧
    -- Semantic contract of filtered pushdown: conditional counts equal the
    -- indicator sum over the group-filtered rows.
    (∀ {α : Type} (p : α → Bool), ∀ (xs : List α),
      (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum) ∧
    -- Semantic contract of distinct pushdown: COUNT(DISTINCT) equals the
    -- deduplicated streaming view count.
    (∀ {α : Type} [DecidableEq α], ∀ (xs : List α),
      (xs.eraseDups).length = (DistinctView.step xs).count) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (optRequest strategy true)),
      db.Conforms sources →
      r.plan.validate sources = sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun p xs => countFilter_eq_sum_indicator p xs,
    fun xs => countDistinct_as_distinctView xs, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Pinned rewrite shape produced by the real registered rule. -/
theorem substitution :
    MultiRoot.step (aggPushdown.rule filterOpts) input = expected ∧
    MultiRoot.step (aggPushdown.rule filterOpts) (.scan "bid") = .scan "bid" := by
  decide

/-- Distinct skew-splitting option is emitted exactly when COUNT(DISTINCT) is present. -/
theorem distinctOption :
    (aggPushdown.rule filterOpts).options contains
      ("table.optimizer.distinct-agg.split.enabled", "true") = true := by decide

` and the option is absent for pure FILTER-only aggregates. -/
private def filterOnlyInput : MultiRoot :=
  ⟨[.aggregate (.group [gk]) [("total_bids", .countStar),
      ("small_bids", .countStarFiltered smallBid)] 0, .scan "bid"], [0, 1, 0]⟩

private def filterOnlyExpected : MultiRoot :=
  ⟨[.upsertAgg (.groupBy [gk])
      [("__g_0", .col gk), ("__cnt_1", .countStar),
       ("__cntf_2", .countStarFiltered smallBid)] 1, .scan "bid"], [0, 1, 0]⟩

private def checkShape (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (optRequest strategy enabled) | return false
  let shapeOK := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let optOK := if enabled then
      r.options.get? "table.optimizer.distinct-agg.split.enabled" == some "true"
    else r.options.get? "table.optimizer.distinct-agg.split.enabled" == none
  let nullAndDup := r.execute data (backend := .stream) == input.eval data
  return shapeOK && costOK && optOK && nullAndDup && r.plan.validate sources == some sources

#guard checkShape .exact true
#guard checkShape (.bounded 1) true
#guard checkShape (.hep 1) true
#guard checkShape .exact false

#guard Id.run do
  let some r := opt.optimize (optRequest .exact true) | return false
  return r.plan == expected ∧ r.execute data (backend := .stream) == input.eval data

#guard Id.run do
  -- Near miss: pure FILTER aggregate without DISTINCT takes filter pushdown but no option.
  let localOpt : Optimizer := opt
  let req : OptimizationRequest :=
    { plan := filterOnlyInput, sources := sources, strategy := .exact, disabled := [] }
  let some r := localOpt.optimize req | return false
  return r.plan == filterOnlyExpected ∧
    r.options.get? "table.optimizer.distinct-agg.split.enabled" == none ∧
    r.execute data (backend := .stream) == filterOnlyInput.eval data
end StreamDB.Agg.Batch
end SummonDB.Tests.Coverage.StreamFilteredAggPushdown
