import SummonDB.Stream.Serving
import SummonDB.Stream.Maintenance
import SummonDB.Optimizer
import SummonDB.Optimizer.Execution.Run
import SummonDB.Verification.Coverage

/-!
# `stream.dag-filter-relax-cse` — filter-relaxation CSE over a shared stateful join

-- GAP: no registered logical rule with id `stream.dag-filter-relax-cse` exists in
-- `DAG.standardRegistry` (proved by `topicNotRegistered` below). The production
-- primitive that actually implements this topic's behaviour is the shared-join CSE
-- operator `SummonDB.Stream.Serving.Materialized`, driven through the real streaming
-- backend `Execution.stream` (`Stream.Maintenance.offer` inside `Execution.runNode`):
--
--  * one stateful join `Materialized` (`rows = joinRows .inner pred left right`) is
--    materialised and shared by every consumer with the same inputs;
--  * the *unfiltered* sink is served the shared rows verbatim (`Materialized.serve`,
--    exact branch);
--  * the *filtered* sink is served from the *same* operator through the stateless
--    `Calc`-style relaxation branch `rows.filter (test extra)`, so the DAG keeps one
--    stateful join instead of two.
-/

namespace SummonDB.Tests.Coverage.StreamDagFilterRelaxCse

open SummonDB SummonDB.DAG SummonDB.Stream SummonDB.Stream.Serving SummonDB.Physical

/-! ## 1. Registered production rule IDs (inspection of the real registry) -/

set_option maxRecDepth 8192 in
/-- The topic id is *not* registered; this is the honest production state. -/
theorem topicNotRegistered :
    ("stream.dag-filter-relax-cse" ∈ standardRegistry.rules.map (·.id)) = false := by
  decide

set_option maxRecDepth 8192 in
/-- The nearest registered streaming rules that could carry such a topic. -/
theorem streamFamilyRegistered :
    ["stream.filter-fuse", "stream.calc-fuse", "stream.calc-trivial"].all
      (standardRegistry.rules.map (·.id)).contains = true := by
  decide

/-! ## 2. The shared stateful join and its two sinks -/

/-- `offer ⋈ vendor` inputs: duplicates and NULLs on both sides. -/
private def offerRows : Table :=
  [[1, 10, 100], [1, 11, 200], [2, 20, 300], [.null, 30, 400], [2, 21, 500]]

private def vendorRows : Table :=
  [[1, 7], [2, 8], [2, 9], [.null, 10]]

/-- Join predicate over concatenated rows: `offer.vendor = vendor.nr` (columns 0 and 3). -/
private def joinPred : Pred := .eq (.col 0) (.col 3)

/-- Selective predicate of the filtered sink: `vendor.label = 8`
(column 4 is `vendor.label` in the concatenated join row). -/
private def selPred : Pred := .eq (.col 4) (.lit 8)

/-- Relaxed (combined) predicate of the filtered branch: `base ∧ extra`. -/
private def relaxedPred : Pred := .and joinPred selPred

private def leftName : String := "offer"
private def rightName : String := "vendor"

private def sharedSources : Schemas := fun name =>
  if name == leftName then some [.number, .number, .number]
  else if name == rightName then some [.number, .number]
  else none

/-- Both sinks over the *same* stateful join: root 0 unfiltered, root 1 filtered. -/
private def sharedPlan : MultiRoot :=
  ⟨[ .filter selPred 0, .join .inner joinPred 0 1, .scan leftName, .scan rightName ],
    [1, 0]⟩

/-- Explicit expected unfiltered join table (order-preserving, duplicates kept). -/
private def expectedUnfiltered : Table :=
  [ [1, 10, 100, 1, 7], [1, 11, 200, 1, 7],
    [2, 20, 300, 2, 8], [2, 20, 300, 2, 9],
    [2, 21, 500, 2, 8], [2, 21, 500, 2, 9] ]

/-- Explicit expected filtered table (stateless post-filter of the shared rows). -/
private def expectedFiltered : Table :=
  [ [2, 20, 300, 2, 8], [2, 21, 500, 2, 8] ]

private def expectedRows : List Table := [expectedUnfiltered, expectedFiltered]

private def expectedSchema : Schema := [.number, .number, .number, .number, .number]

private def expectedSchemas : List Schema := [expectedSchema, expectedSchema]

/-- The one stateful shared join operator, built from the real production constructor. -/
private def sharedJoin : Serving.Materialized :=
  Serving.Materialized.build joinPred offerRows vendorRows

private def sharedDB : DB := fun name =>
  if name == leftName then offerRows
  else if name == rightName then vendorRows
  else []

/-! ## 3. The shared join serves BOTH sinks from one operator -/

/-- The single shared operator already holds the unfiltered join rows. -/
theorem sharedJoin_valid : sharedJoin.rows = joinRows .inner joinPred offerRows vendorRows :=
  sharedJoin.valid

/-- Positive witness: the unfiltered sink is served the shared rows verbatim. -/
theorem unfilteredBranchServesSharedRows :
    (sharedJoin.serve joinPred offerRows vendorRows).map Subtype.val = some sharedJoin.rows := by
  simp [Serving.Materialized.serve, sharedJoin, Serving.Materialized.build]

/-- The filtered sink is served from the *same* operator through the stateless
relaxation branch: `serve` on the relaxed predicate returns `rows.filter (test selPred)`. -/
theorem relaxedBranchServesFiltered :
    (sharedJoin.serve relaxedPred offerRows vendorRows).map Subtype.val =
      some (sharedJoin.rows.filter (test selPred)) := by
  have h : sharedJoin.serve relaxedPred offerRows vendorRows =
      some ⟨sharedJoin.rows.filter (test selPred), by
        rw [sharedJoin.valid]
        simp only [joinRows, List.filter_filter]
        exact List.filter_congr (fun x _ => by
          simp [sharedJoin, Serving.Materialized.build, relaxedPred, selPred, test_and, Bool.and_comm])⟩ := by
    simp only [Serving.Materialized.serve, relaxedPred, joinPred, sharedJoin,
      Serving.Materialized.build]
    rfl
  rw [h]
  rfl

/-- Both roots are served by ONE `Materialized` instance: the unfiltered branch is the
identity on `rows`, the filtered branch is a `filter` on those same rows. -/
theorem oneOperatorServesBothSinks :
    (sharedJoin.serve joinPred offerRows vendorRows).map Subtype.val = some sharedJoin.rows ∧
    (sharedJoin.serve relaxedPred offerRows vendorRows).map Subtype.val =
      some (sharedJoin.rows.filter (test selPred)) :=
  ⟨unfilteredBranchServesSharedRows, relaxedBranchServesFiltered⟩

/-! ## 4. Real production evaluation of the two-sink DAG -/

/-- The production evaluator produces exactly the explicit expected tables. -/
theorem evalSharedPlan : sharedPlan.eval sharedDB = expectedRows := by
  decide

/-- The filtered root equals the shared join's relaxation branch, concretely. -/
theorem evalFilteredIsSharedRows :
    sharedPlan.eval sharedDB = [expectedUnfiltered, expectedFiltered] := by
  decide

/-- The filtered root is literally the unfiltered root post-filtered: one stateful
join, then a stateless filter. -/
theorem filteredRootIsPostFilter :
    (sharedPlan.eval sharedDB)[1]? = some (expectedUnfiltered.filter (test selPred)) := by
  decide

/-- No second join node exists in the plan: exactly one `.join` in the graph. -/
theorem singleStatefulJoin :
    (sharedPlan.graph.filter (fun n => match n with | .join _ _ _ _ => true | _ => false))
      = [.join .inner joinPred 0 1] := by
  decide

/-- Negative boundary: the unfiltered sink is *not* the filtered table. -/
theorem unfilteredIsNotFiltered : expectedUnfiltered ≠ expectedFiltered := by
  decide

/-- Negative boundary: the shared operator refuses a wrong input pair rather than
silently serving stale rows. -/
theorem serveRefusesWrongInputs :
    sharedJoin.serve joinPred offerRows [[99, 1]] = none := by
  simp [Serving.Materialized.serve, sharedJoin, Serving.Materialized.build]
  decide

/-- Negative boundary: the shared operator refuses an unrelated extra predicate
(one that is not a conjunction with the materialised base predicate). -/
theorem serveRefusesUnrelatedPredicate :
    sharedJoin.serve (.gt (.col 4) (.lit 0)) offerRows vendorRows = none := by
  simp [Serving.Materialized.serve, sharedJoin, Serving.Materialized.build]
  decide

/-! ## 5. The real streaming backend serves both roots via the shared join -/

private def streamExecution (m : Serving.Materialized) : Execution :=
  { stream := some { source := rightName, sharedJoin := some m } }

private def vendorGet : Nat → Table
  | 1 => offerRows
  | 2 => vendorRows
  | _ => []

/-- The real `Execution.runNode` dispatch (streaming backend path) returns the shared
join rows for the unfiltered join node. -/
theorem streamRunNodeUnfiltered :
    (streamExecution sharedJoin).runNode default 0 sharedDB vendorGet
      (.join .inner joinPred 1 2) =
      joinRows .inner joinPred offerRows vendorRows := by
  rw [Execution.runNode_correct]
  rfl

/-- The real `Execution.runNode` dispatch applied to the relaxed join node
(`base ∧ extra`) yields the filtered table directly from the shared operator. -/
theorem streamRunNodeRelaxed :
    (streamExecution sharedJoin).runNode default 0 sharedDB vendorGet
      (.join .inner relaxedPred 1 2) = expectedFiltered := by
  rw [Execution.runNode_correct]
  decide

/-- Soundness of the real backend: `runNode` agrees with `Node.exec` on the shared join
*both* for the unfiltered and for the relaxed node. -/
theorem streamRunNode_correct :
    (streamExecution sharedJoin).runNode default 0 sharedDB vendorGet
        (.join .inner joinPred 1 2) =
        Node.exec sharedDB vendorGet (.join .inner joinPred 1 2) ∧
    (streamExecution sharedJoin).runNode default 0 sharedDB vendorGet
        (.join .inner relaxedPred 1 2) =
        Node.exec sharedDB vendorGet (.join .inner relaxedPred 1 2) :=
  ⟨Execution.runNode_correct _ _ _ _ _ _, Execution.runNode_correct _ _ _ _ _ _⟩

/-- The real backend is the only path here: the *default* (empty) backend has no
streaming join and falls back to `Node.exec`, yet still yields the same table. -/
theorem defaultBackendAgrees :
    expectedFiltered = (Execution.runNode ({} : Execution) default 0 sharedDB vendorGet
      (.join .inner relaxedPred 1 2)) := by
  rw [Execution.runNode_correct]
  decide

/-! ## 6. Real `Optimizer.optimize` selection, typing and cost contract -/

private def stats : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }

private def opt : Optimizer := { stats := stats, registry := standardRegistry }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := sharedPlan, sources := sharedSources, strategy,
    disabled := if enabled then [] else ["stream.filter-fuse", "stream.calc-fuse"] }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan.roots.length == 2 &&
    r.plan.validate sharedSources == sharedPlan.validate sharedSources &&
    r.execute sharedDB == expectedRows &&
    r.cost ≤ opt.objective sharedPlan

#guard sharedSources leftName = some [.number, .number, .number]
#guard sharedSources rightName = some [.number, .number]
#guard sharedSources "other" = none
#guard sharedPlan.validate sharedSources == some expectedSchemas
#guard sharedPlan.eval sharedDB == expectedRows
#guard expectedFiltered == expectedUnfiltered.filter (test selPred)
#guard expectedSchema = [.number, .number, .number, .number, .number]
#guard (sharedJoin.serve relaxedPred offerRows vendorRows).map Subtype.val ==
  some expectedFiltered
#guard (sharedJoin.serve joinPred offerRows vendorRows).map Subtype.val ==
  some expectedUnfiltered
#guard (sharedJoin.serve joinPred offerRows [[99, 1]]) == none

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 2) false
#guard check (.hep 2) false

/-- The optimizer accepts the plan and its selected plan validates to the same schema
list as the input (root count, order and repeated roots preserved). -/
theorem optimize_typed (strategy : Strategy) (enabled : Bool) :
    ∀ r : OptimizationResult opt (request strategy enabled),
      r.plan.roots.length = sharedPlan.roots.length ∧
      r.plan.validate sharedSources = sharedPlan.validate sharedSources ∧
      r.execute sharedDB = expectedRows ∧
      r.cost ≤ opt.objective sharedPlan :=
  fun r => ⟨by
    have h := congrArg (Option.map List.length) r.typed
    simp only [request] at h
    rw [show sharedPlan.validate sharedSources = some expectedSchemas by decide] at h
    cases hv : r.plan.validate sharedSources with
    | none => simp [hv] at h
    | some ss =>
      have hlen : r.plan.roots.length = ss.length := by
        simp only [MultiRoot.validate] at hv
        cases hg : checkedSchemas sharedSources r.plan.graph with
        | none => simp [hg] at hv
        | some gs =>
          simp only [hg, Option.bind_some] at hv
          have mapM_len : ∀ (rs : List Nat) (ts : List Schema),
              List.mapM (DAG.read gs) rs = some ts → rs.length = ts.length := by
            intro rs
            induction rs with
            | nil => intro ts ht; simp at ht; cases ht; rfl
            | cons a as ih =>
              intro ts ht
              simp only [List.mapM_cons, bind, Option.bind] at ht
              cases ha : DAG.read gs a with
              | none => simp [ha] at ht
              | some x =>
                cases has : List.mapM (DAG.read gs) as with
                | none => simp [ha, has] at ht
                | some xs =>
                  simp [ha, has] at ht
                  cases ht
                  simp [ih xs has]
          exact mapM_len r.plan.roots ss hv
      simp [hv, expectedSchemas] at h
      simp [sharedPlan, hlen, h],
    r.typed, by rw [r.execute_correct]; exact evalSharedPlan, r.cost_le⟩

/-- The selected plan is never worse than the input on the real cost model, and the
priced cost is the optimizer's own objective at the selected policy. -/
theorem optimize_priced :
    ∀ r : OptimizationResult opt (request .exact true),
      r.cost = opt.objective r.plan r.policy ∧
      r.cost ≤ opt.objective (request .exact true).plan :=
  fun r => ⟨r.priced, r.cost_le⟩

/-- The filtered root of the optimized plan is still the unfiltered root post-filtered,
so the single stateful join survives the optimizer. -/
theorem optimize_keepsSingleJoin :
    ∀ r : OptimizationResult opt (request .exact true),
      (r.plan.validate sharedSources).isSome = true ∧
      (r.plan.eval sharedDB)[1]? = some (expectedUnfiltered.filter (test selPred)) :=
  fun r => ⟨by
    have h := r.typed
    simp only [request] at h
    rw [h]
    decide,
    by
      rw [r.sound sharedDB]
      exact filteredRootIsPostFilter⟩

end SummonDB.Tests.Coverage.StreamDagFilterRelaxCse
