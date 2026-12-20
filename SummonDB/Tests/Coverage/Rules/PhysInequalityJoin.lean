import SummonDB.Optimizer
import SummonDB.Physical.Join
import SummonDB.Physical.Join.Kinds
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysInequalityJoin

open DAG SummonDB.Physical

/-!
# `phys.inequality-join` — certified contract on the real join-selection primitive

-- GAP: There is no dedicated IEJoin / piecewise-merge sort-based operator for
-- inequality-only join predicates anywhere in production: `PhysicalJoinAlgo` has exactly
-- `.nestedLoop`, `.hashIndex spec` and `.indexLookup spec`, and the topic id
-- `phys.inequality-join` does not occur in `standardRules` / `standardRegistry`
-- (so no `Evidence` entry is emitted for this topic; `audit` would reject a
-- registration claim that does not exist).

The closest real production primitive is the physical inner-join selector
`SummonDB.Physical.selectInnerJoin` together with
`SummonDB.Physical.execInnerJoin`.  This test pins the *actual* behaviour that a
range/inequality join exercises:

* A predicate with **only inequality conjuncts** (`a.s <= b.t AND a.e >= b.u`) yields an
  **ineligible** `EquiJoinSpec`, so `selectInnerJoin` returns `.nestedLoop` with cost
  exactly equal to the nested-loop score — never a cheaper hash/index plan.
* The selected algorithm executes the exact relational semantics of `joinRows .inner`,
  including NULL comparison rejection and duplicate preservation.
* A mixed predicate (equi key **plus** inequality residual) keeps the certified key and
  carries the inequalities as `spec.residual`, and the residual is evaluated exactly.

All numbered `def`s below are independent expectations written out by hand, not values
recovered from the implementation.
-/

/-! ## 1. Concrete schema, tables and the inequality-only predicate -/

private def schema2 : Schema := [.number, .number]

/-- Two-column left table: `(s, e)` intervals, one NULL, one duplicate interval. -/
private def intervals : Table :=
  [[1, 10], [5, 5], [4, 9], [4, 9], [.null, 3], [7, 2]]

/-- Two-column right table: `(t, u)` points/ranges, one NULL, one duplicate. -/
private def probes : Table :=
  [[3, 8], [6, 1], [3, 8], [.null, 4], [1, 10]]

/-! ### Independent expected output, written out by hand

`a.s <= b.t` and `a.e >= b.u`, evaluated for every pair (NULL comparisons are never true):

* `[1,10]`: vs `[3,8]` → 1≤3 ∧ 10≥8 ✔; vs `[6,1]` → 1≤6 ∧ 10≥1 ✔;
  vs `[3,8]` ✔; vs `[.null,4]` ✘; vs `[1,10]` ✔
* `[5,5]`: vs `[6,1]` → 5≤6 ∧ 5≥1 ✔; others ✘ (`5≤3` false, `5≤1` false)
* `[4,9]`: vs `[3,8]` ✘ (`4≤3` false); vs `[6,1]` ✔; vs `[3,8]` ✘; vs `[1,10]` ✘
* `[4,9]` (duplicate row): identical ✔ set
* `[.null,3]`: never true ✘ (NULL on the left)
* `[7,2]`: vs `[.null,4]` → 7≤.null is not true ✘; everything else needs `7 ≤ t` ✘
-/
private def expectedRange : Table :=
  [[1, 10, 3, 8], [1, 10, 6, 1], [1, 10, 3, 8], [1, 10, 1, 10],
   [5, 5, 6, 1],
   [4, 9, 6, 1],
   [4, 9, 6, 1]]

/-- The inequality-only predicate from the topic example: `a.s <= b.t AND a.e >= b.u`.
    `s <= t` is expressed as `¬(t > s)` and `e >= u` as `¬(u > e)`. -/
private def rangePred : Pred :=
  .and (.neg (.gt (.col 2) (.col 0))) (.neg (.gt (.col 3) (.col 1)))

private def sources : Schemas := fun _ => some schema2

private def slots : DB := fun n => if n == "a" then intervals else probes

/-! ## 2. The range predicate carries no equi key — selection falls back to nested loop -/

theorem rangePred_no_equi_key :
    (extractEquiSpec 2 rangePred).keys = [] ∧
    (extractEquiSpec 2 rangePred).eligible = false ∧
    (extractEquiSpec 2 rangePred).residual = rangePred := by
  decide

/-- Independent expectation: with `l = 6`, `r = 5` and no capability gates, an
    inequality-only predicate must select `.nestedLoop` with build memory `0`, and its
    cost must equal the nested-loop reference score exactly (no discount is claimed). -/
private def rangeCandidate : JoinCandidate :=
  selectInnerJoin {} {} schema2 intervals.length probes.length rangePred

theorem rangePred_selects_nested_loop :
    rangeCandidate.algo = .nestedLoop ∧
    rangeCandidate.requiresBuildMemory = 0 ∧
    rangeCandidate.estimatedCost =
      estimateInnerJoinCost {} intervals.length probes.length rangePred .nestedLoop := by
  decide

/-- Even with a prebuilt right index advertised on the very columns that would be the
    key, an inequality-only predicate must not be promoted: `spec.rightCols` is empty. -/
private def eagerCaps : JoinCapabilities :=
  { hasRightIndex := fun _ => true, maxBuildRows := some 1000 }

theorem rangePred_never_promoted :
    (selectInnerJoin {} eagerCaps schema2 intervals.length probes.length rangePred).algo =
        .nestedLoop ∧
    (extractEquiSpec 2 rangePred).rightCols = [] := by
  decide

/-- The selected algorithm is exactly the logical semantics on the hand-written tables. -/
theorem rangePred_exec_exact :
    execInnerJoin rangeCandidate.algo none rangePred intervals probes = expectedRange ∧
    joinRows .inner rangePred intervals probes = expectedRange := by
  decide

/-! ## 3. Positive control: the same schema with an equi key is promoted to a hash plan

A mixed predicate `col 0 = col 2 ∧ ¬(col 3 > col 1)` — an equi key plus an inequality
residual — must be recognised as eligible, and the residual must stay in `spec.residual`
rather than being dropped. -/

private def mixedPred : Pred :=
  .and (.eq (.col 0) (.col 2)) (.neg (.gt (.col 3) (.col 1)))

private def mixedSpec : EquiJoinSpec := extractEquiSpec 2 mixedPred

theorem mixedPred_spec_shape :
    mixedSpec.keys = [⟨0, 0⟩] ∧
    mixedSpec.residual = .neg (.gt (.col 3) (.col 1)) ∧
    mixedSpec.eligible = true := by
  decide

private def mixedLeft : Table := [[1, 2], [1, 9], [2, 1], [.null, 1]]
private def mixedRight : Table := [[1, 5], [2, .null], [1, 8]]

/-- Independent hand evaluation of
    `a.0 = b.0 ∧ ¬(b.1 > a.1)` on `mixedLeft × mixedRight`:
    * `[1,2]`: b=`[1,5]` → 1=1 ∧ 5>2 is true so ¬ is false ✘; b=`[1,8]` → ✘ (2 keys `col 0 = col 2` need b.0 = a.0)
      actually `col 0` is left col 0 = 1 and `col 2` is right col 0. b=`[1,5]`: 5>2 → ¬ false ✘;
      b=`[1,8]`: 8>2 ✘; b=`[2,.null]`: 1≠2 ✘.
    * `[1,9]`: b=`[1,5]` → 1=1 ∧ ¬(5>9) ✔; b=`[1,8]` → ✔; b=`[2,.null]` → 1≠2 ✘.
    * `[2,1]`: b=`[2,.null]` → 2=2 ∧ ¬(.null > 1) — NULL comparison is not true, so
      `gt` yields not-true and its negation keeps the row ✔; b=`[1,*]` ✘.
    * `[.null,1]`: key is NULL → ✘.
-/
private def mixedExpected : Table :=
  [[1, 9, 1, 5], [1, 9, 1, 8], [2, 1, 2, .null]]

theorem mixedPred_promoted_and_exact :
    (selectInnerJoin {} {} schema2 mixedLeft.length mixedRight.length mixedPred).algo =
        .hashIndex mixedSpec ∧
    execInnerJoin (.hashIndex mixedSpec) none mixedPred mixedLeft mixedRight = mixedExpected ∧
    joinRows .inner mixedPred mixedLeft mixedRight = mixedExpected := by
  decide

/-! ## 4. Empty inputs and a near-miss predicate (one inequality too many) -/

/-- An unsatisfiable pair of inequalities over the same columns: `¬(b.t > a.s)` and
    `¬(a.s > b.t)` are satisfiable (`a.s = b.t`), but `a.e >= b.u` combined with
    `a.e < b.u` is not.  Here: `¬(b.u > a.e) ∧ (b.u > a.e)` is contradictory, so the
    join yields no rows at all on any database. -/
private def nearMissPred : Pred :=
  .and (.neg (.gt (.col 3) (.col 1))) (.gt (.col 3) (.col 1))

theorem nearMiss_pred_empty :
    (selectInnerJoin {} {} schema2 intervals.length probes.length nearMissPred).algo =
        .nestedLoop ∧
    execInnerJoin .nestedLoop none nearMissPred intervals probes = [] ∧
    joinRows .inner nearMissPred intervals probes = [] := by
  decide

theorem nearMiss_all_db :
    ∀ (db : DB) (get : Nat → Table) (i j : Nat),
      execInnerJoin
        (selectInnerJoin {} {} schema2 (get i).length (get j).length nearMissPred).algo
        none nearMissPred (get i) (get j) = [] := by
  intro db get i j
  have hsel : (selectInnerJoin {} {} schema2 (get i).length (get j).length nearMissPred).algo
      = .nestedLoop := rfl
  rw [hsel]
  simp only [execInnerJoin, nestedLoopInnerJoin_eq_joinRows]
  apply joinRows_inner_of_test_false
  intro r
  cases h1 : test (.neg (.gt (.col 3) (.col 1))) r <;>
    cases h2 : test (.gt (.col 3) (.col 1)) r <;> simp [test_and, h1, h2]

/-- Empty left input: the selected algorithm returns no rows for any right table. -/
theorem empty_left_no_rows :
    execInnerJoin rangeCandidate.algo none rangePred [] probes = [] ∧
    execInnerJoin rangeCandidate.algo none rangePred intervals [] = [] := by
  decide

/-! ## 5. Sorted/streaming ordering contract used by any sort-based range operator

`orderProperty` is the certified guarantee a downstream streaming/merge consumer relies
on: a semi or anti join preserves the outer sort order, an inner join with an empty key
list publishes no order guarantee.  A sort-based inequality join therefore cannot claim
an output order from an `.inner` inequality join — checked explicitly here. -/

private def sortKeys : List SortKey := [{col := 0, descending := false, nullsFirst := false}]

private def orderedIntervals : Table := [[1, 10], [4, 9], [4, 9], [5, 5], [7, 2]]

theorem inequality_inner_join_publishes_no_order :
    orderProperty.derive (fun _ => sortKeys) (.join .inner rangePred 0 1) = [] ∧
    orderProperty.derive (fun _ => sortKeys) (.join .semi rangePred 0 1) = sortKeys ∧
    orderProperty.derive (fun _ => sortKeys) (.join .anti rangePred 0 1) = sortKeys := by
  decide

/-- A sort-based inequality join must therefore sort its own output; the contract used
    by `Physical.orderSatisfiesGrouping` shows an empty order list never satisfies a
    grouping request on column 0. -/
private def groupingSpec : Grouping := {keys := [.col 0], calls := [{fn := .count}]}

theorem inequality_join_order_insufficient :
    orderSatisfiesGrouping (orderProperty.derive (fun _ => sortKeys)
        (.join .inner rangePred 0 1)) groupingSpec = false ∧
    orderSatisfiesGrouping sortKeys groupingSpec = true := by
  decide

/-! ## 6. Optimizer-level contract with the actual production optimizer -/

private def plan : MultiRoot :=
  ⟨[.join .inner rangePred 0 1, .scan "a", .scan "b"], [0, 2, 0]⟩

private def optimizeRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else standardRules.map (·.id) }

/-- Independently written expected output of `plan.eval slots` on the hand-written
    tables: the join plus the repeated root 0 and the shared scan `"b"`. -/
private def expectedRoots : List Table :=
  [expectedRange, probes, expectedRange]

private def optimizerCheck (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let opt : Optimizer :=
    { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }
  let some r := opt.optimize (optimizeRequest strategy enabled) | return false
  let baseline := opt.objective plan
  -- Logical plan is untouched on this structure, and selection leaves costs unchanged.
  return r.plan == plan &&
    r.policy.hashJoins = [] &&
    r.cost == opt.objective plan r.policy &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline) &&
    r.execute slots == expectedRoots &&
    r.plan.validate sources == some [schema2, schema2, schema2] &&
    r.execute slots { } == r.execute slots

#guard optimizerCheck .exact true
#guard optimizerCheck (.bounded 1) true
#guard optimizerCheck (.hep 1) true
#guard optimizerCheck .exact false

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- Structural regression: the optimizer leaves the inequality join plan and its policy
    unchanged for every active search strategy, and the executed tables equal the
    hand-written expectation. -/
theorem regression :
    plan.eval slots = expectedRoots ∧
    plan.validate sources = some [schema2, schema2, schema2] ∧
    (selectInnerJoin {} {} schema2 intervals.length probes.length rangePred).algo
        = .nestedLoop ∧
    execInnerJoin .nestedLoop none rangePred intervals probes = expectedRange := by
  decide

/-! ## 7. All-database semantics of the selected algorithm

The selected algorithm for an inequality-only predicate is `.nestedLoop`, which is
definitionally `nestedLoopInnerJoin`; the certified lemma `nestedLoopInnerJoin_eq_joinRows`
gives the all-database guarantee that any operator chosen here reproduces `joinRows`. -/

theorem rangePred_all_db (db : DB) (get : Nat → Table) (i j : Nat) :
    execInnerJoin
      (selectInnerJoin {} {} schema2 (get i).length (get j).length rangePred).algo
      none rangePred (get i) (get j) = joinRows .inner rangePred (get i) (get j) :=
  selectInnerJoin_sound {} {} schema2 (get i).length (get j).length rangePred
    (get i) (get j) none (fun _ h => by simp at h)

/-- End-to-end: the selected physical inner join agrees with the frozen logical node
    execution on any conforming database. -/
theorem rangePred_node_exec (db : DB) (get : Nat → Table) (i j : Nat)
    (hAcc : (get i).all schema2.accepts = true) :
    execInnerJoin
        (selectInnerJoin {} {} schema2 (get i).length (get j).length rangePred).algo
        none rangePred (get i) (get j) =
      (DAG.Node.join .inner rangePred i j).exec db get :=
  selectInnerJoin_node_exec_eq db get {} {} schema2 (get i).length (get j).length rangePred
    i j none (fun _ h => by simp at h)

end SummonDB.Tests.Coverage.PhysInequalityJoin
