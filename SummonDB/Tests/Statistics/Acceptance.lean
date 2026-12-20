import SummonDB.Statistics.Collection
import SummonDB.Statistics.Propagation
import SummonDB.Tests.Statistics.Calibration
import SummonDB.Tests.Statistics.Planning
import SummonDB.Optimizer

namespace SummonDB.Tests.Distributions
open SummonDB.Statistics SummonDB.DAG

private def rows : Table := [[1, 5], [1, 5], [2, 8], [.null, 8]]
private def db : DB := fun n => if n = "A" then rows else [[9], [9]]
private def base := Stats.collect db
private def d := collectColumnDistribution rows 0 2
private def stale := {d with provenance := { d.provenance with stale := true }}
private def refreshed := (collectTableProfile "B" [[10],[11],[12]]).applyToStats base

#guard d.consistent && !stale.consistent
#guard d.nullCount == 1 && d.ndv == 2 && d.maxFreq == 2
#guard d.filterEqInterval 1 == CardInterval.exact 2
#guard d.filterEqInterval .null == CardInterval.exact 0
#guard d.equiJoinInterval d == CardInterval.exact 5
#guard (collectColumnDistribution [] 0).ndv == 0
#guard (collectColumnDistribution [[.null],[.null]] 0).nullCount == 2
#guard compositeNDV rows [0,1] == 2
#guard (base.columns "A" 0).distinct == some 2
#guard (base.columns "B" 0).distinct == some 1
#guard (refreshed.columns "A" 0).lower == some 1
#guard (refreshed.columns "B" 0).distinct == some 3
#guard (Expr.stats refreshed "B" (.col 0)).upper == some 12
#guard (Expr.stats refreshed "A" (.lit .null)).distinct == some 0

theorem rangeRegression :
    (d.filterGtInterval 1).Contains (rows.filter (test (.gt (.col 0) (.lit 1)))).length :=
  (collectColumnDistribution_filterGt_sound rows 0 2 10 0 (by decide) 1).2

example (g : Graph) (i : Nat) :
    (read (tabulate (rowBoundProperty base).derive g) i).holds (read (tables db g) i) :=
  rowBoundProperty_correct base db (fun _ => rfl) g i

/-!
## Product-Path Optimizer Decision Fixture (Uniform vs Skewed Equal-Row Tables)
-/

private def unif20 : Table :=
  [[1], [1], [2], [2], [3], [3], [4], [4], [5], [5],
   [6], [6], [7], [7], [8], [8], [9], [9], [10], [10]]

private def skew20 : Table :=
  (List.replicate 16 [Cell.num 1]) ++ [[2], [3], [4], [5]]

private def prodDB (leftTbl : Table) : DB := fun n =>
  if n == "left" then leftTbl else List.replicate 10 [Cell.num 1]

private def prodPlan : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 2,
    .filter (.eq (.col 0) (.lit 1)) 0,
    .scan "left",
    .scan "right"], [0, 1, 0]⟩

private def prodReq : OptimizationRequest :=
  { plan := prodPlan, sources := fun _ => some [.number] }

private def prodOpt (leftTbl : Table) : Optimizer :=
  let sp := StatsProvider.ofDB (prodDB leftTbl) ["left", "right"] 4 2 0
  { stats := sp }

#guard unif20.length == 20 && skew20.length == 20
#guard Id.run do
  let some ru := (prodOpt unif20).optimize prodReq | return false
  let some rs := (prodOpt skew20).optimize prodReq | return false
  -- Both selected plans execute identically to `prodPlan.eval` on their respective DBs
  -- while the skewed table yields a strictly higher modeled join cost than the equal-size uniform table.
  return ru.execute (prodDB unif20) == prodPlan.eval (prodDB unif20) &&
    rs.execute (prodDB skew20) == prodPlan.eval (prodDB skew20) &&
    ru.cost < rs.cost

-- Feedback changes physical selection (hash join -> nested loop -> reverts on stale epoch)
-- while preserving exact `OptimizationResult.execute` equality across all controls.
open SummonDB.Tests.Statistics.Planning in
#guard Id.run do
  let some rBase := optBase.optimize feedbackJoinReq | return false
  let some rFresh := optFresh.optimize feedbackJoinReq | return false
  let some rStale := optStale.optimize feedbackJoinReq | return false
  let some rErr := optErroneous.optimize feedbackJoinReq | return false
  let expected := feedbackJoinPlan.eval feedbackDB
  return rBase.policy.hashJoins == [(0, 1)] &&
    rFresh.policy.hashJoins == [] &&
    rStale.policy.hashJoins == [(0, 1)] &&
    rBase.execute feedbackDB == expected &&
    rFresh.execute feedbackDB == expected &&
    rStale.execute feedbackDB == expected &&
    rErr.execute feedbackDB == expected

private def estimates (s : Stats) (g : Graph) :=
  (tabulate (Cost.Node.resourceEstimate s {} {}) g).map (·.rows)

-- The same predicate on two sources must not inherit a global source hint.
private def rightFiltered : Graph :=
  [.join .inner (.eq (.col 0) (.col 1)) 0 1,
   .filter (.eq (.col 0) (.lit 1)) 1, .scan "left", .scan "right"]

#guard estimates (prodOpt unif20).stats prodPlan.graph == [20,2,20,10]
#guard estimates (prodOpt skew20).stats prodPlan.graph == [160,16,20,10]
#guard estimates (prodOpt unif20).stats rightFiltered == [20,10,20,10]
#guard estimates (prodOpt skew20).stats rightFiltered == [160,10,20,10]

private def rich := StatsProvider.ofDB db ["A","B"]
private def aliases : Graph :=
  [.filter (.eq (.col 0) (.lit 8)) 0, .project [.col 1,.col 0] 0, .scan "A"]

#guard estimates (rich.toStats (some "B")) aliases == [2,4,4]
#guard estimates base [.aggregate {keys := [.col 0], calls := [{fn := .count}]} 0, .scan "A"] == [3,4]
#guard estimates rich [.aggregate {keys := [.col 0], sets := some [[],[0]], calls := [{fn := .count}]} 0,
  .scan "A"] == [4,4]

private def joinCard (k : JoinKind) :=
  estimates rich [.join k (.eq (.col 0) (.col 2)) 0 1, .scan "A", .scan "B"]

#guard joinCard .inner == [0,4,2] && joinCard .semi == [0,4,2]
#guard joinCard .anti == [4,4,2] && joinCard (.full 2 1) == [6,4,2]

private def splitProfile (epoch : Nat) : StatsProvider :=
  { base := {rows := fun _ => 4}
    fragments := fun _ => [.node (collectTableProfile "A" rows)
      [.node (collectTableProfile "left" [[1,5],[1,5]]) [],
       .node (collectTableProfile "right" (if epoch == 0 then [[2,8],[.null,8]] else [[2,8],[2,8]]) 8 10 epoch) []]] }

private def byKey : Graph := [.filter (.eq (.col 0) (.lit 2)) 0, .scan "A"]

#guard estimates (splitProfile 0) byKey == [1,4]
#guard estimates (splitProfile 1) byKey == [1,4]

#guard Id.run do
  let opt : Optimizer := {stats := rich}
  let plan : MultiRoot := ⟨[.project [.col 1] 0, .scan "A"], [0,1,0]⟩
  let some r := opt.optimize {plan, sources := fun _ => some [.number,.number]} | return false
  return r.execute db == plan.eval db && (r.statsAt 0).rowBytes == some 8 &&
    (r.statsAt 1).rowBytes == some 15 && r.resources.bytes == 152

private def composite : StatsProvider :=
  {rich with composites := fun name cols =>
    if name == "A" && cols == [0,1] then some (collectCompositeDistribution rows cols)
    else none}

private def grouped : Graph :=
  [.aggregate {keys := [.col 0, .col 1], calls := [{fn := .count}]} 0, .scan "A"]

#guard estimates rich grouped == [4,4] && estimates composite grouped == [3,4]

open SummonDB.Tests.Statistics.Planning in
#guard [Strategy.exact, .bounded 4, .hep 1].all fun strategy => Id.run do
  let opt : Optimizer := {stats := baseProvider}
  let updated : Optimizer := {stats := withFreshFeedback}
  let req := {feedbackJoinReq with strategy}
  let some a := opt.optimize req | return false
  let some b := updated.optimize req | return false
  return (a.statsAt 2).rows == 5 && (b.statsAt 2).rows == 10 &&
    a.policy.hashJoins == [(0,1)] && b.policy.hashJoins.isEmpty &&
    a.execute feedbackDB == b.execute feedbackDB && b.execute feedbackDB == req.plan.eval feedbackDB

-- A prepared hash join priced under the old estimate must not bypass the new cap.
open SummonDB.Tests.Statistics.Planning in
#guard Id.run do
  let opt : Optimizer := {stats := baseProvider}
  let some initial := opt.optimize feedbackJoinReq | return false
  let req := {feedbackJoinReq with strategy := .prepared none, cache := [initial.preparedPlan]}
  let updated : Optimizer := {stats := withFreshFeedback}
  let some next := updated.optimize req | return false
  return initial.policy.hashJoins == [(0,1)] && next.policy.hashJoins.isEmpty &&
    (next.statsAt 2).rows == 10 && next.execute feedbackDB == req.plan.eval feedbackDB

#guard Id.run do
  let old := Physical.Estimates.build rich {} {} (.single aliases)
  let newPlan := MultiRoot.single [.filter (.eq (.col 0) (.lit 8)) 0,
    .project [.col 0,.col 1] 0, .scan "A"]
  let updated := old.refresh newPlan
  return (read old.entries 0).rows == 2 && (read updated.entries 0).rows == 0 &&
    updated.entries == (Physical.Estimates.build rich {} {} newPlan).entries

end SummonDB.Tests.Distributions
