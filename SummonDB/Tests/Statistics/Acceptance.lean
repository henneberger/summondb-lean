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
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1,
    .filter (.eq (.col 0) (.lit 1)) 1,
    .scan "left",
    .scan "right"], [0, 1, 0]⟩

private def prodReq : OptimizationRequest :=
  { plan := prodPlan, sources := fun _ => some [.number] }

private def prodOpt (leftTbl : Table) : Optimizer :=
  let sp := StatsProvider.ofDB (prodDB leftTbl) ["left", "right"] 4 2 0
  { stats := sp.toStats (some "left") }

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

end SummonDB.Tests.Distributions
