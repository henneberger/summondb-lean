import SummonDB.Tests.Statistics.Planning
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG SummonDB.Statistics Tests.Statistics.Planning SummonDB.Physical

private def secondary (fresh : Bool) : StatsProvider :=
  { baseProvider with secondary := {
      active := (· == "right"), fresh := fun _ => fresh
      rowCountHook := fun _ => some 40, ndvHook := fun _ _ => some 4 } }

private def supported : StatsProvider :=
  { baseProvider with support := {hooks := [{name := "correlated", selectivityBp? :=
      fun p => if p == corrFilterPred then some 5000 else none}]} }

private def probe (sp : StatsProvider) (useHash : Bool) : Bool := Id.run do
  let opt : Optimizer := {stats := sp.toStats (some "right")}
  let some r := opt.optimize feedbackJoinReq | return false
  let expected := feedbackJoinPlan.eval feedbackDB
  let backend : Execution := {index := fun t => some ⟨EquiIndex.build [0] t, EquiIndex.build_matches _ _⟩}
  return (r.policy.widthAt 0).isSome == useHash && r.execute feedbackDB == expected &&
    r.execute feedbackDB backend == expected

#guard probe baseProvider true && probe withFreshFeedback false && probe withStaleFeedback true
#guard probe supported false
#guard probe (secondary true) true && probe (secondary false) true
#guard ((secondary true).toStats (some "right")).selectivity corrFilterPred == 1250
#guard ((secondary true).toStats none |>.columns "right" 0).distinct == some 4

private def rangePred : Pred := .gt (.col 0) (.lit 2)
private def dive (budget : Nat) : StatsProvider :=
  { StatsProvider.ofDB feedbackDB ["left","right"] 1 0 with
    maxDiveRanges := budget
    indexes := fun n i => if n == "right" && i == 0 then some (SortedKeyIndex.build corrRightTable 0) else none }

#guard (dive 1).filterInterval "right" rangePred == CardInterval.exact 5
#guard (dive 0).filterInterval "right" rangePred != CardInterval.exact 5
#guard Id.run do
  let plan : MultiRoot := ⟨[.filter rangePred 0, .scan "right"], [0,1,0]⟩
  let opt : Optimizer := {stats := (dive 1).toStats (some "right")}
  let some r := opt.optimize {plan, sources := feedbackJoinReq.sources} | return false
  return r.execute feedbackDB == plan.eval feedbackDB &&
    Node.cardinality opt.stats (fun _ => 20) (.filter rangePred 0) == 5

def planningTopics : List (String × String) :=
  [("cost.feedback", "Fresh and stale measured selectivity control hash eligibility"),
   ("cost.secondary-stats", "Secondary row and NDV overrides with stale fallback"),
   ("cost.support-functions", "Selectivity hook changes the chosen join policy"),
   ("cost.index-dives", "Budgeted range lookup on an exact numeric index"),
   ("phys.lookup-join", "Verified index provider on repeated-root join"),
   ("cost.framework", "Memoized exact, bounded and HEP search exercised by each rule witness"),
   ("cost.proof", "Every candidate carries equivalence and root schema proofs")]

end SummonDB.Tests.Integration
