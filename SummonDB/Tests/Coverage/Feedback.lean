import SummonDB.Optimizer
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.Integration
open DAG Cost

private def query : OptimizationRequest :=
  {plan := ⟨[.sort [{col := 0, descending := true}] 0 none 0, .scan "t"], [0, 1, 0]⟩
   sources := fun _ => some [.number]}

private def sig := Optimizer.planSignature query.plan

private def config (feedback : Option FeedbackSnapshot) : Optimizer :=
  {stats := {rows := fun _ => 10000, selectivity := fun _ => 1000}
   prices := {work := 0, latency := 1, spillBytes := 1}
   feedback}

private def result (feedback : Option FeedbackSnapshot) (strategy : Strategy := .exact) :=
  let o := config feedback
  let q := {query with strategy}
  (o.optimize q).bind fun r =>
    if r.execute db == q.plan.eval db && r.cost == o.objective r.plan r.policy &&
       r.cost == o.prices.price r.resources then some (r.resources, r.cost) else none

private def fresh : FeedbackSnapshot :=
  {statsEpoch := 3
   initialGrant := 65536
   persistedGrant := some {planSignature := sig, statsEpoch := 3, grantBytes := 1048576}}

private def fast := fresh.withUpdatedDOP
  {planSignature := sig, statsEpoch := 3, currentDop := 4, lastValidatedDop := 4,
   baselineLatency := 1000}

private def pressure := fast.withUpdatedPressure {pressurePct := 98, availableCap := some 65536}
private def fallback : FeedbackSnapshot := {fresh with persistedGrant := none}
private def stale := fast.withUpdatedStatsEpoch 4
private def wrongPlan : FeedbackSnapshot :=
  { fast with persistedGrant := some {planSignature := sig + 1, statsEpoch := 3, grantBytes := 1048576}
              dopState := some {planSignature := sig + 1, statsEpoch := 3, currentDop := 4,
                                lastValidatedDop := 4, baselineLatency := 1000} }

#guard Id.run do
  let some (base, baseCost) := result none | return false
  let some (parallel, parallelCost) := result (some fast) | return false
  let some (tight, tightCost) := result (some pressure) | return false
  return base.spillBytes == 0 && parallel.spillBytes == 0 && parallelCost < baseCost &&
    tight.spillBytes > 0 && tight.peakMemory == 65536 && tightCost > baseCost

#guard result (some fresh) == result none
#guard result (some stale) == result (some fallback)
#guard result (some wrongPlan) == result (some fallback)
#guard result (some fast) == result (some fast) (.bounded 1)
#guard result (some fast) == result (some fast) (.hep 1)

private def joinQuery : OptimizationRequest :=
  {plan := ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1, .scan "a", .scan "b"], [0,1,0]⟩
   sources := query.sources}

private def limited : FeedbackSnapshot :=
  {initialGrant := 6400
   grantController := {minGrant := 1, maxGrant := 100000, hBounds := by decide}}

private def joinPolicy : Physical.Policy := {decisions := [(0, .hashJoin 1)]}

private def larger := limited.withUpdatedGrant
  {planSignature := Optimizer.planSignature joinQuery.plan joinPolicy, statsEpoch := 0, grantBytes := 10000}

private def choose (feedback : FeedbackSnapshot) :=
  let o : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}
                        prices := {work := 1, spillBytes := 1000}
                        feedback := some feedback}
  (o.optimize joinQuery).bind fun r =>
    if r.execute db == joinQuery.plan.eval db && r.cost == o.objective r.plan r.policy &&
        r.cost == o.prices.price r.resources then some r.policy else none

#guard choose limited == some default
#guard choose larger == some joinPolicy

#guard choose (larger.withUpdatedStatsEpoch 1) == some default
#guard choose (larger.withUpdatedPressure {pressurePct := 0, availableCap := some 6400}) ==
  some default
#guard choose (limited.withUpdatedGrant
  {planSignature := Optimizer.planSignature joinQuery.plan, statsEpoch := 0, grantBytes := 10000}) ==
  some default

theorem adjustedResult (o : Optimizer) (q : OptimizationRequest)
    (r : OptimizationResult o q) (s : FeedbackSnapshot) (h : o.feedback = some s) :
    r.resources = s.applyGuarded (Optimizer.planSignature r.plan r.policy)
      (o.withUpdates r.plan r.policy r.selected.estimates
        (Physical.resources o.stats o.weights o.sizing r.plan r.policy)) := by
  rw [OptimizationResult.resources, r.selected.resources_eq, Physical.Estimates.resources_eq,
    Optimizer.adjustResources, h]
  rfl

def feedbackTopics : List (String × String) :=
  [("cost.memory-grant-feedback", "Reprice physical candidates for a persisted policy-specific grant with pressure and stale observation controls"),
   ("cost.dop-feedback", "Price persisted DOP under the memory guard with stale observation and epoch fallback")]

end SummonDB.Tests.Integration
