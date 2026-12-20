import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG SummonDB.Physical

private def key : Pred := .eq (.col 0) (.col 1)
private def spec := extractEquiSpec 1 key
private def data : DB := fun name =>
  if name == "l" then [[1],[1],[2],[3],[3],[.null]] else [[1],[1],[2],[.null]]
private def idx := EquiIndex.build [0] (data "r")

private def runKind (k : JoinKind) (expected : Table) : Bool := Id.run do
  let plan : MultiRoot := ⟨[.join k key 0 1, .scan "l", .scan "r"], [0,2,0]⟩
  let req : OptimizationRequest :=
    {plan, sources := fun _ => some [.number], disabled := standardRules.map (·.id)}
  let opt : Optimizer := {stats := {rows := fun _ => 100}}
  let some r := opt.optimize req | return false
  let some cut := opt.optimize {req with maxBuildRows := some 1} | return false
  let lookup := fun (cols : List Nat) => ({index := fun t => some ⟨EquiIndex.build cols t, EquiIndex.build_matches _ _⟩} : Execution)
  let outputs := [expected, data "r", expected]
  return r.policy.widthAt 0 == some 1 && (cut.policy.widthAt 0).isNone &&
    cut.execute data == outputs && r.execute data == outputs &&
    r.execute data (lookup [0]) == outputs && r.execute data (lookup [1]) == outputs

#guard runKind .semi [[1],[1],[2]]
#guard runKind .anti [[3],[3],[.null]]
#guard runKind .inner [[1,1],[1,1],[1,1],[1,1],[2,2]]
#guard runKind (.left 1) [[1,1],[1,1],[1,1],[1,1],[2,2],[3,.null],[3,.null],[.null,.null]]
#guard (idx.memoProbeInnerWithMetrics spec (data "l")).2.cacheHits == 2
#guard (idx.memoProbeAntiWithMetrics spec (data "l")).2.cacheHits == 2
#guard idx.domainFilter spec.leftCols (data "l") == [[1],[1],[2]]

private def grouped (rows : Table) (contiguous : Bool) : Bool := Id.run do
  let spec : Grouping := {keys := [.col 0], calls := [{fn := .count}, {fn := .sum (.col 1)}]}
  let m : MultiRoot := ⟨[.aggregate spec 0, .scan "data"], [0,1,0]⟩
  let opt : Optimizer := {stats := {rows := fun _ => 100}}
  let some r := opt.optimize {plan := m, sources := fun _ => some [.number,.number]} | return false
  let (out, trace) := execGroupingWithMetrics .streamAgg spec rows
  return trace.usedStream == contiguous && trace.usedFallback != contiguous &&
    r.plan == m && r.execute (fun _ => rows) == [out, rows, out] && out == spec.run rows

#guard grouped [[.null,1],[.null,2],[1,3],[1,.null],[2,4]] true
#guard grouped [[1,1],[2,2],[1,3]] false

def joinExecutionTopics : List (String × String) :=
  [("agg.streaming", "Stream contiguous grouping keys with exact fallback on a split group"),
   ("phys.memoize", "Cache repeated inner lookup buckets by equality key on a matching supplied index"),
   ("phys.memoize-antijoin", "Cache existence on anti probes without residuals and retain NULL probes"),
   ("phys.runtime-filter", "Eliminate absent and NULL keys using a build index before a semi probe"),
   ("subq.hashed-subplan", "Build RHS hash for an existential equality subplan when build limit permits")]

end SummonDB.Tests.Integration
