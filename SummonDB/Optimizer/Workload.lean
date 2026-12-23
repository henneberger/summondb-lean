import SummonDB.Optimizer.Core
import SummonDB.Optimizer.MultiRootSharing
import SummonDB.DAG.Compaction.Dense

/-! Workload entry point. All roots must be bound against the same catalog
and snapshot. Scan identifiers are relation identities, never local aliases. -/
namespace SummonDB
open DAG Rules.Storage

/-- Child offsets are relative to their consumer. Validate each graph before
concatenation so a dangling reference cannot be satisfied by the next query. -/
def OptimizationRequest.ofRoots (sources : Schemas) (roots : List Graph)
    (strategy : Strategy := .bounded 4) : Option OptimizationRequest := do
  guard (!roots.isEmpty)
  let mut offsets := []
  let mut start := 0
  for g in roots do
    guard (MultiRoot.single g).valid
    offsets := start :: offsets
    start := start + g.length
  let plan : MultiRoot := ⟨roots.flatten, offsets.reverse⟩
  guard (plan.validate sources).isSome
  return {plan, sources, strategy}

namespace Optimizer

-- Discover domains from the typed plan, including the case where neither
-- consumer is an exact match for the common predicate.
def sharedDomains (m : MultiRoot) (tbl : String) : List Pred :=
  let ps := m.roots.flatMap fun r =>
    match prior m.graph r with
    | .filter p _ | .calc p _ _ =>
      match p with
      | .and a b => [p,a,b]
      | _ => [p]
    | _ => []
  ps.eraseDups.filter fun d =>
    (m.roots.countP fun r => (matchPartialDomain tbl d m.graph r).isSome) ≥ 2

private def joinKeys (m : MultiRoot) : List (String × String × Pred) :=
  (m.graph.zipIdx.filterMap fun (n,i) => do
    let .join .inner p l r := n | none
    let .scan a ← m.graph[i+1+l]? | none
    let .scan b ← m.graph[i+1+r]? | none
    return (a,b,p)).eraseDups

/-- Discover pass parameters from each live alternative. Never force a
spool into the baseline or bypass the optimizer's refinement checks. -/
private def workloadRule (name : String) (priority : Nat)
    (passes : Schemas → MultiRoot → List Pass) : Rule where
  id := "storage.workload." ++ name
  family := "storage"
  phases := [.explore]
  priority := priority
  generate {s} p :=
    if p.dag.roots.length < 2 then [] else
    (passes s p.dag).filterMap (Alternative.fromPass p)

private def scans (m : MultiRoot) : List String :=
  (m.graph.filterMap fun n => match n with
    | .scan t => some t
    | _ => none).eraseDups

def workloadRules : List Rule := [
  workloadRule "domain" 60 fun _ m =>
    (scans m).flatMap fun t => (sharedDomains m t).map (partialDomainSharePass t),
  workloadRule "predicate" 61 fun _ m =>
    (scans m).filterMap fun t =>
      if (collectFilterScanPreds t m).length ≥ 2 then some (predicateUnionScanPass t) else none,
  workloadRule "projection" 62 fun s m =>
    (scans m).filterMap fun t =>
      if (collectProjectScanExprs t m).length ≥ 2 then some (projectionUnionScanPass s t) else none,
  workloadRule "runtime-filter" 63 fun _ m =>
    (joinKeys m).filterMap fun (a,b,p) =>
      if (m.roots.countP fun r => (matchRuntimeFilterConsumer a b p m.graph r).isSome) ≥ 2
      then some (sharedRuntimeFilterPass a b p) else none,
  workloadRule "metadata" 64 fun _ m =>
    (scans m).filterMap fun t =>
      if (collectMetadataAggCalls t m).length ≥ 2 then some (sharedMetadataAggPass t) else none,
  workloadRule "consolidate" 65 fun _ _ => [consolidateMultiRootScansPass]]

def withWorkloadRules (o : Optimizer) : Optimizer :=
  {o with registry := o.registry.extendDedup workloadRules}

def optimizeWorkload (o : Optimizer) (q : OptimizationRequest) :=
  o.withWorkloadRules.optimize q

end Optimizer
end SummonDB
