import SummonDB.Rewrite.Scheduling.HEP
import SummonDB.Rules.Predicate.Registry
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Rules.Join.Registry
import SummonDB.Rules.Sort.Registry
import SummonDB.Rules.Recursion.Registry
import SummonDB.Rules.Materialization.Registry
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Rules.Projection.Registry
import SummonDB.Rules.Access.Registry
import SummonDB.Rules.Decorrelation.Registry
import SummonDB.Rules.Window.Registry
import SummonDB.Rules.Physical.Registry
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Storage.Registry
import SummonDB.Rules.Stream.Registry

namespace SummonDB.DAG

def standardRules : List Rule :=
  [predicateFamily, aggregateFamily, joinFamily, sortFamily,
   recursionFamily, materializationFamily, setOperationFamily, projectionFamily,
   accessFamily, Rules.Decorrelation.decorrelationFamily, windowFamily, physicalFamily,
   Rules.Graph.graphFamily, storageFamily, streamFamily].flatten

-- Kernel reduction of a single Nodup check compares every pair of rule IDs.
-- Equal strings always land in the same length bucket, so it suffices to
-- check each smaller list. The bucket count only affects evaluation time.
private theorem nodupByLength (ids : List String)
    (h : (List.range 16).all (fun i => decide (ids.filter (fun s => s.length % 16 == i)).Nodup)) :
    ids.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro s
  have ok := List.all_eq_true.mp h (s.length % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hc := List.nodup_iff_count_le_one.mp (of_decide_eq_true ok) s
  simpa [List.count_filter] using hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem standardIdsUnique : (standardRules.map (·.id)).Nodup :=
  nodupByLength _ (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem standardNamed :
    standardRules.all (fun r => r.id != "" && r.family != "" && !r.phases.isEmpty) = true := by
  decide

-- Keep the rules projection cheap for downstream membership proofs. Reducing
-- (Registry.create standardRules).get recomputes the quadratic Nodup check.
def standardRegistry : Registry where
  rules := standardRules
  unique := standardIdsUnique
  named := by simpa [List.all_eq_true, and_assoc] using standardNamed

end SummonDB.DAG
