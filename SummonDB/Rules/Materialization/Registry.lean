import SummonDB.Rules.Materialization.UnionReuse
import SummonDB.Rules.Materialization.Reuse
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Materialization.Share
import SummonDB.Rules.Materialization.EquivShare
import SummonDB.Rules.Materialization.SnapshotSetOp

namespace SummonDB.DAG

def sharingRules : List Rule :=
  [.ofExpansion ⟨"materialize.share", "materialization", cleanupPhases, 50,
     fun _ => true⟩ shareRule]

/-- Extended certified materialization, spool, snapshot, and set-op reuse rules
    for Coordinator 00 integration. -/
def materializationExtendedRules : List Rule :=
  [.ofExpansion ⟨"materialize.equiv-share", "materialization", cleanupPhases, 49,
     fun _ => true⟩ Rules.Materialization.equivShareRule,
   .ofExpansion ⟨"materialize.spool-inline", "materialization", [.explore], 51,
     fun | .tableSpool _ => true | _ => false⟩ Rules.Materialization.spoolInlineRule,
   .ofExpansion ⟨"materialize.snapshot", "materialization", cleanupPhases, 48,
     fun | .snapshot .. => true | _ => false⟩ Rules.Materialization.snapshotSimplifyRule,
   .ofExpansion ⟨"merge.setop-reuse", "materialization", cleanupPhases, 47,
     fun | .union .. | .intersect .. | .minus .. => true | _ => false⟩
     Rules.Materialization.setOpReuseRule,
   .ofExpansion ⟨"mat.result-cache", "materialization", [.explore], 52,
     fun | .tableSpool .. => true | _ => false⟩ Rules.Materialization.resultCache,
   .ofExpansion ⟨"mat.partial", "materialization", [.explore], 53,
     fun | .calc .. => true | _ => false⟩ Rules.Materialization.partialCalc,
   .ofExpansion ⟨"mat.mv-rewrite", "materialization", [.explore], 54,
     fun | .aggregate .. => true | _ => false⟩ Rules.Materialization.summaryView,
   .ofExpansion ⟨"mat.residual-agg-factor", "materialization", [.explore], 55,
     fun | .aggregate .. => true | _ => false⟩ Rules.Materialization.residualAgg,
   .ofExpansion ⟨"mat.lattice-tiles", "materialization", [.explore], 56,
     fun | .aggregate .. => true | _ => false⟩ Rules.Materialization.tileRead,
   .ofExpansion ⟨"mat.param-sink", "materialization", [.explore], 57,
     fun | .aggregate .. => true | _ => false⟩ Rules.Materialization.paramSink,
   .ofExpansion ⟨"merge.view", "materialization", [.explore], 58,
     fun | .filter .. => true | _ => false⟩ Rules.Materialization.mergeView,
   .ofExpansion ⟨"mat.stream-semijoin", "materialization", [.explore], 59,
     fun | .correlate .anti .. => true | _ => false⟩ Rules.Materialization.streamAnti,
   .ofExpansion ⟨"mat.oppo-plan", "materialization", [.explore], 60,
     fun | .filter .. => true | _ => false⟩ Rules.Materialization.optionalParam,
   .ofExpansion ⟨"mat.parameterized-lookup-plan", "materialization", [.explore], 61,
     fun | .correlate .semi .. => true | _ => false⟩ Rules.Materialization.lookupParam,
   .ofExpansion ⟨"mat.sink-coalesce", "materialization", [.explore], 62,
     fun | .union true .. => true | _ => false⟩ Rules.Materialization.coalesce]

def materializationFamily : List Rule :=
  sharingRules ++ materializationExtendedRules ++ [UnionReuseTopicRule]

end SummonDB.DAG
