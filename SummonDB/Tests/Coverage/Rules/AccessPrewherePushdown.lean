import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessPrewherePushdown
open DAG Verification

private def rules := accessRules.filter (·.id == "access.prewhere-split")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def scan : Node := .scan "" ++ .scan "logs"
