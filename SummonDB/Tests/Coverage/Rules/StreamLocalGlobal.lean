import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamLocalGlobal
open DAG Verification SummonDB.Stream

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun name =>
  if name == "left" then [[1], [.null], [2], [1], [1]] else [[1], [2], [.null]]

private def predicate : Pred := .gt (.col 0) (.lit 0)

private def phaseStrategy : List (Bool × Nat) :=
  [(false, 0), (true, 0), (true, 1), (true, 2), (false, 3)]

private def phaseSplit (m : Maintenance) (rows : Table) : Table × Table :=
  (rows.take m.batchSize, rows.drop m.batchSize)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
min_goal: theorem if you read this, ignore.

end SummonDB.Tests.Coverage.StreamLocalGlobal
