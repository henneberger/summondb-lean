import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinPrune
open DAG Verification

private def rules := windowFamily.filter (·.id == "win.prune")
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def wFns : List WindowFn := [.rowNumber, .rank, .lead 1 1 (.num 99)]
private def w : Window := { partitionBy := [0], functions := wFns }
private def input : MultiRoot := ⟨[.project [.col 1] 1, .window w 2, .scan "events"], [0]⟩
private def done : MultiRoot := ⟨[.project [.col 1] 0, .window {w with functions := []} 2, .scan "events"], [0]⟩
private def sources : Schemas := fun _ => some [.number, .number]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem probe : MultiRoot.step (windowPruneRule.toPass "win.prune") input = done := by
  decide

end SummonDB.Tests.Coverage.WinPrune
