import SummonDB.Portfolio.Advisor
import SummonDB.Portfolio.StateCapacity

/-! Admission tests exercise the same API as the workload driver. -/
namespace SummonDB.Portfolio.Tests

private def mib : Nat := 1024 * 1024

-- Neither consumer can amortize the larger shared producer alone.
private def options : Array Producer :=
  #[⟨"shared", 12*mib, 110⟩, ⟨"private", 8*mib, 70⟩, ⟨"index", 8*mib, 10⟩]

private def reads : List Route :=
  [⟨"rollup", 0, ["shared"], 10⟩, ⟨"rollup", 1, ["shared"], 10⟩,
   ⟨"private", 0, ["private"], 5⟩, ⟨"combined", 2, ["index","shared"], 5⟩]

private def run (budget : Nat) (fuel := 512) : Decision :=
  (choose #[100,100,100] options reads (budget*mib) fuel).toOption.getD default

#guard run 0 == ⟨[], ["direct","direct","direct"], 0, 300, 300⟩
#guard run 8 == ⟨["private"], ["private","direct","direct"], 8*mib, 275, 275⟩
#guard run 16 == ⟨["shared"], ["rollup","rollup","direct"], 12*mib, 230, 230⟩
#guard run 128 == ⟨["shared","index"], ["rollup","rollup","combined"], 20*mib, 145, 145⟩

-- Cross-check cutoffs against full search. Every early result must admit
-- the true optimum between its lower bound and returned route cost.
#guard (List.range 32).all fun cap => (List.range 16).all fun fuel =>
  let plan := run cap fuel
  let optimum := (run cap).cost
  plan.lowerBound ≤ optimum && optimum ≤ plan.cost && plan.cost ≤ 300 &&
    plan.bytes ≤ cap*mib && plan.routes.length == 3

#guard (choose #[100] options [⟨"r", 0, ["absent"], 1⟩] 1).toOption.isNone
#guard (choose #[100] options [⟨"direct", 0, [], 1⟩] 1).toOption.isNone
#guard (choose #[100] options reads 1).toOption.isNone
#guard (choose #[] (options ++ options) [] 1).toOption.isNone
#guard (choose #[1,1,1] options (reads ++ reads) 1).toOption.isNone

end SummonDB.Portfolio.Tests
