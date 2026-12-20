import SummonDB.Optimizer
import SummonDB.Storage.AdvancedIndex

namespace SummonDB.Tests.Coverage.AccessZigzagJoin
open DAG Storage.AdvancedIndex

-- GAP: access.zigzag-join has no registered rewrite rule in standardRegistry;
-- this test runs Posting.zigzag end-to-end through Optimizer.optimize and
-- OptimizationResult.execute with Execution.advanced.posting.
private def rows : Table :=
  [[42,1],[42,0],[7,1],[.null,1],[42,1],[42,1]]
private def customer : Pred := .eq (.col 0) (.lit 42)
private def status : Pred := .eq (.col 1) (.lit 1)

private def joinPostings (other : Table) (left right : List Nat) : Option Posting := do
  let a ← Posting.check rows customer left
  let b ← Posting.check other status right
  a.zigzag b

private def result := joinPostings rows [0,1,4,5] [0,2,3,4,5]

private def sources : Schemas := fun _ => some [.number, .number]
private def data : DB := fun _ => rows
private def plan : MultiRoot := ⟨[.filter (.and customer status) 0, .scan "items"], [0, 1, 0]⟩
private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide) }
private def backend : Execution := { advanced := some { posting := result } }

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize { plan, sources, strategy } | return false
  return r.execute data backend == [[[42,1],[42,1],[42,1]], rows, [[42,1],[42,1],[42,1]]] &&
    r.plan.validate sources == plan.validate sources &&
    r.cost <= opt.objective plan

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

theorem gathered (page : Posting) :
    page.data.gather page.ids = page.source.filter (test page.pattern) :=
  page.valid

theorem regression : intersectIds 9 [0,1,4,5] [0,2,3,4,5] = [0,4,5] := by decide

#guard result.map (·.ids) == some [0,4,5]
#guard result.map (·.pattern) == some (.and customer status)
#guard result.map (fun a => a.data.gather a.ids) == some [[42,1],[42,1],[42,1]]
#guard (joinPostings rows [0,1,4] [0,2,3,4,5]).isNone
#guard (joinPostings [[7,1]] [0,1,4,5] [0]).isNone
#guard intersectIds 8 [0,1] [4,5] == []
#guard intersectIds 8 [] [0,4] == []
#guard intersectIds 8 [4,4] [4] == [4]

end SummonDB.Tests.Coverage.AccessZigzagJoin
