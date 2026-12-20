import SummonDB.Storage.AdvancedIndex

namespace SummonDB.Tests.Coverage.AccessZigzagJoin
open Storage.AdvancedIndex

-- GAP: access.zigzag-join tests Posting.zigzag directly, without a planner selection claim.
private def rows : Table :=
  [[42,1],[42,0],[7,1],[.null,1],[42,1],[42,1]]
private def customer : Pred := .eq (.col 0) (.lit 42)
private def status : Pred := .eq (.col 1) (.lit 1)

private def joinPostings (other : Table) (left right : List Nat) : Option Posting := do
  let a ← Posting.check rows customer left
  let b ← Posting.check other status right
  a.zigzag b

private def result := joinPostings rows [0,1,4,5] [0,2,3,4,5]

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
