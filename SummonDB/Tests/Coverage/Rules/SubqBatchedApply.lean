import SummonDB.Storage.Factors

namespace SummonDB.Tests.Coverage.SubqBatchedApply
open Storage

-- GAP: subq.batched-apply is exercised at BatchRollup.offer, without a planner selection claim.
private def parents : Table := [[2], [1], [2], [.null], [3]]
private def children : Table := [[1,10], [2,20], [.null,40], [2,30], [2,30]]
private def eqKey : Pred := .eq (.col 0) (.col 1)
private def rollup := BatchRollup.build [0] children

private def run (kind : JoinKind) (p : Pred) (l r : Table) : Option Table :=
  (rollup.offer kind p l r).map Subtype.val

theorem offered_rows (kind : JoinKind) (p : Pred) (l r out : Table)
    (h : run kind p l r = some out) : out = joinRows kind p l r := by
  unfold run at h
  cases h' : rollup.offer kind p l r with
  | none => simp [h'] at h
  | some x =>
    have hx : x.val = out := by simpa [h'] using h
    exact hx.symm.trans x.property

private def expected : Table :=
  [[2,2,20], [2,2,30], [2,2,30], [1,1,10], [2,2,20], [2,2,30], [2,2,30]]

#guard run .inner eqKey parents children == some expected
#guard run .semi eqKey parents children == some [[2],[1],[2]]
#guard run .inner (.and eqKey (.gt (.col 2) (.lit 25))) parents children ==
  some [[2,2,30],[2,2,30],[2,2,30],[2,2,30]]
#guard run .semi eqKey [[.null],[3]] children == some []
#guard run .inner eqKey [] children == none
#guard run .inner eqKey parents [] == none
#guard run .inner eqKey [[2],[2,1]] children == none
#guard run .inner (.const true) parents children == none
#guard run .anti eqKey parents children == none

end SummonDB.Tests.Coverage.SubqBatchedApply
