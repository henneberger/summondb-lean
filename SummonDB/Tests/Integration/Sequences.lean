import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def arrays : Node :=
  .values [.array .number] [[.array [.num 2,.null,.num 2]],[.array []],[.array [.num 5]]]

private def recent (k : JoinKind) (desc : Bool) : Witness :=
  {id := "phys.asof-join", roots := [0,1,0], graph :=
    [.correlate k (.and (.neg (.gt (.col 1) (.col 0))) (.const true)) (some 1) 1 0,
     .sort [{col := 0, descending := desc}] 0 none 1,
     .values [.number] [[3],[.null],[0],[4]],
     .values [.number,.number] [[2,7],[4,9],[2,6],[.null,8]]]}

def sequences : List Witness :=
  [{id := "win.row-pattern-optimize", graph :=
      [.matchRows [.gt (.col 0) (.lit 1)] 0, .values [.number] [[2],[.null],[1],[2]]]},
   {id := "subq.unnest-uncollect", roots := [0,1,0], graph :=
      [.uncollect 1 true 0, .correlate .inner (.const true) none 0 1,
       .values [.number] [[8]], arrays]},
   recent (.left 2) true]

#guard sequences.all checkWitness
#guard checkWitness (recent .inner true)
#guard eval Tests.db (recent (.left 2) true).graph ==
  [[3,2,7],[.null,.null,.null],[0,.null,.null],[4,4,9]]
#guard !checkWitness (recent (.left 2) false)
#guard !checkWitness {id := "win.row-pattern-optimize", graph :=
  [.matchRows [.const true,.const true] 0, .scan "a"]}
#guard !checkWitness {id := "subq.unnest-uncollect", graph :=
  [.uncollect 1 true 0, .correlate .inner (.const true) none 0 1,
   .values [.number] [[8],[9]], arrays]}

private def magnitude := Expr.abs (.col 0)

def generated : Witness :=
  {id := "expr.gc-substitute", roots := [0,1,0], graph :=
    [.filter (.gt magnitude (.lit 1)) 0, .project [.col 0, magnitude] 0,
     .values [.number] [[.num (-2)],[.null],[1],[2]]]}

#guard checkWitness generated
#guard checkWitness {generated with graph := [.project [magnitude, .col 0] 0,
    .project [.col 0, magnitude] 0, .scan "a"]}
#guard !checkWitness {generated with graph := [.filter (.gt magnitude (.lit 1)) 0,
    .project [.col 0, .col 0] 0, .scan "a"]}

end SummonDB.Tests.Integration
