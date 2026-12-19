import SummonDB

namespace SummonDB.Tests

def db : DB := fun _ => [[1], [4], [4], [5]]
def double : Expr := .mul (.col 0) (.lit 2)
def q : Plan := .filter (.gt (.col 0) (.lit 6)) (.project [double] (.scan "items"))
def pushed : Plan := .project [double] (.filter (.gt double (.lit 6)) (.scan "items"))
def cost (bp : Nat) := model { rows := fun _ => 100, selectivity := fun _ => bp }

#guard q.eval db == [[8], [8], [10]]
#guard push q == pushed
#guard cost 1000 q == 800
#guard cost 1000 pushed == 640
#guard cost 9000 pushed == 960
#guard bounded (cost 1000) [pushDown] q 0 == q
#guard bounded (cost 1000) [pushDown] q 1 == pushed
#guard perfect (cost 1000) schedule q == pushed
#guard perfect (cost 9000) schedule q == q
#guard hep schedule q 2 == pushed
#guard count (q.eval db) == 3
#guard avg (.col 0) (q.eval db) == some (26 / 3)
#guard avg (.col 0) [] == none
#guard count [] == 0
#guard (Pred.or (.const false) (.gt (.add (.lit 1) (.lit 2)) (.lit 2))).simplify == .const true
#guard (push (.filter (.eq (.col 1) (.lit 0)) (.project [] q))).eval db == [[],[],[]]
#guard (hep schedule (.filter (.const true) (.unionAll .empty q)) 1) == pushed
#guard (Plan.join (.eq (.col 0) (.col 1)) (.scan "a") (.scan "b")).eval db |> List.length |> (· == 6)

example (s : Stats) (a : AggregatePlan) (db : DB) :
    ({a with input := perfect (model s) schedule a.input} : AggregatePlan).eval db =
    a.eval db := a.sound _ (perfect_sound _ _ _) db

end SummonDB.Tests
