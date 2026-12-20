import SummonDB.DAG.Core

namespace SummonDB.Tests
open DAG

def db : DB := fun _ => [[1], [4], [4], [5]]
def double : Expr := .mul (.col 0) (.lit 2)
def q : Graph := [.filter (.gt (.col 0) (.lit 6)) 0, .project [double] 0, .scan "items"]
def pushed : Graph := [.calc (.gt double (.lit 6)) [double] 1, .values [] [], .scan "items"]

def normalizedPush : Graph := [.calc (.gt (.col 0) (.lit 3)) [double] 1, .values [] [], .scan "items"]

end SummonDB.Tests
