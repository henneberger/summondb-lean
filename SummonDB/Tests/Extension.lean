import SummonDB.Tests.PassFixture
import SummonDB.Optimizer
import SummonDB.Statistics.Collection
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests
open DAG

def reflexivity : Scalar where
  pred
    | .notDistinct x y => if x = y then .const true else .notDistinct x y
    | p => p
  pred_sound := by
    intro r p
    cases p <;> simp [Pred.eval]
    split <;> simp_all [Pred.eval]

def normalizeFilters := (Local.batch [reflexivity.localRule, reduction.localRule]).toPass "normalizeFilters"

def combined := Pass.group "cleanup" [normalizeFilters, trivial]

def configured : Optimizer where
  stats := Stats.collect db
  passes := [combined]

def redundant : Graph :=
  [.filter (.and (.notDistinct double double) (.const true)) 0, .scan "items"]

#guard step normalizeFilters redundant == [.filter (.const true) 0, .scan "items"]
#guard hepGraph configured.passes redundant 1 == [.scan "items"]
#guard configured.graph redundant == [.scan "items"]
#guard configured.graph redundant (some 1) == [.scan "items"]
#guard configured.graph redundant (some 0) == redundant
#guard eval db (configured.graph redundant) == eval db redundant
#guard step normalizeFilters [.filter (.notDistinct (.col 0) (.lit 1)) 0, .scan "items"] ==
  [.filter (.notDistinct (.col 0) (.lit 1)) 0, .scan "items"]

def danglingFixture : RootFixture where
  name := "dangling"
  apply
    | [.values [] []] => [.tableSpool 0]
    | g => g
  sound := by intro db g; split <;> rfl

def dangling := danglingFixture.pass

#guard step dangling [.values [] []] == [.values [] []]

def manyRules := (Local.batch
  (List.replicate 300 reflexivity.localRule ++ [reduction.localRule])).toPass "batch"

#guard step manyRules redundant == step normalizeFilters redundant

end SummonDB.Tests
