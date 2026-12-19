import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs

namespace SummonDB.DAG

/-- Replace a repeated instruction by a reference to its stored result. -/
def shareRule : Expansion where
  apply g n :=
    match (List.range g.length).find? (fun i => prior g i == n) with
    | some i => .bypass i
    | none => .keep n
  sound := by
    intro db g n
    split
    · next i h =>
        have he := List.find?_some h
        have e : prior g i = n := eq_of_beq he
        rw [← e, prior_exec]
        rfl
    · rfl

def share : Pass := shareRule.toPass "share"

end SummonDB.DAG
