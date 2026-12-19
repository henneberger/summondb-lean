import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG
variable {s : Schemas} {p : CertifiedPlan s}

def Rule.follow (r : Rule) (a : Alternative p) : List (Alternative p) :=
  (r.offer a.output).map a.thenDo

def Registry.round (rs : List Rule) (a : Alternative p) : Alternative p :=
  rs.foldl (fun current rule => (rule.follow current).headD current) a

def Registry.saturate (rs : List Rule) (a : Alternative p) : Nat → Alternative p
  | 0 => a
  | fuel + 1 =>
    let b := round rs a
    if b.output.dag = a.output.dag then a else saturate rs b fuel

theorem Registry.stable (rs : List Rule) (a : Alternative p)
    (h : (round rs a).output.dag = a.output.dag) (fuel : Nat) :
    saturate rs a fuel = a := by
  cases fuel <;> simp [saturate, h]

end SummonDB.DAG
