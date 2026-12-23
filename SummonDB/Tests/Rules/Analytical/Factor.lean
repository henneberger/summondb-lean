import SummonDB.Catalog.Schedule

namespace SummonDB.Tests.Factor
open DAG

private def sources : Schemas := fun _ => some [.number]
private def db : DB := fun name =>
  if name == "a" then [[2], [.null], [2], [0]] else [[1], [2], [.null]]
private def positive : Pred := .gt (.col 0) (.lit 0)
private def branch (all : Bool) (left right : Node) : MultiRoot :=
  ⟨[.union all 0 1, left, right, .scan "a", .scan "b"], [0, 1, 0]⟩

private def offers (m : MultiRoot) (expected : Option Table) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let some r := (standardRegistry.schedule []).find? (·.id == "setop.factor-union") | return false
  let xs := r.offer p.val
  match expected with
  | none => return xs.isEmpty
  | some t => return xs.any fun a =>
    a.output.dag != m && a.output.dag.eval db == m.eval db &&
    (a.output.dag.eval db).head? == some t &&
    a.output.dag.validate sources == m.validate sources

private def filters (all : Bool) := branch all (.filter positive 1) (.filter positive 1)
private def constant : List Expr := [.lit 9]

#guard offers (filters true) (some [[2], [2], [1], [2]])
#guard offers (filters false) (some [[2], [1]])
#guard offers (branch true (.project constant 1) (.project constant 1))
  (some (List.replicate 7 [9]))
#guard offers (branch true (.calc positive constant 1) (.calc positive constant 1))
  (some (List.replicate 4 [9]))
#guard offers (branch false (.project constant 1) (.project constant 1)) none
#guard offers (branch false (.calc positive constant 1) (.calc positive constant 1)) none
#guard offers (branch true (.filter positive 1) (.filter .unknown 1)) none
#guard offers (branch true (.project constant 1) (.project [.col 0] 1)) none
#guard !(standardRegistry.schedule ["setop.factor-union"]).any (·.id == "setop.factor-union")

-- The original projections hide incompatible inputs. Certification must reject
-- the proposed union before projection even though its row equation holds.
#guard offers ⟨[.union true 0 1, .project constant 1, .project constant 1,
  .values [.number] [[1]], .values [.number, .number] [[2, 3]]], [0]⟩ none

#guard Id.run do
  let some p := CertifiedPlan.check sources (filters true) | return false
  return (factorUnionAlternative.offer p.val).any fun a =>
    match a.output.dag.graph with
    | .filter pred 0 :: .union true _ _ :: _ => pred == positive
    | _ => false

theorem factor_preserves (source : DB) (m : MultiRoot) (target : Option Nat) :
    (m.rebuild factorUnionRule target).eval source = m.eval source :=
  MultiRoot.rebuild_correct _ _ _ _

end SummonDB.Tests.Factor
