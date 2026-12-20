import SummonDB.Rules.SetOperation.Flatten
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def branchA : Node := .values [.number] [[1], [2]]
private def branchB : Node := .values [.number] [[3]]
private def branchC : Node := .values [.number] [[2], [4]]
private def branchD : Node := .values [.number] [[5]]

private def rightNested3 : Graph :=
  [ .union true 1 0
  , .union true 1 2
  , branchA
  , branchB
  , branchC ]

private def rightNested4 : Graph :=
  [ .union true 2 0
  , .union true 2 0
  , .union true 2 3
  , branchA
  , branchB
  , branchC
  , branchD ]

private def leftDeep3 : Graph :=
  [ .union true 0 3
  , .union true 0 1
  , branchA
  , branchB
  , branchC ]

private def unionDistinctOuter : Graph :=
  [ .union false 1 0
  , .union true 1 2
  , branchA
  , branchB
  , branchC ]

private def unionDistinctInner : Graph :=
  [ .union true 1 0
  , .union false 1 2
  , branchA
  , .values [.number] [[3], [3]]
  , branchC ]

private def emptyLeftRightNested : Graph :=
  [ .union true 1 0
  , .union true 1 2
  , .values [.number] []
  , branchB
  , branchC ]

private def factoredUnion : Graph :=
  [ .union true 0 1
  , .filter (.gt (.col 0) (.lit 1)) 1
  , .filter (.gt (.col 0) (.lit 1)) 1
  , branchA
  , branchB ]

private def intersectAllNested : Graph :=
  [ .intersect true 1 0
  , .intersect true 1 2
  , branchA
  , branchB
  , branchC ]

def FlattenWitness : Witness :=
  { id := "merge.setop-flatten"
  , graph := rightNested3 }

private def isLeftDeepUnionAll : Graph → Bool
  | [] => false
  | .union true i j :: tail =>
    match prior tail j with
    | .union true _ _ => false
    | _ =>
      match prior tail i with
      | .union true _ _ => isLeftDeepUnionAll (tail.drop i)
      | _ => true
  | _ => false
termination_by g => g.length

private def noChangedOffer (s : Schemas) (g : Graph) : Bool := Id.run do
  let m : MultiRoot := .single g
  let some p := CertifiedPlan.check s m | return false
  let offers := FlattenTopicRule.offer p.val
  return offers.all fun a => a.output.dag == m

-- Descriptor metadata checks
#guard FlattenTopicRule.id == "merge.setop-flatten"
#guard FlattenTopicRule.phases == [.explore]
#guard FlattenTopicRule.priority == 45
#guard FlattenWitness.id == FlattenTopicRule.id

-- Positive control 1: 3-branch right-nested UNION ALL -> left-deep UNION ALL preserving exact order
#guard Id.run do
  let m : MultiRoot := ⟨FlattenWitness.graph, FlattenWitness.roots⟩
  let some p := CertifiedPlan.check FlattenWitness.sources m | return false
  let rows := m.eval FlattenWitness.db
  let offers := FlattenTopicRule.offer p.val
  let changed := offers.filter fun a => a.output.dag != m
  return !isLeftDeepUnionAll FlattenWitness.graph &&
    rows == [[[1], [2], [3], [2], [4]]] &&
    !changed.isEmpty &&
    changed.all (fun a =>
      isLeftDeepUnionAll a.output.dag.graph &&
      a.output.dag.eval FlattenWitness.db == rows &&
      a.output.dag.validate FlattenWitness.sources == m.validate FlattenWitness.sources &&
      noChangedOffer FlattenWitness.sources a.output.dag.graph)

-- Positive control 2: 4-branch right-nested UNION ALL -> fully left-deep UNION ALL preserving exact order
#guard Id.run do
  let m : MultiRoot := .single rightNested4
  let some p := CertifiedPlan.check FlattenWitness.sources m | return false
  let rows := m.eval FlattenWitness.db
  let offers := FlattenTopicRule.offer p.val
  let changed := offers.filter fun a => a.output.dag != m
  return !isLeftDeepUnionAll rightNested4 &&
    rows == [[[1], [2], [3], [2], [4], [5]]] &&
    !changed.isEmpty &&
    changed.any (fun a =>
      isLeftDeepUnionAll a.output.dag.graph &&
      a.output.dag.eval FlattenWitness.db == rows &&
      a.output.dag.validate FlattenWitness.sources == m.validate FlattenWitness.sources &&
      noChangedOffer FlattenWitness.sources a.output.dag.graph)

-- Negative controls: already left-deep, UNION DISTINCT (outer/inner), empty left (Simplify),
-- shared filter branches (Factor), and non-UNION set operations
#guard noChangedOffer FlattenWitness.sources leftDeep3
#guard noChangedOffer FlattenWitness.sources unionDistinctOuter
#guard noChangedOffer FlattenWitness.sources unionDistinctInner
#guard noChangedOffer FlattenWitness.sources emptyLeftRightNested
#guard noChangedOffer FlattenWitness.sources factoredUnion
#guard noChangedOffer FlattenWitness.sources intersectAllNested

end SummonDB.Tests.Integration
