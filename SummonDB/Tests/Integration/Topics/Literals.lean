import SummonDB.Rules.Projection.Literals
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

/-- Integration witness for `proj.literal-lifting`: hoists constant projection slots
    across `tableSpool` by narrowing the spooled row width and restoring output positions. -/
def LiteralsWitness : Witness :=
  { id := "proj.literal-lifting"
    graph :=
      [ .tableSpool 0
      , .project [.col 0, .lit 42, .add (.lit 1) (.lit 2)] 0
      , .scan "items" ] }

#guard LiteralsTopicRule.id == "proj.literal-lifting"
#guard LiteralsTopicRule.phases == [.explore]
#guard LiteralsTopicRule.priority == 45

private def hasChangedOffer (w : Witness) : Bool := Id.run do
  let m : MultiRoot := ⟨w.graph, w.roots⟩
  let some p := CertifiedPlan.check w.sources m | return false
  let offers := LiteralsTopicRule.offer p.val
  let rows := m.eval w.db
  return offers.any fun a =>
    a.output.dag != m &&
    a.output.dag.eval w.db == rows &&
    a.output.dag.validate w.sources == m.validate w.sources

private def offerIsIdempotent (w : Witness) : Bool := Id.run do
  let m : MultiRoot := ⟨w.graph, w.roots⟩
  let some p := CertifiedPlan.check w.sources m | return false
  let changed := (LiteralsTopicRule.offer p.val).filter fun a => a.output.dag != m
  if changed.isEmpty then return false
  return changed.all fun a =>
    (LiteralsTopicRule.offer a.output).all fun b => b.output.dag == a.output.dag

private def refusesOrUnchanged (graph : Graph) (sources : Schemas := fun _ => some [.number]) : Bool :=
  Id.run do
    let m : MultiRoot := .single graph
    let some p := CertifiedPlan.check sources m | return false
    return (LiteralsTopicRule.offer p.val).all fun a => a.output.dag == m

-- Positive controls: direct changed offers via LiteralsTopicRule
#guard hasChangedOffer LiteralsWitness
#guard offerIsIdempotent LiteralsWitness

-- Interleaved constant slots (leading, middle, trailing)
#guard hasChangedOffer
  { id := "proj.literal-lifting"
    graph :=
      [ .tableSpool 0
      , .project [.lit 10, .col 0, .lit 20, .add (.col 0) (.lit 1), .mul (.lit 2) (.lit 3)] 0
      , .scan "items" ] }

-- All-constant projection (narrows spooled width from 2 to 0)
#guard hasChangedOffer
  { id := "proj.literal-lifting"
    graph :=
      [ .tableSpool 0
      , .project [.lit 7, .abs (.lit (-3))] 0
      , .scan "items" ] }

-- Constant projection slot lifted across tableSpool from a calc child
#guard hasChangedOffer
  { id := "proj.literal-lifting"
    graph :=
      [ .tableSpool 0
      , .calc (.gt (.col 0) (.lit 1)) [.lit 99, .col 0] 0
      , .scan "items" ] }

-- Multi-root witness sharing the spool and child
#guard hasChangedOffer
  { LiteralsWitness with roots := [0, 1, 0] }

-- Measurable narrowing check on splitConstSlots / narrowConstSlots?
#guard match ProjectionLiterals.narrowConstSlots? [.lit 10, .col 0, .lit 20, .add (.col 0) (.lit 1)] with
  | some (narrow, restore) =>
    narrow == [.col 0, .add (.col 0) (.lit 1)] &&
    restore == [.lit 10, .col 0, .lit 20, .col 1]
  | none => false

-- Negative controls: no measurable narrowing or non-matching shape
#guard refusesOrUnchanged
  [ .tableSpool 0
  , .project [.col 0, .add (.col 0) (.lit 1)] 0
  , .scan "items" ]

#guard refusesOrUnchanged
  [ .tableSpool 0
  , .project [] 0
  , .scan "items" ]

#guard refusesOrUnchanged
  [ .tableSpool 0
  , .calc (.gt (.col 0) (.lit 1)) [.col 0] 0
  , .scan "items" ]

#guard refusesOrUnchanged
  [ .tableSpool 0
  , .scan "items" ]

#guard Id.run do
  let m : MultiRoot := .single [.project [.col 0, .lit 42] 0, .scan "items"]
  let some p := CertifiedPlan.check (fun _ => some [.number]) m | return false
  return (LiteralsTopicRule.offer p.val).isEmpty

end SummonDB.Tests.Integration
