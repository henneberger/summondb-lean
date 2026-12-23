import SummonDB.Rules.Recursion.Cycle
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def cycleSpec : Iteration :=
  { condition := .eq (.col 0) (.col 1), project := [.col 2], all := false, limit := 3 }

private def cycleEdges : Table :=
  [[1, 2], [1, 3], [2, 4]]

private def cycleGraph : Graph :=
  [.repeatUnion cycleSpec 0 1,
   .values [.number] [[1]],
   .values [.number, .number] cycleEdges]

/-- Real nonempty multi-hop witness for `rec.cycle-elide`:
    literal seed `[[1]]` and acyclic tree edges `[[1, 2], [1, 3], [2, 4]]` with `limit := 3`. -/
def CycleWitness : Witness :=
  { id := "rec.cycle-elide", graph := cycleGraph }

/-! ## Soundness & Witness Theorems -/

theorem cycleTopicRule_offer_sound {s : Schemas} (p : CertifiedPlan s)
    {a : Alternative p} (ha : a ∈ CycleTopicRule.offer p) :
    Refines (fun db => db.Conforms s) .bag a.output.dag p.dag ∧ a.output.dag.validate s = some p.schemas :=
  ⟨Rule.offer_preserves ha, a.validate_eq⟩

theorem cycleWitness_nonempty_iteration :
    DAG.eval CycleWitness.db CycleWitness.graph = [[1], [2], [3], [4]] := by
  decide

theorem cycleWitness_elide_exact (db : DB) :
    DAG.eval db (cycleElide.apply CycleWitness.graph) = DAG.eval db CycleWitness.graph :=
  cycleElide_equivalent CycleWitness.graph db

theorem cycleWitness_elide_validate :
    DAG.validate CycleWitness.sources (cycleElide.apply CycleWitness.graph) = some [.number] :=
  cycleElide_validate CycleWitness.sources CycleWitness.graph [.number] (by decide)

/-! ## Direct Rule Metadata & Changed-Offer Verification -/

#guard CycleTopicRule.id == "rec.cycle-elide"
#guard CycleTopicRule.phases == [.explore]
#guard CycleTopicRule.priority == 45

private def hasChangedSoundOffer (w : Witness) : Bool := Id.run do
  let m : MultiRoot := ⟨w.graph, w.roots⟩
  let some p := CertifiedPlan.check w.sources m | return false
  let offers := CycleTopicRule.offer p.val
  let rows := m.eval w.db
  let expected : Graph :=
    [.repeatUnion { cycleSpec with all := true } 0 1,
     .values [.number] [[1]],
     .values [.number, .number] cycleEdges]
  return offers.any fun a =>
    a.output.dag != m &&
    a.output.dag.graph == expected &&
    a.output.dag.eval w.db == rows &&
    a.output.dag.validate w.sources == m.validate w.sources

#guard hasChangedSoundOffer CycleWitness

/-! ## Negative Controls -/

private def cycleSources : Schemas
  | "seed" => some [.number]
  | "edges" => some [.number, .number]
  | _ => some [.number]

private def refusesCycleRule (graph : Graph) : Bool := Id.run do
  let some p := CertifiedPlan.check cycleSources (.single graph) | return false
  return (CycleTopicRule.offer p.val).isEmpty

/-- Cyclic edges (`1 → 2 → 1`): revisit on hop 2 must be refused. -/
private def cyclicGraph : Graph :=
  [.repeatUnion cycleSpec 0 1,
   .values [.number] [[1]],
   .values [.number, .number] [[1, 2], [2, 1]]]

#guard refusesCycleRule cyclicGraph

theorem cyclic_all_ne_distinct :
    { cycleSpec with all := true }.run [[1]] [[1, 2], [2, 1]] ≠
      cycleSpec.run [[1]] [[1, 2], [2, 1]] := by
  decide

/-- In-step diamond (`1 → 2, 1 → 3, 2 → 4, 3 → 4`): duplicate `4` within hop 2 must be refused. -/
private def diamondSameStepGraph : Graph :=
  [.repeatUnion cycleSpec 0 1,
   .values [.number] [[1]],
   .values [.number, .number] [[1, 2], [1, 3], [2, 4], [3, 4]]]

#guard refusesCycleRule diamondSameStepGraph

theorem diamondSameStep_all_ne_distinct :
    { cycleSpec with all := true }.run [[1]] [[1, 2], [1, 3], [2, 4], [3, 4]] ≠
      cycleSpec.run [[1]] [[1, 2], [1, 3], [2, 4], [3, 4]] := by
  decide

/-- Cross-step diamond (`1 → 2, 1 → 3, 2 → 3`): `3` revisited on hop 2 must be refused. -/
private def diamondCrossStepGraph : Graph :=
  [.repeatUnion cycleSpec 0 1,
   .values [.number] [[1]],
   .values [.number, .number] [[1, 2], [1, 3], [2, 3]]]

#guard refusesCycleRule diamondCrossStepGraph

theorem diamondCrossStep_all_ne_distinct :
    { cycleSpec with all := true }.run [[1]] [[1, 2], [1, 3], [2, 3]] ≠
      cycleSpec.run [[1]] [[1, 2], [1, 3], [2, 3]] := by
  decide

/-- Duplicate rows in seed must be refused. -/
private def dupSeedGraph : Graph :=
  [.repeatUnion cycleSpec 0 1,
   .values [.number] [[1], [1]],
   .values [.number, .number] [[1, 2]]]

#guard refusesCycleRule dupSeedGraph

theorem dupSeed_all_ne_distinct :
    { cycleSpec with all := true }.run [[1], [1]] [[1, 2]] ≠
      cycleSpec.run [[1], [1]] [[1, 2]] := by
  decide

-- Already `all := true` must be refused.
#guard refusesCycleRule
  [.repeatUnion { cycleSpec with all := true } 0 1,
   .values [.number] [[1]],
   .values [.number, .number] cycleEdges]

-- Zero iteration limit (`limit := 0`) must be refused.
#guard refusesCycleRule
  [.repeatUnion { cycleSpec with limit := 0 } 0 1,
   .values [.number] [[1]],
   .values [.number, .number] cycleEdges]

-- Non-literal seed (`.scan`) must be refused.
#guard refusesCycleRule
  [.repeatUnion cycleSpec 0 1,
   .scan "seed",
   .values [.number, .number] cycleEdges]

-- Non-literal edges (`.scan`) must be refused.
#guard refusesCycleRule
  [.repeatUnion cycleSpec 0 1,
   .values [.number] [[1]],
   .scan "edges"]

end SummonDB.Tests.Integration
