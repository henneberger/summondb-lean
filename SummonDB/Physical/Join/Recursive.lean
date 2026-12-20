import SummonDB.Physical.Join.EquiIndex

namespace SummonDB.Physical
open DAG

namespace Recursive

def advance (spec : Iteration) (links : Table) (index : EquiIndex) (delta : Table) :=
  let w := spec.project.length
  let key := extractEquiSpec w spec.condition
  let pairs := if delta.all (fun row => row.length == w) then
      index.probeInner key delta
    else nestedLoopInnerJoin spec.condition delta links
  pairs.map (project spec.project)

theorem advance_eq (spec : Iteration) (links : Table) (idx : EquiIndex)
    (cols : idx.cols = (extractEquiSpec spec.project.length spec.condition).rightCols)
    (valid : idx.Matches links) :
    advance spec links idx = fun delta =>
      (joinRows .inner spec.condition delta links).map (project spec.project) := by
  funext delta
  simp only [advance]
  split
  · next h =>
    have width : ∀ r ∈ delta, r.length = spec.project.length :=
      fun r hr => eq_of_beq (List.all_eq_true.mp h r hr)
    rw [idx.probeInner_extract_eq_joinRows _ _ _ _ cols valid width]
  · rw [nestedLoopInnerJoin_eq_joinRows]

def indexed (spec : Iteration) (seed links : Table) (idx : EquiIndex) :=
  iterateRows spec.all spec.limit seed (advance spec links idx)

theorem indexed_eq (spec : Iteration) (seed links : Table) (idx : EquiIndex)
    (cols : idx.cols = (extractEquiSpec spec.project.length spec.condition).rightCols)
    (valid : idx.Matches links) :
    indexed spec seed links idx = spec.run seed links := by
  rw [indexed, advance_eq spec links idx cols valid]
  rfl

def offer (maxBuildRows : Option Nat) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .repeatUnion spec i j => do
    guard (spec.limit > 1)
    let key := extractEquiSpec spec.project.length spec.condition
    guard key.eligible
    let seed := get i
    guard (!seed.isEmpty)
    let links := get j
    guard (maxBuildRows.all (links.length ≤ ·))
    let idx := EquiIndex.build key.rightCols links
    return ⟨indexed spec seed links idx, indexed_eq spec seed links idx rfl
      (EquiIndex.build_matches key.rightCols links)⟩
  | _ => none

end Recursive
end SummonDB.Physical
