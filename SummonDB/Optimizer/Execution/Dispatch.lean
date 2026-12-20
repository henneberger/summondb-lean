import SummonDB.Physical.Join.Recursive
import SummonDB.Optimizer.Execution.Batch

namespace SummonDB.Execution
open DAG Physical Storage

def runNode (x : Execution) (p : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) : Table :=
  if (p.decisionAt offset).isSome then runNodeWithIndex x.index p offset db get n else
  match x.stream.bind (fun m => m.offer db get n) <|>
      x.connector.bind (fun c => c.offer db get n) <|>
      x.adaptive.bind (fun a => a.offer db get n) <|>
      x.analytic.bind (fun a => a.offer db get n) <|>
      x.advanced.bind (fun a => a.offer db get n) <|>
      x.packed.bind (fun a => a.offer db get n) <|>
      Recursive.offer p.maxBuildRows db get n <|>
      x.search.offer db get n <|>
      (if x.compiled then Compiled.offer db get n else none) with
  | some out => out.val
  | none => x.runBatch p offset db get n

theorem runNode_correct (x : Execution) (p : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) :
    x.runNode p offset db get n = n.exec db get := by
  unfold runNode
  split
  · exact runNodeWithIndex_correct ..
  split
  · next out _ => exact out.property
  · exact runBatch_correct ..

end SummonDB.Execution
