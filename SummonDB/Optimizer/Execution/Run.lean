import SummonDB.DAG.Traversal.Indexed
import SummonDB.Optimizer.Result.Core
import SummonDB.Storage.Pruning

namespace SummonDB
open DAG Physical Storage

structure Execution where
  index : IndexProvider := fun _ => none
  segments : (t : Table) → Option {ss : List Segment //
    concatSegments ss = t ∧ ∀ s ∈ ss, s.Valid} := fun _ => none

namespace Execution

def runNode (x : Execution) (p : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) : Table :=
  match n with
  | .filter pred i =>
    match x.segments (get i) with
    | none => n.exec db get
    | some ss => scanSegments pred ss.val
  | _ => runNodeWithIndex x.index p offset db get n

theorem runNode_correct (x : Execution) (p : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) :
    x.runNode p offset db get n = n.exec db get := by
  unfold runNode
  split
  · split
    · rfl
    · next ss _ =>
      rw [scanSegments_eq_filter _ _ ss.property.2, ss.property.1]
      rfl
  · exact runNodeWithIndex_correct _ _ _ _ _ _

def materialize (x : Execution) (p : Policy) (db : DB) :=
  tabulateAt (fun i => x.runNode p i db)

theorem materialize_correct (x : Execution) (p : Policy) (db : DB) (g : Graph) (i : Nat) :
    x.materialize p db g i = tables db g :=
  tabulateAt_eq _ _ (fun j => x.runNode_correct p j db) g i

end Execution

namespace OptimizationResult
variable {o : Optimizer} {q : OptimizationRequest}

def execute (r : OptimizationResult o q) (db : DB) (backend : Execution := {}) :=
  let cache := backend.materialize r.policy db r.plan.graph 0
  r.plan.roots.map (read cache)

theorem execute_correct (r : OptimizationResult o q) (db : DB) (backend : Execution := {}) :
    r.execute db backend = q.plan.eval db := by
  unfold execute
  rw [Execution.materialize_correct]
  exact r.sound db

end OptimizationResult
end SummonDB
