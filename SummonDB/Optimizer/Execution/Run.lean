import SummonDB.Optimizer.Execution.Dispatch
import SummonDB.Optimizer.Result.Core

namespace SummonDB
open DAG Physical

namespace Execution

def materialize (x : Execution) (p : Policy) (db : DB) :=
  let f := fun i => x.runNode p i db
  match x.scheduling with
  | none => tabulateAt f
  | some config => config.run f

theorem materialize_correct (x : Execution) (p : Policy) (db : DB) (g : Graph) (i : Nat) :
    x.materialize p db g i = tables db g := by
  have h := tabulateAt_eq (fun j => x.runNode p j db) (fun get n => n.exec db get)
    (fun j => x.runNode_correct p j db) g i
  unfold materialize
  cases x.scheduling with
  | none => exact h
  | some config => exact (config.run_eq _ g i).trans h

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

theorem execute_typed (r : OptimizationResult o q) {db : DB}
    (hdb : db.Conforms q.sources) (backend : Execution := {}) :
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hdb

end OptimizationResult
end SummonDB
