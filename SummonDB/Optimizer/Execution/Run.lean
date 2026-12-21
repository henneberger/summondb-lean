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

theorem execute_eq_eval (r : OptimizationResult o q) (db : DB) (backend : Execution := {}) :
    r.execute db backend = r.plan.eval db := by
  unfold execute
  rw [Execution.materialize_correct]
  rfl

theorem execute_correct (r : OptimizationResult o q) {db : DB}
    (hdb : db.Conforms q.sources) (backend : Execution := {}) :
    List.Forall₂ BagEq (r.execute db backend) (q.plan.eval db) := by
  rw [r.execute_eq_eval db backend]
  have hsound := r.sound
  have hlen : r.plan.roots.length = q.plan.roots.length := hsound.roots_length_eq
  rw [List.forall₂_iff_get]
  refine ⟨by simp [MultiRoot.eval, evalRoots, hlen], fun i hi₁ hi₂ => ?_⟩
  have hi : i < r.plan.roots.length := by simpa [MultiRoot.eval_length] using hi₁
  have hrel := hsound.output_rel hi db hdb
  change BagEq (r.plan.output i db) (q.plan.output i db) at hrel
  rw [r.plan.output_eq_read_root hi db, q.plan.output_eq_read_root (hlen ▸ hi) db] at hrel
  simpa [MultiRoot.eval, evalRoots] using hrel

private theorem forall₂_bag_conforms {ts₁ ts₂ : List Table} {ss : List Schema}
    (hbag : List.Forall₂ BagEq ts₁ ts₂) (hconf : List.Forall₂ Table.Conforms ts₂ ss) :
    List.Forall₂ Table.Conforms ts₁ ss := by
  induction hbag generalizing ss with
  | nil => cases hconf; exact .nil
  | cons hperm _ ih =>
    cases hconf with
    | cons hc hrest =>
      exact .cons (List.all_eq_true.mpr fun row hrow =>
        List.all_eq_true.mp hc row (hperm.subset hrow)) (ih hrest)

theorem execute_typed (r : OptimizationResult o q) {db : DB}
    (hdb : db.Conforms q.sources) (backend : Execution := {}) :
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine forall₂_bag_conforms (r.execute_correct hdb backend) ?_
  rw [← r.original]
  exact r.input.eval_sound hdb

end OptimizationResult
end SummonDB
