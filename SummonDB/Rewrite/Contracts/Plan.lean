import SummonDB.Metadata.Cache.Plan
import SummonDB.Rewrite.Pass

namespace SummonDB.DAG

structure CertifiedPlan (sources : Schemas) where
  dag : MultiRoot
  schemas : List Schema
  analysis : Analysis sources dag
  typed : dag.validate sources = some schemas

namespace CertifiedPlan
variable {sources : Schemas}

theorem valid (p : CertifiedPlan sources) : p.dag.valid := MultiRoot.validate_valid p.typed

/-- Certified-plan evaluation soundness: every evaluated output table of a `CertifiedPlan`
conforms positionally to its certified output schema on any conforming database.
Supplied to 00 for physical execution (`OptimizationResult.execute_sound`). -/
theorem eval_sound (p : CertifiedPlan sources) {db : DB} (hdb : db.Conforms sources) :
    List.Forall₂ Table.Conforms (p.dag.eval db) p.schemas :=
  MultiRoot.validate_sound hdb p.typed

@[ext] theorem ext {p q : CertifiedPlan sources} (h : p.dag = q.dag) : p = q := by
  cases p with
  | mk m ss a ha =>
    cases q with
    | mk n ts b hb =>
      change m = n at h
      subst n
      have ht := Option.some.inj (ha.symm.trans hb)
      subst ts
      rw [Subsingleton.elim a b]

def check (sources : Schemas) (m : MultiRoot) :
    Option {p : CertifiedPlan sources // p.dag = m} :=
  let a := Analysis.build sources m
  match h : a.validate with
  | none => none
  | some ss => some ⟨⟨m, ss, a, a.validate_eq.symm.trans h⟩, rfl⟩

theorem check_isSome (s : Schemas) (m : MultiRoot) :
    (check s m).isSome = (m.validate s).isSome := by
  unfold check
  dsimp only
  split <;> rename_i h <;> rw [Analysis.validate_eq] at h <;> simp [h]

theorem check_eq_none_of_validate_none (s : Schemas) (m : MultiRoot)
    (h : m.validate s = none) : check s m = none := by
  have his : (check s m).isSome = false := by rw [check_isSome, h]; rfl
  cases hc : check s m with
  | none => rfl
  | some _ => simp [hc] at his

theorem check_eq_none_of_invalid (s : Schemas) (m : MultiRoot)
    (h : m.valid = false) : check s m = none := by
  apply check_eq_none_of_validate_none
  cases hv : m.validate s with
  | none => rfl
  | some ss =>
    have hvalid := MultiRoot.validate_valid hv
    rw [h] at hvalid
    cases hvalid

end CertifiedPlan
end SummonDB.DAG
