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

end CertifiedPlan
end SummonDB.DAG
