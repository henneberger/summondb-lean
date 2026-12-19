import SummonDB.Rewrite.Contracts.Plan

namespace SummonDB.DAG
variable {s : Schemas}

structure Alternative (input : CertifiedPlan s) where
  output : CertifiedPlan s
  preserves : output.dag.Equivalent input.dag
  schemaEq : output.schemas = input.schemas

namespace Alternative
variable {p : CertifiedPlan s}

def identity (p : CertifiedPlan s) : Alternative p := ⟨p, MultiRoot.equivalent_refl _, rfl⟩

def thenDo (a : Alternative p) (b : Alternative a.output) : Alternative p :=
  ⟨b.output, MultiRoot.equivalent_trans b.preserves a.preserves, b.schemaEq.trans a.schemaEq⟩

@[ext] theorem ext {a b : Alternative p} (h : a.output.dag = b.output.dag) : a = b := by
  cases a; cases b
  congr
  exact CertifiedPlan.ext h

def certify (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :
    Option (Alternative p) :=
  if out = p.dag then none else
    let a := p.analysis.refresh out
    if ht : a.validate = some p.schemas then
      some ⟨⟨out, p.schemas, a, a.validate_eq.symm.trans ht⟩, h, rfl⟩
    else none

theorem certify_isSome (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :
    (certify p out h).isSome ↔ out ≠ p.dag ∧ out.validate s = some p.schemas := by
  unfold certify
  split
  · simp_all
  · dsimp only
    split <;> rename_i he <;> rw [Analysis.validate_eq] at he <;> simp_all

def fromPass (p : CertifiedPlan s) (r : Pass) : Option (Alternative p) :=
  let out := (r.run p.dag).trim.prune
  certify p out (fun db => (MultiRoot.prune_correct db _).trans
    ((MultiRoot.trim_correct db _).trans (r.preserves db p.dag)))

end Alternative
end SummonDB.DAG
