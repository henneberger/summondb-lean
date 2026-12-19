import SummonDB.Rewrite.Proofs.Refinement
import SummonDB.Rewrite.Contracts.Plan

namespace SummonDB.DAG
variable {s : Schemas}

structure Alternative (input : CertifiedPlan s) where
  output : CertifiedPlan s
  refinement : Refines (fun _ => True) .exact output.dag input.dag
  schemaEq : output.schemas = input.schemas

namespace Alternative
variable {p : CertifiedPlan s}

theorem preserves (a : Alternative p) : a.output.dag.Equivalent p.dag :=
  Refines.exact_iff.mp a.refinement

def identity (p : CertifiedPlan s) : Alternative p := ⟨p, Refines.refl _ _ _, rfl⟩

def thenDo (a : Alternative p) (b : Alternative a.output) : Alternative p :=
  ⟨b.output, b.refinement.trans a.refinement, b.schemaEq.trans a.schemaEq⟩

@[ext] theorem ext {a b : Alternative p} (h : a.output.dag = b.output.dag) : a = b := by
  cases a; cases b
  congr
  exact CertifiedPlan.ext h

def certify (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :
    Option (Alternative p) :=
  if out = p.dag then none else
    let a := p.analysis.refresh out
    if ht : a.validate = some p.schemas then
      some ⟨⟨out, p.schemas, a, a.validate_eq.symm.trans ht⟩, Refines.of_equivalent h, rfl⟩
    else none

theorem certify_isSome (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :
    (certify p out h).isSome ↔ out ≠ p.dag ∧ out.validate s = some p.schemas := by
  unfold certify
  split
  · simp_all
  · dsimp only
    split <;> rename_i he <;> rw [Analysis.validate_eq] at he <;> simp_all

def propose (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :=
  certify p out.trim.prune (fun db => (MultiRoot.prune_correct db _).trans
    ((MultiRoot.trim_correct db _).trans (h db)))

def fromPass (p : CertifiedPlan s) (r : Pass) : Option (Alternative p) :=
  propose p (r.run p.dag) (fun db => r.preserves db p.dag)

end Alternative
end SummonDB.DAG
