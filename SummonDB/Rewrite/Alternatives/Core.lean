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

theorem identity_thenDo (a : Alternative p) :
    (identity p).thenDo a = a :=
  ext rfl

theorem thenDo_identity (a : Alternative p) :
    a.thenDo (identity a.output) = a :=
  ext rfl

theorem thenDo_assoc (a : Alternative p) (b : Alternative a.output) (c : Alternative b.output) :
    (a.thenDo b).thenDo c = a.thenDo (b.thenDo c) :=
  ext rfl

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

theorem certify_eq_none_of_eq (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag)
    (heq : out = p.dag) : certify p out h = none := by
  simp [certify, heq]

def certifyRefines (p : CertifiedPlan s) (out : MultiRoot)
    (h : Refines (fun _ => True) .exact out p.dag) : Option (Alternative p) :=
  certify p out (Refines.exact_iff.mp h)

def certifyTyped (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (ht : out.validate s = some p.schemas) : Alternative p :=
  ⟨⟨out, p.schemas, p.analysis.refresh out, ht⟩, Refines.of_equivalent h, rfl⟩

theorem certify_of_typed (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (hne : out ≠ p.dag) (ht : out.validate s = some p.schemas) :
    certify p out h = some (certifyTyped p out h ht) := by
  unfold certify certifyTyped
  rw [if_neg hne]
  have ha : (p.analysis.refresh out).validate = some p.schemas := by
    rw [Analysis.validate_eq]; exact ht
  simp [ha]

def propose (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :=
  certify p out.trim.prune (fun db => (MultiRoot.prune_correct db _).trans
    ((MultiRoot.trim_correct db _).trans (h db)))

theorem propose_isSome (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :
    (propose p out h).isSome ↔
      out.trim.prune ≠ p.dag ∧ out.trim.prune.validate s = some p.schemas :=
  certify_isSome p out.trim.prune _

def fromPass (p : CertifiedPlan s) (r : Pass) : Option (Alternative p) :=
  propose p (r.run p.dag) (fun db => r.preserves db p.dag)

theorem fromPass_isSome (p : CertifiedPlan s) (r : Pass) :
    (fromPass p r).isSome ↔
      (r.run p.dag).trim.prune ≠ p.dag ∧ (r.run p.dag).trim.prune.validate s = some p.schemas :=
  propose_isSome p (r.run p.dag) _

end Alternative
end SummonDB.DAG
