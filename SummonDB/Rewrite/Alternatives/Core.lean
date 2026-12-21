import SummonDB.Rewrite.Proofs.Refinement
import SummonDB.Rewrite.Contracts.Plan
import SummonDB.Rewrite.Composition
import SummonDB.Rewrite.Scalar
import SummonDB.Rewrite.BagReplacement

namespace SummonDB.DAG
variable {s : Schemas}

structure Alternative (input : CertifiedPlan s) where
  output : CertifiedPlan s
  refinement : Refines (fun db => db.Conforms s) .bag output.dag input.dag
  schemaEq : output.schemas = input.schemas

namespace Alternative
variable {p : CertifiedPlan s}

theorem preserves (a : Alternative p) : Refines (fun db => db.Conforms s) .bag a.output.dag p.dag :=
  a.refinement

theorem roots_length_eq (a : Alternative p) :
    a.output.dag.roots.length = p.dag.roots.length :=
  a.refinement.roots_length_eq

theorem validate_eq (a : Alternative p) :
    a.output.dag.validate s = some p.schemas :=
  a.output.typed.trans (congrArg some a.schemaEq)

/-- Evaluation soundness for a certified alternative, keeping validation (`eval_sound`) and
output equivalence (`preserves`) as separate obligations. -/
theorem eval_sound (a : Alternative p) {db : DB} (hdb : db.Conforms s) :
    List.Forall₂ Table.Conforms (a.output.dag.eval db) p.schemas :=
  a.schemaEq ▸ a.output.eval_sound hdb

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

theorem thenDo_output (a : Alternative p) (b : Alternative a.output) :
    (a.thenDo b).output = b.output := rfl

theorem thenDo_eval (a : Alternative p) (b : Alternative a.output) :
    Refines (fun db => db.Conforms s) .bag (a.thenDo b).output.dag p.dag :=
  (a.thenDo b).preserves

theorem thenDo_schemas (a : Alternative p) (b : Alternative a.output) :
    (a.thenDo b).output.schemas = p.schemas :=
  (a.thenDo b).schemaEq

def certifyBag (p : CertifiedPlan s) (out : MultiRoot)
    (h : Refines (fun db => db.Conforms s) .bag out p.dag) : Option (Alternative p) :=
  if out = p.dag then none else
    let a := p.analysis.refresh out
    if ht : a.validate = some p.schemas then
      some ⟨⟨out, p.schemas, a, a.validate_eq.symm.trans ht⟩, h, rfl⟩
    else none

theorem certifyBag_isSome (p : CertifiedPlan s) (out : MultiRoot)
    (h : Refines (fun db => db.Conforms s) .bag out p.dag) :
    (certifyBag p out h).isSome ↔ out ≠ p.dag ∧ out.validate s = some p.schemas := by
  unfold certifyBag
  split
  · simp_all
  · dsimp only
    split <;> rename_i he <;> rw [Analysis.validate_eq] at he <;> simp_all

def certify (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :
    Option (Alternative p) :=
  certifyBag p out (Refines.of_equivalent h)

theorem certify_isSome (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :
    (certify p out h).isSome ↔ out ≠ p.dag ∧ out.validate s = some p.schemas :=
  certifyBag_isSome p out (Refines.of_equivalent h)

theorem certify_eq_none_of_eq (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag)
    (heq : out = p.dag) : certify p out h = none := by
  simp [certify, certifyBag, heq]

theorem certify_eq_none_of_validate_ne (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (hne : out.validate s ≠ some p.schemas) :
    certify p out h = none := by
  cases hc : certify p out h with
  | none => rfl
  | some a =>
    have his : (certify p out h).isSome := by simp [hc]
    exact False.elim (hne ((certify_isSome p out h).mp his).2)

theorem certify_eq_none_of_invalid (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (hinv : out.valid = false) :
    certify p out h = none := by
  apply certify_eq_none_of_validate_ne p out h
  intro hv
  have hvalid := MultiRoot.validate_valid hv
  rw [hinv] at hvalid
  cases hvalid

def certifyRefines (p : CertifiedPlan s) (out : MultiRoot)
    (h : Refines (fun _ => True) .exact out p.dag) : Option (Alternative p) :=
  certify p out (Refines.exact_iff.mp h)

theorem certifyRefines_isSome (p : CertifiedPlan s) (out : MultiRoot)
    (h : Refines (fun _ => True) .exact out p.dag) :
    (certifyRefines p out h).isSome ↔ out ≠ p.dag ∧ out.validate s = some p.schemas :=
  certify_isSome p out (Refines.exact_iff.mp h)

theorem certifyRefines_eq_none_of_validate_ne (p : CertifiedPlan s) (out : MultiRoot)
    (h : Refines (fun _ => True) .exact out p.dag) (hne : out.validate s ≠ some p.schemas) :
    certifyRefines p out h = none :=
  certify_eq_none_of_validate_ne p out (Refines.exact_iff.mp h) hne

def certifyTyped (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (ht : out.validate s = some p.schemas) : Alternative p :=
  ⟨⟨out, p.schemas, p.analysis.refresh out, ht⟩, Refines.of_equivalent h, rfl⟩

theorem certify_of_typed (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (hne : out ≠ p.dag) (ht : out.validate s = some p.schemas) :
    certify p out h = some (certifyTyped p out h ht) := by
  unfold certify certifyBag certifyTyped
  rw [if_neg hne]
  have ha : (p.analysis.refresh out).validate = some p.schemas := by
    rw [Analysis.validate_eq]; exact ht
  simp [ha]

def proposeBag (p : CertifiedPlan s) (out : MultiRoot)
    (h : Refines (fun db => db.Conforms s) .bag out p.dag) : Option (Alternative p) :=
  certifyBag p out.trim.prune
    ((Refines.of_equivalent (fun db => (MultiRoot.prune_correct db _).trans
      (MultiRoot.trim_correct db _))).trans h)

def fromTypedBagPass (p : CertifiedPlan s) (r : TypedBagPass s) : Option (Alternative p) :=
  proposeBag p (r.run p.dag) (r.preserves p.dag)

def fromBagPass (p : CertifiedPlan s) (r : BagPass) : Option (Alternative p) :=
  fromTypedBagPass p (r.toTyped s)

def propose (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :=
  certify p out.trim.prune (fun db => (MultiRoot.prune_correct db _).trans
    ((MultiRoot.trim_correct db _).trans (h db)))

theorem propose_isSome (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag) :
    (propose p out h).isSome ↔
      out.trim.prune ≠ p.dag ∧ out.trim.prune.validate s = some p.schemas :=
  certify_isSome p out.trim.prune _

theorem propose_eq_none_of_eq (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (heq : out.trim.prune = p.dag) :
    propose p out h = none :=
  certify_eq_none_of_eq p out.trim.prune _ heq

theorem propose_eq_none_of_validate_ne (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (hne : out.trim.prune.validate s ≠ some p.schemas) :
    propose p out h = none :=
  certify_eq_none_of_validate_ne p out.trim.prune _ hne

theorem propose_eq_none_of_invalid (p : CertifiedPlan s) (out : MultiRoot)
    (h : out.Equivalent p.dag) (hinv : out.trim.prune.valid = false) :
    propose p out h = none :=
  certify_eq_none_of_invalid p out.trim.prune _ hinv

/-- Adapter for exact `Refines` proofs with automatic `trim`/`prune` normalization. -/
def proposeRefines (p : CertifiedPlan s) (out : MultiRoot)
    (h : Refines (fun _ => True) .exact out p.dag) : Option (Alternative p) :=
  propose p out (Refines.exact_iff.mp h)

/-- Adapter for weaker observation proofs (`bag`, `set`, `orderModuloTies`) bridged to exact
multi-root equivalence via a proved consumer law. -/
def proposeObserved (p : CertifiedPlan s) (obs : Observation) (out : MultiRoot)
    (h : Refines (fun _ => True) obs out p.dag)
    (hbridge : Refines (fun _ => True) obs out p.dag → out.Equivalent p.dag) :
    Option (Alternative p) :=
  propose p out (hbridge h)

def fromPass (p : CertifiedPlan s) (r : Pass) : Option (Alternative p) :=
  propose p (r.run p.dag) (fun db => r.preserves db p.dag)

theorem fromPass_isSome (p : CertifiedPlan s) (r : Pass) :
    (fromPass p r).isSome ↔
      (r.run p.dag).trim.prune ≠ p.dag ∧ (r.run p.dag).trim.prune.validate s = some p.schemas :=
  propose_isSome p (r.run p.dag) _

theorem fromPass_eq_none_of_validate_ne (p : CertifiedPlan s) (r : Pass)
    (hne : (r.run p.dag).trim.prune.validate s ≠ some p.schemas) :
    fromPass p r = none :=
  propose_eq_none_of_validate_ne p (r.run p.dag) _ hne

theorem fromPass_eq_none_of_invalid (p : CertifiedPlan s) (r : Pass)
    (hinv : (r.run p.dag).trim.prune.valid = false) :
    fromPass p r = none :=
  propose_eq_none_of_invalid p (r.run p.dag) _ hinv

/-- Adapter for exact node-local rewrites (`Local`). -/
def fromLocal (p : CertifiedPlan s) (r : Local) : Option (Alternative p) :=
  fromPass p (r.toPass "")

/-- Adapter for unified scalar rewrites (`Scalar`: exact values + predicate acceptance). -/
def fromScalar (p : CertifiedPlan s) (f : Scalar) : Option (Alternative p) :=
  fromLocal p f.localRule

end Alternative
end SummonDB.DAG
