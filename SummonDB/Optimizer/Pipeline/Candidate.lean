import SummonDB.Search.Memo.Key
import SummonDB.Optimizer.Request.Core
import SummonDB.Search.Exploration.Alternatives

namespace SummonDB.Optimizer
open DAG

structure Candidate (o : Optimizer) (q : OptimizationRequest) (input : CertifiedPlan q.sources) where
  logical : Alternative input
  policy : Physical.Policy
  estimates : Physical.Estimates o.stats o.weights o.sizing logical.output.dag
  eligible : List (Nat × Nat)
  eligible_eq : eligible = estimates.eligible q.maxBuildRows logical.output.analysis
  resources : Cost.ResourceVector
  resources_eq : resources = o.adjustResources logical.output.dag policy (estimates.resources policy)
  price : Nat
  price_eq : price = o.prices.price resources

namespace Candidate
variable {o : Optimizer} {q : OptimizationRequest} {input : CertifiedPlan q.sources}

def key (x : Candidate o q input) := (x.logical.output.dag, x.policy)

theorem key_injective : Function.Injective (@key o q input) := by
  rintro ⟨a,p,e,l,hl,v,hv,c,hc⟩ ⟨b,t,f,k,hk,u,hu,d,hd⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have ha : a = b := Alternative.ext h₁
  change p = t at h₂
  subst b t
  have he := Subsingleton.elim e f
  subst f
  subst l k c d v u
  rfl

def memoKey : DP.MemoKey (Candidate o q input) (MultiRoot × Physical.Policy) :=
  ⟨key, key_injective⟩

instance : DecidableEq (Candidate o q input) := memoKey.decEq
instance : Hashable (Candidate o q input) := memoKey.hashable

theorem price_correct (x : Candidate o q input) :
    x.price = o.objective x.logical.output.dag x.policy := by
  rw [x.price_eq, x.resources_eq, Physical.Estimates.resources_eq, objective]

def prepare (o : Optimizer) (q : OptimizationRequest) {p : CertifiedPlan q.sources}
    (a : Alternative p) (e : Physical.Estimates o.stats o.weights o.sizing a.output.dag) :
    Candidate o q p :=
  let rs := o.adjustResources a.output.dag default (e.resources default)
  ⟨a, default, e, e.eligible q.maxBuildRows a.output.analysis, rfl, rs, rfl, o.prices.price rs, rfl⟩

def initial (o : Optimizer) (q : OptimizationRequest) (p : CertifiedPlan q.sources) :=
  prepare o q (Alternative.identity p) (.build _ _ _ p.dag)

def rewrite (x : Candidate o q input) (a : Alternative input) :=
  if a.output.dag = x.logical.output.dag then x
  else prepare o q a (x.estimates.refresh a.output.dag)

def implement (x : Candidate o q input) (p : Physical.Policy) : Candidate o q input :=
  let rs := o.adjustResources x.logical.output.dag p (x.estimates.resources p)
  {x with policy := p, resources := rs, resources_eq := rfl, price := o.prices.price rs, price_eq := rfl}

def physical (i : Nat) (x : Candidate o q input) :=
  (Physical.extend x.eligible q.maxBuildRows i x.policy).map x.implement

def logicalStep (r : Rule) (x : Candidate o q input) :=
  (r.follow x.logical).map x.rewrite

def steps (o : Optimizer) (q : OptimizationRequest) (p : CertifiedPlan q.sources) :
    List (Candidate o q p → List (Candidate o q p)) :=
  let rules := o.registry.schedule q.disabled
  let logical := match q.strategy with
    | .hep rounds => [fun x : Candidate o q p => [x.rewrite (Registry.saturate rules x.logical rounds)]]
    | _ => rules.map logicalStep
  let joins := q.plan.graph.countP fun
    | .join k .. | .correlate k .. => Physical.supportsEquiHash k
    | .filter (.or ..) _ => true
    | _ => false
  logical ++ (List.range (q.physicalDepth.getD joins)).map physical

end Candidate
end SummonDB.Optimizer
