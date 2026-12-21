import SummonDB.Search.Memo.Key
import SummonDB.Optimizer.Request.Types
import SummonDB.Optimizer.Objective
import SummonDB.Physical.Availability
import SummonDB.Search.Exploration.Alternatives
import SummonDB.Rewrite.Scheduling.HEP

namespace SummonDB.Optimizer
open DAG

structure Candidate (o : Optimizer) (q : OptimizationRequest) (input : CertifiedPlan q.sources) where
  logical : Alternative input
  policy : Physical.Policy
  estimates : Physical.Estimates o.stats o.weights o.sizing logical.output.dag
  eligible : List (Nat × Physical.Decision)
  eligible_eq : eligible = estimates.availableDecisions logical.output.analysis
    q.maxBuildRows q.access q.streamAggregates
  resources : Cost.ResourceVector
  resources_eq : resources = o.adjustResources logical.output.dag policy
    (o.withUpdates logical.output.dag policy estimates (estimates.resources policy))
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
  rw [x.price_eq, x.resources_eq, Physical.Estimates.resources_eq, objective,
    Subsingleton.elim x.estimates (Physical.Estimates.build _ _ _ x.logical.output.dag)]

def prepare (o : Optimizer) (q : OptimizationRequest) {p : CertifiedPlan q.sources}
    (a : Alternative p) (e : Physical.Estimates o.stats o.weights o.sizing a.output.dag) :
    Candidate o q p :=
  let elig := e.availableDecisions a.output.analysis q.maxBuildRows q.access q.streamAggregates
  let hashPolicy : Physical.Policy :=
    { maxBuildRows := q.maxBuildRows
      decisions := elig.filter fun (_, d) => match d with | .hashJoin _ => true | _ => false }
  let rsDef := o.adjustResources a.output.dag default
    (o.withUpdates a.output.dag default e (e.resources default))
  let rsHash := o.adjustResources a.output.dag hashPolicy
    (o.withUpdates a.output.dag hashPolicy e (e.resources hashPolicy))
  if o.prices.price rsHash ≤ o.prices.price rsDef then
    ⟨a, hashPolicy, e, elig, rfl, rsHash, rfl, o.prices.price rsHash, rfl⟩
  else
    ⟨a, default, e, elig, rfl, rsDef, rfl, o.prices.price rsDef, rfl⟩

theorem prepare_price_le_default (o : Optimizer) (q : OptimizationRequest)
    {p : CertifiedPlan q.sources} (a : Alternative p)
    (e : Physical.Estimates o.stats o.weights o.sizing a.output.dag) :
    (prepare o q a e).price ≤ o.objective a.output.dag default := by
  have hdef : o.prices.price (o.adjustResources a.output.dag default
      (o.withUpdates a.output.dag default e (e.resources default))) =
      o.objective a.output.dag default := by
    rw [Physical.Estimates.resources_eq, objective,
      Subsingleton.elim e (Physical.Estimates.build _ _ _ a.output.dag)]
  unfold prepare
  dsimp only
  split
  · next hle => exact hdef ▸ hle
  · exact hdef.le

def initial (o : Optimizer) (q : OptimizationRequest) (p : CertifiedPlan q.sources) :=
  prepare o q (Alternative.identity p) (.build _ _ _ p.dag)

def rewrite (x : Candidate o q input) (a : Alternative input) :=
  if a.output.dag = x.logical.output.dag ∨ ¬q.requirements.allows a.output.dag then x
  else prepare o q a (x.estimates.refresh a.output.dag)

def implement (x : Candidate o q input) (p : Physical.Policy) : Candidate o q input :=
  let rs := o.adjustResources x.logical.output.dag p
    (o.withUpdates x.logical.output.dag p x.estimates (x.estimates.resources p))
  {x with policy := p, resources := rs, resources_eq := rfl, price := o.prices.price rs, price_eq := rfl}

def physical (i : Nat) (x : Candidate o q input) :=
  match x.eligible[i]? with
  | some d =>
    if x.policy.decisions.contains d then
      [x.implement { x.policy with decisions := x.policy.decisions.filter (· != d) }]
    else
      (Physical.extExtend x.eligible q.maxBuildRows i x.policy).map x.implement
  | none => []

def logicalStep (r : Rule) (x : Candidate o q input) :=
  (r.follow x.logical).map x.rewrite

def physicalDepth (q : OptimizationRequest) : Nat :=
  q.physicalDepth.getD (Physical.maxPhysicalDecisions q.plan +
    q.plan.graph.countP fun | .correlate .. => true | _ => false)

/-- Recheck structural identity, schema and current physical eligibility before
    installing a cached policy. No hash or statistics equality is assumed. -/
private def restore (x : Candidate o q input) (entry : PreparedPlan q.sources) :
    Option (Candidate o q input) := do
  guard (entry.disabled == q.disabled && entry.rules == o.registry.rules.map (·.id))
  if h : entry.input = input.dag then
    let a ← if he : entry.output = input.dag then some (Alternative.identity input)
      else Alternative.certifyBag input entry.output (by rw [← h]; exact entry.sound)
    guard (q.requirements.allows a.output.dag)
    let y := x.rewrite a
    let policy := entry.policy
    if policy = default then return y
    guard (policy.maxBuildRows == q.maxBuildRows)
    guard (decide (policy.decisions.Sublist (y.eligible.take (physicalDepth q))))
    return y.implement policy
  else none

/-- A known binding prefers its own variant. An absent or invalid variant can
    still use the generic plan for this input. -/
private def dispatch (x : Candidate o q input) (binding : Option Cell) :=
  let lookup := fun b => q.cache.findSome? fun entry =>
    if entry.binding == b then x.restore entry else none
  match binding with
  | none => lookup none
  | some v => lookup (some v) <|> lookup none

private def replay (x : Candidate o q input) (script : List (String × Nat)) :
    Option (Candidate o q input) := do
  guard (!script.isEmpty)
  script.foldlM (fun y step => do
    guard (!q.disabled.contains step.1)
    let rule ← o.registry.rules.find? (·.id == step.1)
    (logicalStep rule y)[step.2]?) x

def steps (o : Optimizer) (q : OptimizationRequest) (p : CertifiedPlan q.sources) :
    List (Candidate o q p → List (Candidate o q p)) :=
  let normal := fun (_ : Unit) =>
    let rules := o.registry.schedule q.disabled
    let logical := match q.strategy with
      | .hep rounds => [fun x : Candidate o q p => [x.rewrite (Registry.saturate rules x.logical rounds)]]
      | _ => rules.map logicalStep
    logical ++ (List.range (physicalDepth q)).map physical
  match q.strategy with
  | .prepared binding =>
    match (initial o q p).dispatch binding with
    | some y => [fun _ => [y]]
    | none => normal ()
  | .replay script =>
    match (initial o q p).replay script with
    | some y => [fun _ => [y]]
    | none => normal ()
  | _ => normal ()

end Candidate
end SummonDB.Optimizer
