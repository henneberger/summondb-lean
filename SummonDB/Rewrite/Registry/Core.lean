import SummonDB.DAG.Identity.Targets
import SummonDB.Rewrite.Alternatives.Core
import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

inductive Phase where
  | normalize | explore | cleanup
  deriving DecidableEq, Repr

def cleanupPhases : List Phase := [.normalize, .cleanup]

structure RuleDescriptor where
  id : String
  family : String
  phases : List Phase
  priority : Nat
  accepts : Node → Bool := fun _ => true

structure Rule extends RuleDescriptor where
  generate : ∀ {s : Schemas} (p : CertifiedPlan s), List (Alternative p)

namespace Rule
def offer (r : Rule) {s : Schemas} (p : CertifiedPlan s) : List (Alternative p) :=
  if p.dag.graph.any r.accepts then r.generate p else []

theorem offer_eq_nil_of_no_accepts (r : Rule) {s : Schemas} (p : CertifiedPlan s)
    (h : p.dag.graph.any r.accepts = false) : r.offer p = [] := by
  simp [offer, h]

theorem offer_eq_generate_of_accepts (r : Rule) {s : Schemas} (p : CertifiedPlan s)
    (h : p.dag.graph.any r.accepts = true) : r.offer p = r.generate p := by
  simp [offer, h]

theorem offer_mem_generate {r : Rule} {s : Schemas} {p : CertifiedPlan s} {a : Alternative p}
    (h : a ∈ r.offer p) : a ∈ r.generate p := by
  unfold offer at h
  split at h
  · exact h
  · cases h

theorem offer_preserves {r : Rule} {s : Schemas} {p : CertifiedPlan s} {a : Alternative p}
    (_ : a ∈ r.offer p) : Refines (fun db => db.Conforms s) .bag a.output.dag p.dag :=
  a.preserves

theorem offer_schemas {r : Rule} {s : Schemas} {p : CertifiedPlan s} {a : Alternative p}
    (_ : a ∈ r.offer p) : a.output.schemas = p.schemas :=
  a.schemaEq

theorem offer_valid {r : Rule} {s : Schemas} {p : CertifiedPlan s} {a : Alternative p}
    (_ : a ∈ r.offer p) : a.output.dag.valid :=
  a.output.valid

def ofPass (d : RuleDescriptor) (make : Schemas → Pass) : Rule where
  toRuleDescriptor := d
  generate {s} p := (Alternative.fromPass p (make s)).toList

theorem ofPass_offer_length_le_one (d : RuleDescriptor) (make : Schemas → Pass)
    {s : Schemas} (p : CertifiedPlan s) : ((ofPass d make).offer p).length ≤ 1 := by
  unfold offer ofPass
  split
  · cases h : Alternative.fromPass p (make s) <;> simp [h]
  · simp

/-- Adapter for exact node-local rewrites (`Local`). -/
def ofLocal (d : RuleDescriptor) (r : Local) : Rule :=
  ofPass d (fun _ => r.toPass d.id)

theorem ofLocal_offer_length_le_one (d : RuleDescriptor) (r : Local)
    {s : Schemas} (p : CertifiedPlan s) : ((ofLocal d r).offer p).length ≤ 1 :=
  ofPass_offer_length_le_one d _ p

/-- Adapter for unified scalar rewrites (`Scalar`: exact values + predicate acceptance). -/
def ofScalar (d : RuleDescriptor) (f : Scalar) : Rule :=
  ofLocal d f.localRule

theorem ofScalar_offer_length_le_one (d : RuleDescriptor) (f : Scalar)
    {s : Schemas} (p : CertifiedPlan s) : ((ofScalar d f).offer p).length ≤ 1 :=
  ofLocal_offer_length_le_one d f.localRule p

def ofExpansion (d : RuleDescriptor) (e : Expansion) : Rule where
  toRuleDescriptor := d
  generate p :=
    let all := Alternative.fromPass p (e.toPass d.id)
    let ids := matchingIds p.dag.graph d.accepts
    if ids.length ≤ 1 then all.toList else
      all.toList ++ ids.filterMap fun i => Alternative.fromPass p (e.toPass d.id (some i))

def ofTypedBagPass (d : RuleDescriptor) (make : (s : Schemas) → TypedBagPass s) : Rule where
  toRuleDescriptor := d
  generate {s} p := (Alternative.fromTypedBagPass p (make s)).toList

def ofBagPass (d : RuleDescriptor) (make : Schemas → BagPass) : Rule where
  toRuleDescriptor := d
  generate {s} p := (Alternative.fromBagPass p (make s)).toList

def ofBagExpansion (d : RuleDescriptor) (e : BagExpansion) : Rule where
  toRuleDescriptor := d
  generate {s} p :=
    let all := Alternative.fromTypedBagPass p (e.toTypedBagPass s d.id)
    let ids := matchingIds p.dag.graph d.accepts
    if ids.length ≤ 1 then all.toList else
      all.toList ++ ids.filterMap fun i => Alternative.fromTypedBagPass p (e.toTypedBagPass s d.id (some i))

private theorem option_toList_length_le_one {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

private theorem filterMap_length_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hf : f x <;> simp [List.filterMap_cons, hf] <;> omega

theorem ofExpansion_offer_length_le (d : RuleDescriptor) (e : Expansion)
    {s : Schemas} (p : CertifiedPlan s) :
    ((ofExpansion d e).offer p).length ≤ 1 + (matchingIds p.dag.graph d.accepts).length := by
  unfold offer ofExpansion
  split
  · dsimp only
    split
    · have h1 := option_toList_length_le_one (Alternative.fromPass p (e.toPass d.id))
      omega
    · rw [List.length_append]
      have h1 := option_toList_length_le_one (Alternative.fromPass p (e.toPass d.id))
      have h2 := filterMap_length_le (fun i => Alternative.fromPass p (e.toPass d.id (some i)))
        (matchingIds p.dag.graph d.accepts)
      omega
  · simp

end Rule

structure Registry where
  rules : List Rule
  unique : (rules.map (·.id)).Nodup
  named : ∀ r ∈ rules, r.id ≠ "" ∧ r.family ≠ "" ∧ r.phases ≠ []

namespace Registry

def create (rs : List Rule) : Option Registry :=
  if h : (rs.map (·.id)).Nodup then
    if hn : rs.all (fun r => r.id != "" && r.family != "" && !r.phases.isEmpty) then
      some ⟨rs, h, by simpa [List.all_eq_true, and_assoc] using hn⟩
    else none
  else none

def schedule (reg : Registry) (disabled : List String) : List Rule :=
  let enabled := reg.rules.filter fun r => !disabled.contains r.id
  let ordered := enabled.mergeSort fun a b => decide (a.priority ≤ b.priority)
  [.normalize, .explore, .cleanup].flatMap fun phase =>
    ordered.filter fun r => r.phases.contains phase

theorem scheduled {reg : Registry} {disabled : List String} {r : Rule}
    (h : r ∈ reg.schedule disabled) : r ∈ reg.rules ∧ r.id ∉ disabled := by
  unfold schedule at h
  obtain ⟨_, _, hr⟩ := List.mem_flatMap.mp h
  have := List.mem_mergeSort.mp (List.mem_filter.mp hr).1
  simpa using this

theorem schedule_length_le (reg : Registry) (disabled : List String) :
    (reg.schedule disabled).length ≤ 3 * reg.rules.length := by
  unfold schedule
  dsimp only
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  have hord : ((reg.rules.filter fun r => !disabled.contains r.id).mergeSort
      fun a b => decide (a.priority ≤ b.priority)).length ≤ reg.rules.length := by
    rw [List.length_mergeSort]
    exact List.length_filter_le _ _
  have h1 := List.length_filter_le (fun r : Rule => r.phases.contains Phase.normalize)
    ((reg.rules.filter fun r => !disabled.contains r.id).mergeSort
      fun a b => decide (a.priority ≤ b.priority))
  have h2 := List.length_filter_le (fun r : Rule => r.phases.contains Phase.explore)
    ((reg.rules.filter fun r => !disabled.contains r.id).mergeSort
      fun a b => decide (a.priority ≤ b.priority))
  have h3 := List.length_filter_le (fun r : Rule => r.phases.contains Phase.cleanup)
    ((reg.rules.filter fun r => !disabled.contains r.id).mergeSort
      fun a b => decide (a.priority ≤ b.priority))
  omega

end Registry
end SummonDB.DAG
