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

def ofPass (d : RuleDescriptor) (make : Schemas → Pass) : Rule where
  toRuleDescriptor := d
  generate {s} p := (Alternative.fromPass p (make s)).toList

def ofExpansion (d : RuleDescriptor) (e : Expansion) : Rule where
  toRuleDescriptor := d
  generate p :=
    let all := Alternative.fromPass p (e.toPass d.id)
    let ids := matchingIds p.dag.graph d.accepts
    if ids.length ≤ 1 then all.toList else
      all.toList ++ ids.filterMap fun i => Alternative.fromPass p (e.toPass d.id (some i))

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

end Registry
end SummonDB.DAG
