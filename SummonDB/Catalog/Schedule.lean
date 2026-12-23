import SummonDB.Rewrite.Scheduling.HEP
import SummonDB.Rules.Predicate.Registry
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Rules.Join.Registry
import SummonDB.Rules.Sort.Registry
import SummonDB.Rules.Recursion.Registry
import SummonDB.Rules.Materialization.Registry
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Rules.Projection.Registry
import SummonDB.Rules.Access.Registry
import SummonDB.Rules.Decorrelation.Registry
import SummonDB.Rules.Window.Registry
import SummonDB.Rules.Physical.Registry
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Storage.Registry
import SummonDB.Rules.Stream.Registry
import SummonDB.Rules.Dialects.NumericLaws
import SummonDB.Rules.Factorization.Rollup
import SummonDB.Rules.Factorization.SumRollupRule
import SummonDB.Catalog.EquiDP

namespace SummonDB.DAG

private def rulesWith (ordering : List Rule) : List Rule :=
  [predicateFamily, aggregateFamily, joinFamilyWith ordering, sortFamily,
   recursionFamily, materializationFamily, setOperationFamily, projectionFamily,
   accessFamily, Rules.Decorrelation.decorrelationFamily, windowFamily, physicalFamily,
   Rules.Graph.graphFamily, storageFamily, streamFamily,
   Dialects.NumericLaws.numericRules, Factorization.Rollup.rollupRules,
   [Factorization.SumRollupRule.equijoinSumRollupRule, Factorization.SumRollupRule.chainRollupRule,
    Factorization.SumRollupRule.rotateRollupRule]].flatten

def standardRules := rulesWith (orderStrategyRules ++ [equiDpExactRule JoinOrder.structuralRows, equiDpRule JoinOrder.structuralRows])

-- Kernel reduction of a single Nodup check compares every pair of rule IDs.
-- Equal strings always land in the same length bucket, so it suffices to
-- check each smaller list. The bucket count only affects evaluation time.
private theorem nodupByLength (ids : List String)
    (h : (List.range 16).all (fun i => decide (ids.filter (fun s => s.length % 16 == i)).Nodup)) :
    ids.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro s
  have ok := List.all_eq_true.mp h (s.length % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hc := List.nodup_iff_count_le_one.mp (of_decide_eq_true ok) s
  simpa [List.count_filter] using hc

private theorem standardIdsUnique : (standardRules.map (·.id)).Nodup :=
  nodupByLength _ (by decide +kernel)

private theorem standardNamed :
    standardRules.all (fun r => r.id != "" && r.family != "" && !r.phases.isEmpty) = true := by
  decide +kernel

-- Keep the rules projection cheap for downstream membership proofs. Reducing
-- (Registry.create standardRules).get recomputes the quadratic Nodup check.
def standardRegistry : Registry where
  rules := standardRules
  unique := standardIdsUnique
  named := by simpa [List.all_eq_true, and_assoc] using standardNamed

private theorem rulesWith_eq (xs ys : List Rule)
    (h : xs.map Rule.toRuleDescriptor = ys.map Rule.toRuleDescriptor) :
    (rulesWith xs).map Rule.toRuleDescriptor = (rulesWith ys).map Rule.toRuleDescriptor := by
  simp only [rulesWith, List.flatten_cons, joinFamilyWith, List.map_append, h]

private def Registry.withDescriptors (reg : Registry) (rs : List Rule)
    (eq : rs.map Rule.toRuleDescriptor = reg.rules.map Rule.toRuleDescriptor) : Registry where
  rules := rs
  unique := by
    have h := congrArg (List.map RuleDescriptor.id) eq
    simp only [List.map_map] at h
    change (rs.map (RuleDescriptor.id ∘ Rule.toRuleDescriptor)).Nodup
    rw [h]
    exact reg.unique
  named := by
    intro r hr
    have h := List.mem_map_of_mem (f := Rule.toRuleDescriptor) hr
    rw [eq] at h
    obtain ⟨s, hs, he⟩ := List.mem_map.mp h
    change r.toRuleDescriptor.id ≠ "" ∧ r.toRuleDescriptor.family ≠ "" ∧ r.toRuleDescriptor.phases ≠ []
    rw [← he]
    exact reg.named s hs

private theorem descriptors_eq (rows : Graph → List (Option Nat)) (model : EquiCostModel) :
    (JoinOrder.strategiesWith rows ++ [equiDpExactRuleWith model, equiDpRuleWith model]).map Rule.toRuleDescriptor =
      (orderStrategyRules ++ [equiDpExactRule JoinOrder.structuralRows, equiDpRule JoinOrder.structuralRows]).map Rule.toRuleDescriptor := by
  simp only [List.map_append, JoinOrder.strategiesWith_descriptors,
    equiDpExactRule, equiDpExactRuleWith, Rule.ofExpansion,
    equiDpRule, equiDpRuleWith, Rule.ofBagExpansion,
    Rule.toRuleDescriptor, List.map_cons, List.map_nil]
  rfl

def standardRegistryWithCost (rows : Graph → List (Option Nat)) (model : EquiCostModel) : Registry :=
  standardRegistry.withDescriptors
    (rulesWith (JoinOrder.strategiesWith rows ++ [equiDpExactRuleWith model, equiDpRuleWith model]))
    (rulesWith_eq _ _ (descriptors_eq rows model))

def standardRegistryWith (rows : Graph → List (Option Nat)) : Registry :=
  standardRegistryWithCost rows (EquiCostModel.ofRows rows)

def standardRegistryFor (stats : Stats) : Registry :=
  standardRegistryWithCost
    (fun g => (tabulate (Node.planStats stats) g).map (some ·.rows))
    (EquiCostModel.ofStats stats)

theorem Registry.mem_schedule_iff {reg : Registry} {disabled : List String} {r : Rule} :
    r ∈ reg.schedule disabled ↔ r ∈ reg.rules ∧ r.id ∉ disabled := by
  refine ⟨Registry.scheduled, ?_⟩
  rintro ⟨hr, hd⟩
  obtain ⟨ph, hp⟩ := List.exists_mem_of_ne_nil _ (reg.named r hr).2.2
  unfold Registry.schedule
  apply List.mem_flatMap.mpr
  refine ⟨ph, by cases ph <;> simp, List.mem_filter.mpr ⟨List.mem_mergeSort.mpr ?_, by simpa using hp⟩⟩
  simpa using And.intro hr hd
end SummonDB.DAG
