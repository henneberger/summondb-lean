import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG.Registry

/-- Extend a certified registry with additional rules, re-validating unique rule IDs
    and non-empty descriptors/phases. -/
def extend (reg : Registry) (extra : List Rule) : Option Registry :=
  Registry.create (reg.rules ++ extra)

/-- Extend a certified registry, skipping any rule whose ID is already present. -/
def extendDedup (reg : Registry) (extra : List Rule) : Registry :=
  let baseIds := reg.rules.map (·.id)
  let dedupNew := extra.foldl (fun acc r =>
    if (baseIds ++ acc.map (·.id)).contains r.id then acc else acc ++ [r]) []
  (Registry.create (reg.rules ++ dedupNew)).getD reg

/-- Filter a certified registry to rules satisfying `p`. -/
def filter (reg : Registry) (p : Rule → Bool) : Registry where
  rules := reg.rules.filter p
  unique := by
    have h := reg.unique
    have hsub : ((reg.rules.filter p).map (·.id)).Sublist (reg.rules.map (·.id)) :=
      List.Sublist.map (fun r : Rule => r.id) List.filter_sublist
    exact h.sublist hsub
  named := fun r hr => reg.named r (List.mem_of_mem_filter hr)

/-- Remove rules whose IDs appear in `excluded`. -/
def without (reg : Registry) (excluded : List String) : Registry :=
  reg.filter fun r => !excluded.contains r.id

theorem extend_mem_left {reg ext : Registry} {extra : List Rule}
    (h : reg.extend extra = some ext) {r : Rule} (hr : r ∈ reg.rules) :
    r ∈ ext.rules := by
  unfold extend Registry.create at h
  split at h
  · split at h
    · injection h with heq
      subst heq
      exact List.mem_append_left _ hr
    · cases h
  · cases h

theorem extend_mem_right {reg ext : Registry} {extra : List Rule}
    (h : reg.extend extra = some ext) {r : Rule} (hr : r ∈ extra) :
    r ∈ ext.rules := by
  unfold extend Registry.create at h
  split at h
  · split at h
    · injection h with heq
      subst heq
      exact List.mem_append_right _ hr
    · cases h
  · cases h

end SummonDB.DAG.Registry
