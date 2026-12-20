import SummonDB.Physical.Planning
import SummonDB.Physical.Join.Kinds
import SummonDB.Physical.Access.IndexScan
import SummonDB.Physical.Aggregate.Streaming
import SummonDB.Physical.Ordering

namespace SummonDB.Physical
open DAG

/-- Compatibility name for the shared physical policy. -/
abbrev ExtPolicy := Policy

def ExtPolicy.ofLegacy (p : Policy) : ExtPolicy := p
def Policy.toLegacy (p : Policy) : Policy :=
  {p with decisions := p.decisions.filter fun | (_, .hashJoin _) => true | _ => false}

/-- Compute all eligible physical decisions for a multi-root DAG. Each node is a single
    decision even when shared across multiple consumers or roots. -/
def eligibleDecisions (s : Stats) (w : Weights) (sz : Cost.RowSizing) (cap : Option Nat)
    (sources : Schemas) (m : MultiRoot) : List (Nat × Decision) :=
  eligibleExtWith (tabulate (Cost.Node.resourceEstimate s w sz) m.graph) cap
    (read (tabulate (Node.schema sources) m.graph)) m

/-- Upper bound on the number of eligible physical decisions in `m` (for DP physical depth). -/
def maxPhysicalDecisions (m : MultiRoot) : Nat :=
  m.graph.countP fun
    | .join kind .. => supportsEquiHash kind
    | .filter .. => true
    | .aggregate spec _ => spec.sets.isNone && !spec.keys.isEmpty
    | _ => false

namespace Estimates

variable {sources : Schemas} {m : MultiRoot} {s : Stats} {w : Weights} {sz : Cost.RowSizing}

def eligibleExt (e : Estimates s w sz m) (cap : Option Nat) (a : Analysis sources m) :
    List (Nat × Decision) :=
  eligibleExtWith e.entries cap (fun i => (a.lookup i).1) m

theorem eligibleExt_eq (e : Estimates s w sz m) (cap : Option Nat) (a : Analysis sources m) :
    e.eligibleExt cap a = eligibleDecisions s w sz cap sources m := by
  simp only [eligibleExt, Analysis.lookup_eq, eligibleDecisions, e.correct]

end Estimates

/-- Emit the single additional physical choice at `ordinal` for the common DP kernel. -/
def extExtend (eligible : List (Nat × Decision)) (cap : Option Nat) (ordinal : Nat)
    (p : ExtPolicy) : List ExtPolicy :=
  eligible[ordinal]?.toList.map fun e => ⟨p.decisions ++ [e], cap⟩

def ExtPolicyPath (eligible : List (Nat × Decision)) (cap : Option Nat) : Nat → ExtPolicy → Prop
  | 0, p => p = default
  | k + 1, p => ∃ prev, ExtPolicyPath eligible cap k prev ∧
      (p = prev ∨ p ∈ extExtend eligible cap k prev)

theorem extPolicyPath_iff (eligible : List (Nat × Decision)) (cap : Option Nat)
    (k : Nat) (choices : List (Nat × Decision)) :
    (∃ p, ExtPolicyPath eligible cap k p ∧ p.decisions = choices) ↔
      choices.Sublist (eligible.take k) := by
  induction k generalizing choices with
  | zero =>
    simp only [ExtPolicyPath, List.take_zero, List.sublist_nil]
    constructor
    · rintro ⟨_, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨default, rfl, rfl⟩
  | succ k ih =>
    rw [List.take_add_one]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl | hp⟩, rfl⟩
      · exact ((ih _).mp ⟨p, hq, rfl⟩).trans (List.sublist_append_left _ _)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact ((ih _).mp ⟨q, hq, rfl⟩).append (List.singleton_sublist.mpr hx)
    · intro h
      obtain ⟨xs, ys, rfl, hx, hy⟩ := List.sublist_append_iff.mp h
      obtain ⟨q, hq, rfl⟩ := (ih _).mpr hx
      have skip : ys = [] → ∃ p, ExtPolicyPath eligible cap (k + 1) p ∧
          p.decisions = q.decisions ++ ys := by
        rintro rfl
        exact ⟨q, ⟨q, hq, .inl rfl⟩, (List.append_nil _).symm⟩
      cases he : eligible[k]? with
      | none => exact skip (by simpa [he] using hy)
      | some x =>
        rw [he, Option.toList_some, List.sublist_singleton] at hy
        rcases hy with hy | rfl
        · exact skip hy
        · exact ⟨_, ⟨q, hq, .inr (List.mem_map.mpr ⟨x, by simp [he], rfl⟩)⟩, rfl⟩

theorem ExtPolicyPath.cap_preserved {eligible : List (Nat × Decision)} {cap : Option Nat}
    {k : Nat} {p : ExtPolicy} (h : ExtPolicyPath eligible cap k p) :
    p = default ∨ p.maxBuildRows = cap := by
  induction k generalizing p with
  | zero => exact .inl h
  | succ k ih =>
    obtain ⟨q, hq, rfl | hp⟩ := h
    · exact ih hq
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      exact .inr rfl

theorem extPolicyPath_complete (eligible : List (Nat × Decision)) (cap : Option Nat)
    (choices : List (Nat × Decision)) :
    (∃ p, ExtPolicyPath eligible cap eligible.length p ∧ p.decisions = choices) ↔
      choices.Sublist eligible := by
  simp [extPolicyPath_iff]

abbrev extResources := resources
theorem extResources_default (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) :
    extResources s w sz m default = Cost.dagAllResources s w sz m.graph :=
  resources_default s w sz m

namespace Estimates
variable {m : MultiRoot} {s : Stats} {w : Weights} {sz : Cost.RowSizing}
abbrev extResources (e : Estimates s w sz m) := e.resources
theorem extResources_eq (e : Estimates s w sz m) (policy : ExtPolicy) :
    e.extResources policy = Physical.extResources s w sz m policy :=
  e.resources_eq policy
end Estimates

abbrev runNodeExt := runNodeWithIndex
theorem runNodeExt_correct (index : IndexProvider) (policy : ExtPolicy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) :
    runNodeExt index policy offset db get n = n.exec db get :=
  runNodeWithIndex_correct index policy offset db get n

end SummonDB.Physical
