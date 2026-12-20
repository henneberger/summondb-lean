import SummonDB.Physical.Planning
import SummonDB.Physical.Join.Kinds
import SummonDB.Physical.Access.IndexScan
import SummonDB.Physical.Aggregate.Streaming
import SummonDB.Physical.Ordering

namespace SummonDB.Physical
open DAG

/-!
## Extended Physical Policy: Multi-Kind Joins, Index Access, and Streaming Aggregation

Extends the legacy inner-join-only `Policy` to a unified sparse decision map covering:
1. Hash / index-lookup equi-joins for `.inner`, `.semi`, `.anti`, and `.left w`
2. Index point-lookup + ICP filter execution (`.filter`)
3. Streaming ordered grouped aggregation (`.aggregate`)

Preserves 100% compatibility with `Physical.Policy`, `Physical.Estimates`, `Cost.chargePlan`,
and `Cost.chargeCached`, providing 00 with ready-to-wire eligibility, depth, memo identity,
cached price agreement, and verified runtime dispatcher (`runNodeExt_correct`).
-/

/-- Per-node physical implementation decision. Omitted offsets use logical execution. -/
inductive Decision where
  | hashJoin (leftWidth : Nat)
  | indexFilter
  | streamAgg
  deriving DecidableEq, Hashable, Repr

/-- Unified sparse physical policy over a multi-root DAG. -/
structure ExtPolicy where
  decisions : List (Nat × Decision) := []
  maxBuildRows : Option Nat := none
  deriving DecidableEq, Hashable, Repr, Inhabited

def ExtPolicy.decisionAt (policy : ExtPolicy) (offset : Nat) : Option Decision :=
  policy.decisions.lookup offset

/-- Convert a legacy `Policy` into an `ExtPolicy`. -/
def ExtPolicy.ofLegacy (p : Policy) : ExtPolicy :=
  ⟨p.hashJoins.map fun (off, w) => (off, .hashJoin w), p.maxBuildRows⟩

/-- Project the hash-join decisions of an `ExtPolicy` back to a legacy `Policy`. -/
def ExtPolicy.toLegacy (p : ExtPolicy) : Policy :=
  ⟨p.decisions.filterMap fun
    | (off, .hashJoin w) => some (off, w)
    | _ => none,
   p.maxBuildRows⟩

private def eligibleExtWith (estimates : List Cost.ResourceEstimate)
    (cap : Option Nat) (schemaAt : Nat → Option Schema) (m : MultiRoot) :
    List (Nat × Decision) :=
  m.graph.zipIdx.filterMap fun
    | (.join kind p i j, offset) => do
      guard (supportsEquiHash kind)
      let left ← schemaAt (offset + 1 + i)
      let build := (read estimates (offset + 1 + j)).rows
      guard ((extractEquiSpec left.length p).eligible && cap.all (build ≤ ·))
      return (offset, .hashJoin left.length)
    | (.filter p _, offset) => do
      guard (extractPointLookup p).eligible
      return (offset, .indexFilter)
    | (.aggregate spec _, offset) => do
      guard (spec.sets.isNone && !spec.keys.isEmpty)
      return (offset, .streamAgg)
    | _ => none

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

private def extCharge (w : Weights) (sz : Cost.RowSizing) (policy : ExtPolicy) : Cost.Charge :=
  fun offset n get e =>
    match policy.decisionAt offset, n with
    | some (.hashJoin width), .join kind p i j =>
      hashCharge w sz kind p i j width get e
    | some .indexFilter, .filter p i =>
      accessResources w (sz.forStats e.stats).rowBytes sz.pageBytes (get i).rows e.rows p
        (.pointLookup (extractPointLookup p))
    | some .streamAgg, .aggregate _ i =>
      Cost.accountWidths sz (Cost.ResourceEstimate.stats ∘ get) e.stats n
        (aggResources w (sz.forStats e.stats).rowBytes sz.hashEntryBytes (get i).rows e.rows .streamAgg)
    | _, _ => e.resources

def extResources (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) :
    ExtPolicy → Cost.ResourceVector :=
  let account := Cost.chargePlan s w sz m.graph
  fun policy => account (extCharge w sz policy)

theorem extResources_default (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) :
    extResources s w sz m default = Cost.dagAllResources s w sz m.graph :=
  Cost.chargePlan_default s w sz m.graph

namespace Estimates

variable {sources : Schemas} {m : MultiRoot} {s : Stats} {w : Weights} {sz : Cost.RowSizing}

def extResources (e : Estimates s w sz m) (policy : ExtPolicy) : Cost.ResourceVector :=
  Cost.chargeCached s w sz m.graph e.entries e.correct (extCharge w sz policy)

/-- Cached price agreement for extended physical policies. -/
theorem extResources_eq (e : Estimates s w sz m) (policy : ExtPolicy) :
    e.extResources policy = Physical.extResources s w sz m policy := by
  rw [extResources, Cost.chargeCached, e.correct]
  rfl

end Estimates

/-- Execute a single DAG node under an `ExtPolicy` and runtime `IndexProvider`,
    with verified fallback to logical `Node.exec` whenever runtime preconditions fail. -/
def runNodeExt (index : IndexProvider) (policy : ExtPolicy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) : Table :=
  match policy.decisionAt offset, n with
  | some (.hashJoin width), .join kind p i j =>
    let idx := (index (get j)).map Subtype.val
    let algo := realize (extractEquiSpec width p) idx policy.maxBuildRows (get j).length
    execEquiJoin kind algo idx p (get i) (get j)
  | some .indexFilter, .filter p i =>
    let idx := (index (get i)).map Subtype.val
    execFilterWithIndex (.pointLookup (extractPointLookup p)) idx p (get i)
  | some .streamAgg, .aggregate spec i =>
    execGrouping .streamAgg spec (get i)
  | _, _ => n.exec db get

/-- End-to-end exactness of `runNodeExt` against frozen `DAG.Node.exec` for all nodes,
    policies, databases, and index providers (including missing/mismatched indexes,
    exceeded build caps, ragged rows, and non-contiguous aggregate inputs). -/
theorem runNodeExt_correct (index : IndexProvider) (policy : ExtPolicy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) :
    runNodeExt index policy offset db get n = n.exec db get := by
  unfold runNodeExt
  split
  · next width kind p i j _ =>
    apply execEquiJoin_correct kind width p (get i) (get j)
    · intro idx h
      obtain ⟨sub, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact sub.property
    · unfold realize
      split_ifs <;> simp
  · next p i _ =>
    apply execFilterWithIndex_correct p (get i)
    · intro idx h
      obtain ⟨sub, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact sub.property
    · simp
  · next spec i _ =>
    exact execGrouping_correct .streamAgg spec (get i)
  · rfl

end SummonDB.Physical
