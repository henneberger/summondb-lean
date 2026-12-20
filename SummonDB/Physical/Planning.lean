import SummonDB.Cost.Accounting.Policy
import SummonDB.Metadata.Schema
import SummonDB.Metadata.Cache.Plan
import SummonDB.Physical.Join.Kinds

namespace SummonDB.Physical
open DAG

/-- Sparse (node offset, left input width) pairs. Omitted nodes use their logical implementation. -/
structure Policy where
  hashJoins : List (Nat × Nat) := []
  maxBuildRows : Option Nat := none
  deriving DecidableEq, Hashable, Repr, Inhabited

def Policy.widthAt (policy : Policy) (offset : Nat) : Option Nat :=
  policy.hashJoins.lookup offset

private def eligibleWith (estimates : List Cost.ResourceEstimate)
    (cap : Option Nat) (schemaAt : Nat → Option Schema) (m : MultiRoot) : List (Nat × Nat) :=
  m.graph.zipIdx.filterMap fun
    | (.join kind p i j, offset) => do
      guard (supportsEquiHash kind)
      let left ← schemaAt (offset + 1 + i)
      let build := (read estimates (offset + 1 + j)).rows
      guard ((extractEquiSpec left.length p).eligible && cap.all (build ≤ ·))
      return (offset, left.length)
    | _ => none

/-- Each join is a single decision even when it has multiple consumers or roots. -/
def eligibleJoins (s : Stats) (w : Weights) (sz : Cost.RowSizing) (cap : Option Nat)
    (sources : Schemas) (m : MultiRoot) : List (Nat × Nat) :=
  eligibleWith (tabulate (Cost.Node.resourceEstimate s w sz) m.graph) cap
    (read (tabulate (Node.schema sources) m.graph)) m

variable {sources : Schemas} {m : MultiRoot}

structure Estimates (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) where
  entries : List Cost.ResourceEstimate
  correct : entries = tabulate (Cost.Node.resourceEstimate s w sz) m.graph

namespace Estimates

def build (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) : Estimates s w sz m :=
  ⟨tabulate (Cost.Node.resourceEstimate s w sz) m.graph, rfl⟩

variable {s : Stats} {w : Weights} {sz : Cost.RowSizing}

instance : Subsingleton (Estimates s w sz m) where
  allEq a b := by
    cases a; cases b
    congr
    exact ‹_ = tabulate _ _›.trans (by symm; assumption)

def refresh (e : Estimates s w sz m) (u : MultiRoot) : Estimates s w sz u :=
  ⟨Transfer.refresh (Cost.Node.resourceEstimate s w sz) m.graph u.graph e.entries,
   Transfer.refresh_eq _ _ _ _ e.correct⟩

theorem refresh_eq (e : Estimates s w sz m) (u : MultiRoot) :
    e.refresh u = build s w sz u := Subsingleton.elim _ _

def eligible (e : Estimates s w sz m) (cap : Option Nat) (a : Analysis sources m) :=
  eligibleWith e.entries cap (fun i => (a.lookup i).1) m

theorem eligible_eq (e : Estimates s w sz m) (cap : Option Nat) (a : Analysis sources m) :
    e.eligible cap a = eligibleJoins s w sz cap sources m := by
  simp only [eligible, Analysis.lookup_eq, eligibleJoins, e.correct]

end Estimates

/-- The common DP kernel retains the current policy. Emit just the one additional choice. -/
def extend (eligible : List (Nat × Nat)) (cap : Option Nat) (ordinal : Nat) (p : Policy) :
    List Policy :=
  eligible[ordinal]?.toList.map fun e => ⟨p.hashJoins ++ [e], cap⟩

def PolicyPath (eligible : List (Nat × Nat)) (cap : Option Nat) : Nat → Policy → Prop
  | 0, p => p = default
  | k + 1, p => ∃ prev, PolicyPath eligible cap k prev ∧
      (p = prev ∨ p ∈ extend eligible cap k prev)

theorem policyPath_iff (eligible : List (Nat × Nat)) (cap : Option Nat)
    (k : Nat) (choices : List (Nat × Nat)) :
    (∃ p, PolicyPath eligible cap k p ∧ p.hashJoins = choices) ↔
      choices.Sublist (eligible.take k) := by
  induction k generalizing choices with
  | zero =>
    simp only [PolicyPath, List.take_zero, List.sublist_nil]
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
      have skip : ys = [] → ∃ p, PolicyPath eligible cap (k+1) p ∧
          p.hashJoins = q.hashJoins ++ ys := by
        rintro rfl
        exact ⟨q, ⟨q, hq, .inl rfl⟩, (List.append_nil _).symm⟩
      cases he : eligible[k]? with
      | none => exact skip (by simpa [he] using hy)
      | some x =>
        rw [he, Option.toList_some, List.sublist_singleton] at hy
        rcases hy with hy | rfl
        · exact skip hy
        · exact ⟨_, ⟨q, hq, .inr (List.mem_map.mpr ⟨x, by simp [he], rfl⟩)⟩, rfl⟩

theorem PolicyPath.cap_preserved {eligible : List (Nat × Nat)} {cap : Option Nat}
    {k : Nat} {p : Policy} (h : PolicyPath eligible cap k p) :
    p = default ∨ p.maxBuildRows = cap := by
  induction k generalizing p with
  | zero => exact .inl h
  | succ k ih =>
    obtain ⟨q, hq, rfl | hp⟩ := h
    · exact ih hq
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      exact .inr rfl

theorem policyPath_complete (eligible : List (Nat × Nat)) (cap : Option Nat)
    (choices : List (Nat × Nat)) :
    (∃ p, PolicyPath eligible cap eligible.length p ∧ p.hashJoins = choices) ↔
      choices.Sublist eligible := by
  simp [policyPath_iff]

def hashCharge (w : Weights) (sz : Cost.RowSizing) (kind : JoinKind)
    (p : Pred) (i j width : Nat) (get : Nat → Cost.ResourceEstimate) (e : Cost.ResourceEstimate) :=
  let v := equiJoinResources w (sz.forStats (get j).stats) kind (get i).rows (get j).rows p
    (.hashIndex (extractEquiSpec width p)) e.rows
  Cost.accountWidths sz (Cost.ResourceEstimate.stats ∘ get) e.stats (.join kind p i j) v

private def charge (w : Weights) (sz : Cost.RowSizing) (policy : Policy) : Cost.Charge :=
  fun offset n get e =>
    match policy.widthAt offset, n with
    | some width, .join kind p i j =>
      hashCharge w sz kind p i j width get e
    | _, _ => e.resources

def resources (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) :
    Policy → Cost.ResourceVector :=
  let account := Cost.chargePlan s w sz m.graph
  fun policy => account (charge w sz policy)

theorem resources_default (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) :
    resources s w sz m default = Cost.dagAllResources s w sz m.graph :=
  Cost.chargePlan_default s w sz m.graph

namespace Estimates

variable {s : Stats} {w : Weights} {sz : Cost.RowSizing}

def resources (e : Estimates s w sz m) (policy : Policy) : Cost.ResourceVector :=
  Cost.chargeCached s w sz m.graph e.entries e.correct (charge w sz policy)

theorem resources_eq (e : Estimates s w sz m) (policy : Policy) :
    e.resources policy = Physical.resources s w sz m policy := by
  rw [resources, Cost.chargeCached, e.correct]
  rfl

end Estimates

abbrev IndexProvider := (t : Table) → Option {idx : EquiIndex // idx.Matches t}

def realize (spec : EquiJoinSpec) (idx : Option EquiIndex)
    (cap : Option Nat) (rows : Nat) : PhysicalJoinAlgo :=
  if idx.any (fun x => x.cols == spec.rightCols) then .indexLookup spec
  else if cap.all (rows ≤ ·) then .hashIndex spec
  else .nestedLoop

theorem realize_build_le (spec : EquiJoinSpec) (idx : Option EquiIndex)
    (cap rows : Nat) (h : realize spec idx (some cap) rows = .hashIndex spec) :
    rows ≤ cap := by
  unfold realize at h
  split_ifs at h
  simp_all

private def probe (kind : JoinKind) (index : IndexProvider) (cap : Option Nat) (width : Nat)
    (p : Pred) (left right : Table) : Table :=
  let idx := (index right).map Subtype.val
  execEquiJoin kind (realize (extractEquiSpec width p) idx cap right.length) idx p left right

private theorem probe_correct (kind : JoinKind) (index : IndexProvider) (cap : Option Nat) (width : Nat)
    (p : Pred) (left right : Table) :
    probe kind index cap width p left right = joinRows kind p left right := by
  unfold probe
  apply execEquiJoin_correct kind width
  · intro idx h
    obtain ⟨sub, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sub.property
  · unfold realize
    split_ifs <;> simp

def runNodeWithIndex (index : IndexProvider) (policy : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) : Table :=
  match policy.widthAt offset, n with
  | some width, .join kind p i j => probe kind index policy.maxBuildRows width p (get i) (get j)
  | _, _ => n.exec db get

theorem runNodeWithIndex_correct (index : IndexProvider) (policy : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) :
    runNodeWithIndex index policy offset db get n = n.exec db get := by
  unfold runNodeWithIndex
  split
  · exact probe_correct _ _ _ _ _ _ _
  · rfl

def runNode := runNodeWithIndex (fun _ => none)

theorem runNode_correct (policy : Policy) (offset : Nat) (db : DB) (get : Nat → Table) (n : Node) :
    runNode policy offset db get n = n.exec db get :=
  runNodeWithIndex_correct _ _ _ _ _ _

end SummonDB.Physical
