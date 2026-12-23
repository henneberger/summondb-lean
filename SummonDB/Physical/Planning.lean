import SummonDB.Metadata.Cardinality
import SummonDB.Physical.Join.OrientInner
import SummonDB.Physical.Access.LayoutDemand
import SummonDB.Physical.CTE.Schedule
import SummonDB.Physical.Policy
import SummonDB.Physical.Access.IndexScan
import SummonDB.Physical.Aggregate.Streaming
import SummonDB.Cost.Accounting.Policy
import SummonDB.Metadata.Schema
import SummonDB.Metadata.Cache.Plan
import SummonDB.Physical.Join.Kinds

namespace SummonDB.Physical
open DAG

def eligibleExtWith (estimates : List Cost.ResourceEstimate)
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

private def eligibleWith (estimates : List Cost.ResourceEstimate)
    (cap : Option Nat) (schemaAt : Nat → Option Schema) (m : MultiRoot) : List (Nat × Nat) :=
  (eligibleExtWith estimates cap schemaAt m).filterMap fun
    | (i, .hashJoin w) => some (i,w)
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
  eligible[ordinal]?.toList.map fun e => ⟨p.decisions ++ [(e.1, .hashJoin e.2)], cap⟩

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
        simpa [Policy.hashJoins] using
          (((ih _).mp ⟨q, hq, rfl⟩).append (List.singleton_sublist.mpr hx))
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
        · exact ⟨_, ⟨q, hq, .inr (List.mem_map.mpr ⟨x, by simp [he], rfl⟩)⟩, by simp [Policy.hashJoins]⟩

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

/-- Column and literal references bind existing vectors. Only operators
    above those leaves need scalar evaluation. -/
private def scalarOps : Expr → Nat
  | .col _ | .lit _ => 0
  | .abs a => 1 + scalarOps a
  | .add a b | .mul a b | .call _ a b => 1 + scalarOps a + scalarOps b

private def predicateOps : Pred → Nat
  | .const _ | .unknown => 0
  | .isNull a => 1 + scalarOps a
  | .notDistinct a b | .gt a b | .eq a b => 1 + scalarOps a + scalarOps b
  | .and a b | .or a b => 1 + predicateOps a + predicateOps b
  | .neg a => 1 + predicateOps a

/-- Price the orientation used at export. Residual predicates run on key
    matches, before the final join predicate reduces the result. -/
def hashCharge (s : Stats) (w : Weights) (sz : Cost.RowSizing) (kind : JoinKind)
    (p : Pred) (i j width : Nat) (get : Nat → Cost.ResourceEstimate) (e : Cost.ResourceEstimate) :=
  let inputs := Cost.ResourceEstimate.stats ∘ get
  let spec := extractEquiSpec width p
  let l := inputs i
  let r := inputs j
  let flip := match kind with
    | .inner =>
      let (a,b) := effectiveSideRows s width p l r
      decide (smallerBuild {l with rows := a} {r with rows := b})
    | .semi | .anti => decide (smallerBuild l r)
    | _ => false
  let (probe, build) := if flip then (r,l) else (l,r)
  let residual := predicateOps spec.residual
  let hits := if residual == 0 then 0 else
    match s.refine with
    | some refine =>
      (refine inputs (.join .inner spec.keysPred i j) (max l.rows r.rows)).rows
    | none => max l.rows r.rows
  let v := Cost.hashJoinResourcesForHits w (sz.forStats build) probe.rows build.rows
    e.rows spec.keys.length residual (min hits (l.rows * r.rows))
  Cost.accountWidths sz inputs e.stats (.join kind p i j) v

private def logicalCharge (s : Stats) (w : Weights) (sz : Cost.RowSizing)
    (bounds : Array CardBound) : Cost.Charge :=
  fun offset n get e =>
    let inputs := Cost.ResourceEstimate.stats ∘ get
    let localCost := Cost.Node.localResources s w (sz.operatorSize inputs e.stats n)
      (PlanStats.rows ∘ inputs) e.rows n
    let account := Cost.accountWidths sz inputs e.stats n
    match n with
    | .project es _ =>
      if es.all isPureColExpr then { work := 1 } else
        let work := e.rows * (w.emitRow + (es.map scalarOps).sum * w.scalar)
        account {localCost with work, latency := work}
    | .calc p es i =>
      let work := (get i).rows * p.work * w.scalar + e.rows * (es.map scalarOps).sum * w.scalar
      account {localCost with work, latency := work}
    | .join kind p i j =>
      -- A selectivity estimate can round a large relation down to one.
      -- Only structural bounds justify pricing the RHS as a scalar.
      if (get j).rows == 1 && (kind == .inner || kind == .semi || kind == .anti) &&
          bounds[offset + 1 + j]?.any (·.atMostOne) then
        let work := (get i).rows * predicateOps p * w.scalar + e.rows * w.emitRow
        account {localCost with work, latency := localCost.startup + work}
      else account localCost
    | _ => account localCost

private def charge (s : Stats) (w : Weights) (sz : Cost.RowSizing) (policy : Policy)
    (bounds : Array CardBound) : Cost.Charge :=
  fun offset n get e =>
    let inputs := Cost.ResourceEstimate.stats ∘ get
    let account := Cost.accountWidths sz inputs e.stats n
    match policy.decisionAt offset, n with
    | some (.hashJoin width), .join kind p i j =>
      hashCharge s w sz kind p i j width get e
    | some .indexFilter, .filter p i =>
      accessResources w (sz.forStats e.stats).rowBytes sz.pageBytes (get i).rows e.rows p
        (.pointLookup (extractPointLookup p))
    | some .streamAgg, .aggregate _ i =>
      account (aggResources w (sz.forStats e.stats).rowBytes sz.hashEntryBytes (get i).rows e.rows .streamAgg)
    | _, _ => logicalCharge s w sz bounds offset n get e

private def executionResources (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot)
    (entries : List Cost.ResourceEstimate) (cost : Array CardBound → Cost.Charge) : Cost.ResourceVector :=
  let es := entries.toArray
  let widths := retainedRowBytes s m (fun i => es[i]!.stats)
  let narrowed := es.mapIdx fun i e => {e with stats := {e.stats with rowBytes := widths[i]!}}
  scheduledResources w sz m narrowed (cost (cardBounds .none m.graph).toArray)

def resources (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) :
    Policy → Cost.ResourceVector :=
  fun policy => executionResources s w sz m (tabulate (Cost.Node.resourceEstimate s w sz) m.graph)
    (charge s w sz policy)

/-- Baseline with the same retained layouts and sharing schedule as all
    physical alternatives, and no optional implementation decisions. -/
def baselineResources (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) :=
  executionResources s w sz m (tabulate (Cost.Node.resourceEstimate s w sz) m.graph)
    (logicalCharge s w sz)

theorem resources_default (s : Stats) (w : Weights) (sz : Cost.RowSizing) (m : MultiRoot) :
    resources s w sz m default = baselineResources s w sz m := by
  have h : charge s w sz default = logicalCharge s w sz := by
    funext bounds offset n get e
    cases n <;> rfl
  rw [resources, h, baselineResources]

namespace Estimates

variable {s : Stats} {w : Weights} {sz : Cost.RowSizing}

def resources (e : Estimates s w sz m) (policy : Policy) : Cost.ResourceVector :=
  executionResources s w sz m e.entries (charge s w sz policy)

theorem resources_eq (e : Estimates s w sz m) (policy : Policy) :
    e.resources policy = Physical.resources s w sz m policy := by
  rw [resources, e.correct]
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

/-- Execute a single DAG node under an `Policy` and runtime `IndexProvider`,
    with verified fallback to logical `Node.exec` whenever runtime preconditions fail. -/
def runNodeWithIndex (index : IndexProvider) (policy : Policy) (offset : Nat)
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

/-- End-to-end exactness of `runNodeWithIndex` against frozen `DAG.Node.exec` for all nodes,
    policies, databases, and index providers (including missing/mismatched indexes,
    exceeded build caps, ragged rows, and non-contiguous aggregate inputs). -/
theorem runNodeWithIndex_correct (index : IndexProvider) (policy : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) :
    runNodeWithIndex index policy offset db get n = n.exec db get := by
  unfold runNodeWithIndex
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

def runNode := runNodeWithIndex (fun _ => none)

theorem runNode_correct (policy : Policy) (offset : Nat) (db : DB) (get : Nat → Table) (n : Node) :
    runNode policy offset db get n = n.exec db get :=
  runNodeWithIndex_correct _ _ _ _ _ _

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
    (p : Policy) : List Policy :=
  eligible[ordinal]?.toList.map fun e => ⟨p.decisions ++ [e], cap⟩

def ExtPolicyPath (eligible : List (Nat × Decision)) (cap : Option Nat) : Nat → Policy → Prop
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
    {k : Nat} {p : Policy} (h : ExtPolicyPath eligible cap k p) :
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

/-- Default physical seed policy selecting all eligible hash-join decisions under `cap`. -/
def hashJoinPolicy (cap : Option Nat) (eligible : List (Nat × Decision)) : Policy :=
  { maxBuildRows := cap
    decisions := eligible.filter fun (_, d) => match d with | .hashJoin _ => true | _ => false }

/-- Toggle or extend the physical decision at position `i` of `eligible`. -/
def stepPolicy (eligible : List (Nat × Decision)) (cap : Option Nat) (i : Nat)
    (p : Policy) : List Policy :=
  match eligible[i]? with
  | some d =>
    if p.decisions.contains d then
      [{ p with decisions := p.decisions.filter (· != d) }]
    else
      extExtend eligible cap i p
  | none => []

/-- Default physical search depth for `m`, accounting for correlated nodes that may
    decorrelate into joins during logical exploration. -/
def defaultPhysicalDepth (m : MultiRoot) : Nat :=
  maxPhysicalDecisions m + m.graph.countP fun | .correlate .. => true | _ => false

end SummonDB.Physical
