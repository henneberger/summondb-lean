import SummonDB.Metadata.Properties.Equivalence
import SummonDB.Statistics.Provider.Keys
import SummonDB.Statistics.Provider.Storage
import SummonDB.Metadata.Width

namespace SummonDB.Statistics
open DAG

private def projected (input : PlanStats) (es : List Expr) :=
  es.map fun | .col i => input.origin i | _ => none

private def restricted (input : PlanStats) (p : Pred) : PlanStats :=
  let equalities := (splitConjuncts p).filterMap fun
    | .eq (.col i) (.lit v) | .eq (.lit v) (.col i) => some (i,v)
    | .isNull (.col i) => some (i,Cell.null)
    | _ => none
  {input with bindings := equalities ++ input.bindings}

private def projection (sp : StatsProvider) (s : Stats) (input : PlanStats)
    (es : List Expr) : PlanStats :=
  let values := es.zipIdx.filterMap fun (e,j) =>
    match e with
    | .col i => (input.bindings.lookup i).map (j, ·)
    | .lit v => some (j,v)
    | _ => none
  let ndvs := es.zipIdx.filterMap fun (e,j) =>
    match e with
    | .col i => (input.colNdvs.lookup i).map (j, ·)
    | _ => (sp.exprNdv s input e true).map (j, ·)
  {origins := some (projected input es), bindings := values, colNdvs := ndvs}

/-- An inner equality restricts both output keys to their common domain.
    Keep the estimate across fanout and subsequent projections. It is never
    used as a key or a certificate of referential integrity. -/
private def matchedNdvs (s : Stats) (l r : PlanStats) (p : Pred)
    (ndvs : List (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let some left := l.origins | return ndvs
  let some right := r.origins | return ndvs
  let origins := left ++ right
  let pairs := predEqPairs p
  let domain := fun i => (ndvs.lookup i).orElse fun _ => do
    let (name, c) ← origins[i]?.join
    (s.columns name c).distinct
  let mut seen := []
  let mut result := ndvs
  for (a, _) in pairs do
    if seen.contains a then continue
    let keys := EqClasses.closureGo pairs pairs.length [a]
    seen := keys ++ seen
    let d :: ds := keys.filterMap domain | continue
    let common := ds.foldl min d
    for k in keys do
      if domain k != some common then
        result := (k, common) :: result.filter (·.1 != k)
  return result

private def StatsProvider.layout (sp : StatsProvider) (s : Stats) (get : Nat → PlanStats)
    (n : Node) : PlanStats :=
  match n with
  | .scan name =>
    {identitySource := some name
     origins := (sp.width name).map fun w => (List.range w).map fun i => some (name,i)}
  | .filter p i => restricted (get i) p
  | .sort _ _ _ i | .sortExchange _ _ i | .tableSpool i | .exchange _ i
  | .snapshot _ _ _ i | .minus _ i _ | .intersect _ i _
  | .join .semi _ i _ | .join .anti _ i _
  | .correlate .semi _ _ i _ | .correlate .anti _ _ i _ => get i
  | .project es i => projection sp s (get i) es
  | .calc p es i => projection sp s (restricted (get i) p) es
  | .join k p i j | .correlate k p _ i j =>
    let l := get i
    let r := get j
    let leftPad := match k with | .right _ | .full .. => 1 | _ => 0
    let rightPad := match k with | .left _ | .full .. => 1 | _ => 0
    let lNdvs := l.colNdvs.map fun (c, v) => (c, v + leftPad)
    let rNdvs := match l.origins with
      | some lo => r.colNdvs.map fun (c, v) => (lo.length + c, v + rightPad)
      | none => []
    {origins := do return (← l.origins) ++ (← r.origins)
     colNdvs := if k == .inner then matchedNdvs s l r p (lNdvs ++ rNdvs) else lNdvs ++ rNdvs}
  | .asofJoin _ i j =>
    let l := get i
    let r := get j
    let rNdvs := match l.origins with
      | some lo => r.colNdvs.map fun (c, v) => (lo.length + c, v)
      | none => []
    {origins := do return (← l.origins) ++ (← r.origins)
     colNdvs := l.colNdvs ++ rNdvs}
  | .aggregate spec i =>
    let keyNdvs := spec.keys.zipIdx.filterMap fun (e, j) =>
      match e with
      | .col k => (get i).colNdvs.lookup k |>.map (j, ·)
      | _ => (sp.exprNdv s (get i) e true).map (j, ·)
    {origins := some (projected (get i) spec.keys ++ List.replicate spec.calls.length none)
     colNdvs := keyNdvs}
  | .window spec i =>
    {origins := (get i).origins.map (· ++ List.replicate spec.functions.length none)
     colNdvs := (get i).colNdvs}
  | .union _ i j =>
    {origins := do
      let a ← (get i).origins
      let b ← (get j).origins
      guard (a.length == b.length)
      return a.zipWith (fun x y => if x == y then x else none) b}
  | _ =>
    let w := rowWidthProperty.derive (fun i => (get i).origins.map List.length) n
    {origins := w.map (List.replicate · none)}

private def clampColNdvs (s : Stats) (e : PlanStats) (rows : Nat) : List (Nat × Nat) :=
  match e.origins with
  | none => e.colNdvs.map fun (i, n) => (i, min n rows)
  | some os =>
    (List.range os.length).filterMap fun i =>
      let existing := e.colNdvs.lookup i
      let orig := (e.origin i).bind fun (name, c) => (s.columns name c).distinct
      match existing, orig with
      | some n, some d => some (i, min (min n d) rows)
      | some n, none => some (i, min n rows)
      | none, some d => if rows < d then some (i, rows) else none
      | none, none => none

private def StatsProvider.bytes? (sp : StatsProvider) (e : PlanStats) : Option Nat := do
  let cols ← e.origins
  guard (!cols.isEmpty)
  let sizes ← cols.mapM fun ref => do
    let (name,c) ← ref
    sp.columnBytes name c
  return sizes.sum

def StatsProvider.predicted (sp : StatsProvider) (s : Stats) (get : Nat → PlanStats)
    (n : Node) (fallback : Nat) : Nat :=
  match sp.secondary.operatorCardHook n (PlanStats.rows ∘ get) with
  | some count => count
  | none =>
    match n with
    | .tableFunctionScan f => sp.support.tableFunctionRows f
    | .filter p i | .calc p _ i => sp.filterRows (get i) p fallback
    | .aggregate spec i => sp.groupRows s (get i) spec
    | .join k p i j | .correlate k p none i j =>
      let lRows := (get i).rows
      let rRows := (get j).rows
      let nonEmptyFloor := fun est =>
        if lRows > 0 && rRows > 0 && p != .const false && p != .unknown then
          match k with
          | .inner | .semi => max 1 est
          | .left _ => max lRows est
          | .right _ => max rRows est
          | .full .. => max (max lRows rRows) est
          | .anti => est
        else est
      match sp.joinRows? s (get i) (get j) k p with
      | some est =>
        match k with
        | .semi => min lRows est
        | _ => est
      | none =>
        match k with
        | .semi => min lRows (nonEmptyFloor fallback)
        | .anti =>
          if p == .const true then fallback
          else antiFloor lRows rRows fallback
        | _ => nonEmptyFloor fallback
    | _ => fallback

private def mergeChanges (obs : ObservedCost) (chg? : Option Changes) : ObservedCost :=
  match chg? with
  | none => obs
  | some c => { obs with stateBytes := c.peak, changes := c.maintenance }

def StatsProvider.planStep (sp : StatsProvider) (s : Stats) (get : Nat → PlanStats)
    (n : Node) (fallback : Nat) : PlanStats :=
  let e := sp.layout s get n
  let bytes := match e.rowBytes with
    | some b => some b
    | none => sp.bytes? e
  let rows := sp.predicted s get n fallback
  let ndvs :=
    let baseNdvs := clampColNdvs s e rows
    match n with
    | .aggregate spec _ =>
      if spec.sets.isNone && spec.keys.length == 1 then
        (0, rows) :: baseNdvs.filter (·.1 != 0)
      else baseNdvs
    | _ => baseNdvs
  let base : PlanStats := { e with rows := rows, rowBytes := bytes, colNdvs := ndvs }
  let chg? := sp.changes n []
  match n with
  | .scan name =>
    let obs := match (sp.access name (.const true)).map readCost with
      | some o => mergeChanges o chg?
      | none => mergeChanges base.observed chg?
    { base with
      sample := sp.sample name
      uncertainty := sp.uncertainty name
      observed := obs }
  | .filter p i | .calc p _ i =>
    let sample := (get i).sample.map fun smp =>
      { smp with data := smp.data.filter (test p) }
    let obs := match sourcePredicate (get i) p with
      | some (name, q) =>
        match (sp.access name q).map readCost with
        | some o => mergeChanges o chg?
        | none => mergeChanges base.observed chg?
      | none => mergeChanges base.observed chg?
    { base with
      sample := sample
      observed := obs }
  | _ =>
    { base with observed := mergeChanges base.observed chg? }

theorem StatsProvider.planStep_filter_le (sp : StatsProvider) (s : Stats)
    (get : Nat → PlanStats) (p : Pred) (i fallback : Nat)
    (h : sp.secondary.operatorCardHook (.filter p i) (PlanStats.rows ∘ get) = none) :
    (sp.planStep s get (.filter p i) fallback).rows ≤ (get i).rows := by
  simp only [planStep, predicted, h]
  exact sp.filterRows_le _ _ _

end SummonDB.Statistics
