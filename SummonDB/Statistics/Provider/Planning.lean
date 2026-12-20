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

private def projection (input : PlanStats) (es : List Expr) : PlanStats :=
  let values := es.zipIdx.filterMap fun (e,j) =>
    match e with
    | .col i => (input.bindings.lookup i).map (j, ·)
    | .lit v => some (j,v)
    | _ => none
  {origins := some (projected input es), bindings := values}

private def StatsProvider.layout (sp : StatsProvider) (get : Nat → PlanStats)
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
  | .project es i => projection (get i) es
  | .calc p es i => projection (restricted (get i) p) es
  | .join _ _ i j | .correlate _ _ _ i j | .asofJoin _ i j =>
    {origins := do return (← (get i).origins) ++ (← (get j).origins)}
  | .aggregate spec i =>
    {origins := some (projected (get i) spec.keys ++ List.replicate spec.calls.length none)}
  | .window spec i =>
    {origins := (get i).origins.map (· ++ List.replicate spec.functions.length none)}
  | .union _ i j =>
    {origins := do
      let a ← (get i).origins
      let b ← (get j).origins
      guard (a.length == b.length)
      return a.zipWith (fun x y => if x == y then x else none) b}
  | _ =>
    let w := rowWidthProperty.derive (fun i => (get i).origins.map List.length) n
    {origins := w.map (List.replicate · none)}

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
      (sp.joinRows? s (get i) (get j) k p).getD fallback
    | _ => fallback

private def mergeChanges (obs : ObservedCost) (chg? : Option Changes) : ObservedCost :=
  match chg? with
  | none => obs
  | some c => { obs with stateBytes := c.peak, changes := c.maintenance }

def StatsProvider.planStep (sp : StatsProvider) (s : Stats) (get : Nat → PlanStats)
    (n : Node) (fallback : Nat) : PlanStats :=
  let e := sp.layout get n
  let bytes := match e.rowBytes with
    | some b => some b
    | none => sp.bytes? e
  let rows := sp.predicted s get n fallback
  let base : PlanStats := { e with rows := rows, rowBytes := bytes }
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
