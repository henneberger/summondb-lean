import Mathlib.Algebra.BigOperators.Group.List.Basic
import SummonDB.Statistics.Provider.Filters
import SummonDB.Metadata.Properties.MatchBounds

namespace SummonDB.Statistics
open DAG

private def originKeys (input : PlanStats) (cols : List Nat) :
    Option (String × List Nat) := do
  let refs ← cols.mapM input.origin
  let first ← refs.head?
  guard (refs.all (·.1 == first.1))
  return (first.1, refs.map Prod.snd)

private def StatsProvider.freshComposite (sp : StatsProvider) (input : PlanStats)
    (cols : List Nat) : Option CompositeDistribution := do
  let (name, keys) ← originKeys input cols
  let cd ← sp.composites name keys
  guard (!cd.provenance.stale && cd.cols == keys)
  guard ((sp.profiles name).all fun t =>
    !t.provenance.stale && t.provenance.epoch == cd.provenance.epoch)
  return cd

private def StatsProvider.keyStats (sp : StatsProvider) (input : PlanStats)
    (cols : List Nat) : Option CompositeDistribution := do
  let [i] := cols | sp.freshComposite input cols
  let (name, c) ← input.origin i
  let t ← sp.profiles name
  let d := t.columns c
  guard (!t.provenance.stale && !d.provenance.stale)
  return { cols := [c], rowCount := d.rowCount, nonNullTupleCount := d.nonNullCount,
           ndv := d.ndv, frequencies := d.frequencies.map fun (v,k) => ([v],k)
           provenance := d.provenance }

private def StatsProvider.ndv (sp : StatsProvider) (s : Stats) (input : PlanStats)
    (i : Nat) (includeNull : Bool) : Option Nat := do
  if let some v := input.bindings.lookup i then
    return if includeNull || v != .null then min 1 input.rows else 0
  let (name,c) ← input.origin i
  let n ← (s.columns name c).distinct
  let nulls := (sp.profiles name).any fun t => (t.columns c).nullCount > 0
  return min input.rows (n + if includeNull && nulls then 1 else 0)

def StatsProvider.groupRows (sp : StatsProvider) (s : Stats) (input : PlanStats)
    (spec : Grouping) : Nat :=
  ((spec.sets.getD [List.range spec.keys.length]).map fun ks =>
    if ks.isEmpty then 1 else
    let keys := (ks.filterMap (spec.keys[·]?)).eraseDups
    let cols := keys.filterMap fun | .col i => some i | _ => none
    let computed := keys.any fun | .lit _ | .col _ => false | _ => true
    if computed then input.rows else
    let counts := cols.map fun i => (sp.ndv s input i true).getD input.rows
    let cd := if cols.length > 1 && input.bindings.isEmpty then sp.freshComposite input cols else none
    min input.rows (groupByInterval input.rows cd counts).estimate).sum

private def joinOutput (kind : JoinKind) (l r pairs hitL hitR : Nat) : Nat :=
  let nl := min l (min pairs hitL)
  let nr := min r (min pairs hitR)
  match kind with
  | .inner => pairs
  | .semi => nl
  | .anti => l - nl
  | .left _ => pairs + (l - nl)
  | .right _ => pairs + (r - nr)
  | .full .. => pairs + (l - nl) + (r - nr)

theorem semi_anti_partition (l r pairs hitL hitR : Nat) :
    joinOutput .semi l r pairs hitL hitR + joinOutput .anti l r pairs hitL hitR = l := by
  simp only [joinOutput]
  omega

private def StatsProvider.keyHits (sp : StatsProvider) (input : PlanStats) (i : Nat)
    (v : Cell) : Nat :=
  if v == .null then 0 else
  match input.bindings.lookup i with
  | some bound => if v == bound then input.rows else 0
  | none => sp.filterRows input (.eq (.col i) (.lit v)) (input.rows / 2)

/-- Exact key frequencies account for duplicate fanout and unmatched keys separately.
    After a restriction the scaled inner product is only a cost estimate. -/
private def StatsProvider.keyRows (sp : StatsProvider) (s : Stats) (l r : PlanStats)
    (k : JoinKind) (keys : List (Nat × Nat)) : Option Nat := do
  let lc := keys.map Prod.fst
  let rc := keys.map Prod.snd
  let pairs := l.rows * r.rows
  if let [(i,j)] := keys then
    if let some v := l.bindings.lookup i then
      let hits := sp.keyHits r j v
      return joinOutput k l.rows r.rows (l.rows * hits) l.rows hits
    if let some v := r.bindings.lookup j then
      let hits := sp.keyHits l i v
      return joinOutput k l.rows r.rows (hits * r.rows) hits r.rows
  if let some a := sp.keyStats l lc then
    if let some b := sp.keyStats r rc then
      let base := a.rowCount * b.rowCount
      if base > 0 then
        let n := min pairs ((a.equiJoinInterval b).estimate * pairs / base)
        if a.provenance.isExactFresh && b.provenance.isExactFresh &&
            a.rowCount == l.rows && b.rowCount == r.rows then
          return joinOutput k l.rows r.rows n (freqSemiCount a.frequencies b.frequencies)
            (freqSemiCount b.frequencies a.frequencies)
        return joinOutput k l.rows r.rows n n n
  let left ← lc.mapM fun i => sp.ndv s l i false
  let right ← rc.mapM fun i => sp.ndv s r i false
  let denom := max (min l.rows left.prod) (min r.rows right.prod)
  let n := pairs / denom
  return joinOutput k l.rows r.rows n n n

private def equiPair (width : Nat) (q : Pred) : Option (Nat × Nat) := do
  let .eq (.col a) (.col b) := q | none
  let j := max a b - width
  return (← bindsRightCol width j q, j)

/-- Estimate equijoin fanout before applying any residual restrictions. -/
def StatsProvider.joinRows? (sp : StatsProvider) (s : Stats) (l r : PlanStats)
    (k : JoinKind) (p : Pred) : Option Nat := do
  let width := (← l.origins).length
  let (equalities, residual) := (splitConjuncts p).partition fun q => (equiPair width q).isSome
  let keys ← equalities.mapM (equiPair width)
  guard (!keys.isEmpty)
  if residual.isEmpty then return ← sp.keyRows s l r k keys
  let pairs ← sp.keyRows s l r .inner keys
  let cols := fun i =>
    let origin := if i < width then l.origin i else r.origin (i-width)
    (origin.map fun (name,col) => s.columns name col).getD {}
  let n := residual.foldr Pred.and (.const true)
  -- Scale matched rows separately from pair multiplicity. A duplicate-rich
  -- build input does not imply that every probe row has a match.
  let restrict := fun rows => (columnRows cols n rows).getD (s.kept n rows)
  return joinOutput k l.rows r.rows (restrict pairs)
    (restrict (min pairs l.rows)) (restrict (min pairs r.rows))

end SummonDB.Statistics
