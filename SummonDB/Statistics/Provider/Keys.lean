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
def StatsProvider.joinRows? (sp : StatsProvider) (s : Stats) (l r : PlanStats)
    (k : JoinKind) (p : Pred) : Option Nat := do
  let width := (← l.origins).length
  let keys ← (splitConjuncts p).mapM fun (q : Pred) => do
    let .eq (.col a) (.col b) := q | none
    let j := max a b - width
    let i ← bindsRightCol width j q
    return (i,j)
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

end SummonDB.Statistics
