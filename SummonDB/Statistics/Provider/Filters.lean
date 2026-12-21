import SummonDB.Metadata.Properties.MatchBounds
import SummonDB.Statistics.Provider.Core
import SummonDB.Semantics.Substitution

namespace SummonDB

def PlanStats.origin (e : PlanStats) (i : Nat) : Option (String × Nat) :=
  match e.origins with
  | some os => os[i]?.join
  | none => e.identitySource.map (·, i)

namespace Statistics

private def filterColumns : Pred → Option (List Nat)
  | .eq (.col i) (.lit _) | .eq (.lit _) (.col i) | .gt (.col i) (.lit _)
  | .gt (.lit _) (.col i) | .isNull (.col i)
  | .eq (.call .like (.col i) (.lit _)) (.lit _)
  | .eq (.lit _) (.call .like (.col i) (.lit _))
  | .eq (.call .startsWith (.col i) (.lit _)) (.lit _)
  | .eq (.lit _) (.call .startsWith (.col i) (.lit _)) => some [i]
  | .neg p => filterColumns p
  | .and p q | .or p q => return (← filterColumns p) ++ (← filterColumns q)
  | _ => none

def sourcePredicate (e : PlanStats) (p : Pred) : Option (String × Pred) := do
  if let some name := e.identitySource then return (name,p)
  let cols ← filterColumns p
  let name := (← e.origin (← cols.head?)).1
  guard (cols.all fun i => (e.origin i).any (·.1 == name))
  let es := (← e.origins).map fun ref => Expr.col (ref.map Prod.snd |>.getD 0)
  return (name, p.mapExpr (Expr.substCols es))

def FragmentProfile.summary : FragmentProfile → TableProfile
  | .node t _ => t

def complete (parts : List FragmentProfile) (rows epoch : Nat) : Bool :=
  !parts.isEmpty && (parts.map (·.summary.rowCount)).sum == rows &&
    parts.all fun f => !f.summary.provenance.stale && f.summary.provenance.epoch == epoch

/-- Local summaries must never inherit a whole-table index or composite distribution. -/
def localRows (sp : StatsProvider) (p : Pred) : FragmentProfile → Nat
  | .node t children =>
    if complete children t.rowCount t.provenance.epoch then
      (children.map fun child => localRows sp p child).sum
    else
      let localStats : StatsProvider := {
        profiles := fun _ => some t
        support := sp.support
        defaultSelectivityBp := sp.defaultSelectivityBp }
      (localStats.baseFilterInterval t.name p).estimate

/-- Numeric ranges and date ranges share the same interpolation model. -/
def statNumber : Cell → Option ℚ
  | .scalar (.date d) => some d
  | x => x.number?

private def rangeFraction (c : ColumnStats) (v : Cell) (less : Bool) : Option ℚ := do
  let x ← statNumber v
  let lo ← c.lower
  let hi ← c.upper
  if hi < lo then none else
    if hi == lo then return if (if less then lo < x else x < lo) then 1 else 0
    let f := if less then x-lo else hi-x
    return min 1 (max 0 (f / (hi-lo)))

/-- Back off to column bounds and NDV when the storage engine supplies no histogram.
    Conjunction and disjunction use an independence estimate. -/
def columnFraction (cols : Nat → ColumnStats) : Pred → Option ℚ
  | .const b => some (if b then 1 else 0)
  | .eq (.col i) (.lit v) | .eq (.lit v) (.col i) => do
    if v == .null then return 0
    let c := cols i
    if let some x := statNumber v then
      if c.lower.any (x < ·) || c.upper.any (· < x) then return 0
    return 1 / (max 1 (← c.distinct) : Nat)
  | .gt (.col i) (.lit v) => rangeFraction (cols i) v false
  | .gt (.lit v) (.col i) => rangeFraction (cols i) v true
  | .eq (.call .like _ (.lit _)) (.lit (.scalar (.bool true)))
  | .eq (.lit (.scalar (.bool true))) (.call .like _ (.lit _))
  | .eq (.call .startsWith _ (.lit _)) (.lit (.scalar (.bool true)))
  | .eq (.lit (.scalar (.bool true))) (.call .startsWith _ (.lit _)) => some (1 / 10)
  | .neg p => return 1 - (← columnFraction cols p)
  | .and p q => do
    let a ← columnFraction cols p
    let b ← columnFraction cols q
    return a*b
  | .or p q => do
    let a ← columnFraction cols p
    let b ← columnFraction cols q
    return a+b-a*b
  | _ => none

-- Intersect cuts on the same column before combining unrelated predicates.
-- For example, A >= lo AND A < hi has selectivity CDF(hi) - CDF(lo).
private def cut : Pred → Option (Nat × Bool)
  | .gt (.col i) (.lit _) | .neg (.gt (.lit _) (.col i)) => some (i,true)
  | .gt (.lit _) (.col i) | .neg (.gt (.col i) (.lit _)) => some (i,false)
  | _ => none

private def conjunction (cols : Nat → ColumnStats) (ps : List Pred) : Option ℚ := do
  let mut ranges : List (Nat × ℚ × ℚ) := []
  let mut other : ℚ := 1
  for p in ps do
    let f ← columnFraction cols p
    if let some (i, lower) := cut p then
      let (a,b) := (ranges.lookup i).getD (0,1)
      let interval := if lower then (max a (1-f),b) else (a,min b f)
      ranges := (i,interval) :: ranges.filter (·.1 != i)
    else
      other := other * f
  return ranges.foldl (fun acc (_,a,b) => acc * max 0 (b-a)) other

def columnRows (cols : Nat → ColumnStats) (p : Pred) (rows : Nat) : Option Nat := do
  let estimate := rows * (← conjunction cols (DAG.splitConjuncts p))
  return if estimate ≤ 0 then 0 else min rows (max 1 (estimate.num.toNat / estimate.den))

/-- A residual such as a column-to-column comparison need not erase a useful
    range estimate on a projected column. Intersect both cuts on each column.
    Take the most selective estimate rather than multiplying correlated cuts
    inferred through the residual. This only refines the costing fallback. -/
private def StatsProvider.partialRangeRows (sp : StatsProvider) (input : PlanStats)
    (p : Pred) (fallback : Nat) : Nat := Id.run do
  let .and .. := p | return fallback
  let cuts := (DAG.splitConjuncts p).filterMap fun q => do
    let (i, _) ← cut q
    return (i, q)
  let mut estimate := fallback
  for i in (cuts.map Prod.fst).eraseDups do
    let some (name, c) := input.origin i | continue
    let ps := (cuts.filter (·.1 == i)).map Prod.snd
    let some fraction := conjunction (fun _ => sp.base.columns name c) ps | continue
    let n := input.rows * fraction
    estimate := min estimate (max 1 (n.num.toNat / n.den))
  return estimate

def StatsProvider.filtered (sp : StatsProvider) (input : PlanStats) (p : Pred)
    (fallback : Nat) : Nat := Id.run do
  if input.rows == 0 then return 0
  let nonEmptyFallback :=
    match p with
    | .const true => input.rows
    | .const false | .unknown => 0
    | _ => min input.rows (max 1 fallback)
  let some (name, q) := sourcePredicate input p |
    return sp.partialRangeRows input p nonEmptyFallback
  if let some bp := sp.support.selectivityBp? q then
    return if bp == 0 then 0 else min input.rows (max 1 (input.rows * bp / 10000))
  let fallback := match columnRows (sp.base.columns name) q input.rows with
    | some rows => rows
    | none => sp.partialRangeRows input p nonEmptyFallback
  let total := sp.rows name
  if total == 0 then return fallback
  let parts := sp.fragments name
  let profile := sp.profiles name
  let epoch := (profile.map (·.provenance.epoch)).getD 0
  let feedback := (sp.feedback.lookup? name q).isSome
  if !feedback && complete parts total epoch then
    let s := (parts.map (localRows sp q)).sum
    return if s == 0 then 0 else min input.rows (max 1 (s * input.rows / total))
  let some t := profile | return sp.feedback.estimateRows name q fallback input.rows
  if t.provenance.stale then return fallback
  let cols := (filterColumns q).getD []
  if cols.any (fun i => (t.columns i).provenance.stale) then return fallback
  let current := {sp with
    indexes := fun src col => (sp.indexes src col).filter (·.provenance.epoch == epoch)
    composites := fun src keys => (sp.composites src keys).filter fun cd =>
      !cd.provenance.stale && cd.provenance.epoch == epoch && cd.cols == keys}
  if !feedback then
    match q with
    | .eq (.col i) (.lit v) | .eq (.lit v) (.col i) =>
      let d := t.columns i
      if !d.provenance.isExactFresh && !d.mcvs.isEmpty && (current.indexes name i).isNone then
        let m := mcvEqEstimate d v
        return if m == 0 then 0 else min input.rows (max 1 (m * input.rows / max 1 d.rowCount))
    | _ => pure ()
  let iv := current.filterInterval name q
  return if iv.estimate == 0 then 0 else min input.rows (max 1 (iv.estimate * input.rows / total))

def StatsProvider.filterRows (sp : StatsProvider) (input : PlanStats) (p : Pred)
    (fallback : Nat) : Nat :=
  match p with
  | .const true => input.rows
  | .const false | .unknown => 0
  | _ => min input.rows (sp.filtered input p fallback)

theorem StatsProvider.filterRows_le (sp : StatsProvider) (input : PlanStats) (p : Pred)
    (fallback : Nat) : sp.filterRows input p fallback ≤ input.rows := by
  cases p with
  | const b => cases b <;> simp [filterRows]
  | unknown => exact Nat.zero_le _
  | _ => exact Nat.min_le_left _ _

end Statistics
end SummonDB
