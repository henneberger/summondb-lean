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
  | .gt (.lit _) (.col i) | .isNull (.col i) => some [i]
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

private def FragmentProfile.summary : FragmentProfile → TableProfile
  | .node t _ => t

private def complete (parts : List FragmentProfile) (rows epoch : Nat) : Bool :=
  !parts.isEmpty && (parts.map (·.summary.rowCount)).sum == rows &&
    parts.all fun f => !f.summary.provenance.stale && f.summary.provenance.epoch == epoch

/-- Local summaries must never inherit a whole-table index or composite distribution. -/
private def localRows (sp : StatsProvider) (p : Pred) : FragmentProfile → Nat
  | .node t children =>
    if complete children t.rowCount t.provenance.epoch then
      (children.map fun child => localRows sp p child).sum
    else
      let localStats : StatsProvider := {
        profiles := fun _ => some t
        support := sp.support
        defaultSelectivityBp := sp.defaultSelectivityBp }
      (localStats.baseFilterInterval t.name p).estimate

def StatsProvider.filtered (sp : StatsProvider) (input : PlanStats) (p : Pred)
    (fallback : Nat) : Nat := Id.run do
  let some (name, q) := sourcePredicate input p | return fallback
  if let some bp := sp.support.selectivityBp? q then return input.rows * bp / 10000
  let fallback := sp.base.kept q input.rows
  let total := sp.rows name
  if total == 0 then return fallback
  let parts := sp.fragments name
  let profile := sp.profiles name
  let epoch := (profile.map (·.provenance.epoch)).getD 0
  let feedback := (sp.feedback.lookup? name q).isSome
  if !feedback && complete parts total epoch then
    return (parts.map (localRows sp q)).sum * input.rows / total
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
        return mcvEqEstimate d v * input.rows / max 1 d.rowCount
    | _ => pure ()
  let iv := current.filterInterval name q
  return iv.estimate * input.rows / total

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
