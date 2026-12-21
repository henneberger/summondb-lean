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
  let originNdv : Option Nat := do
    let (name,c) ← input.origin i
    let n ← (s.columns name c).distinct
    let nulls := (sp.profiles name).any fun t => (t.columns c).nullCount > 0
    return n + if includeNull && nulls then 1 else 0
  match input.colNdvs.lookup i, originNdv with
  | some cNdv, some oNdv => return min input.rows (min cNdv oNdv)
  | some cNdv, none => return min input.rows cNdv
  | none, some oNdv => return min input.rows oNdv
  | none, none => none

/-- Estimate the number of distinct values for a grouping/projected expression.
    For `.call .year e _`, uses date-range bounds `(upper - lower) / 365 + 1` when
    available, or at most `10` when unknown, capped by `input.rows`. -/
def StatsProvider.exprNdv (sp : StatsProvider) (s : Stats) (input : PlanStats)
    (e : Expr) (includeNull : Bool := true) : Option Nat :=
  match e with
  | .lit _ => some (min 1 input.rows)
  | .col i => sp.ndv s input i includeNull
  | .abs x => sp.exprNdv s input x includeNull
  | .add a b | .mul a b =>
    match a, b with
    | .lit _, b => sp.exprNdv s input b includeNull
    | a, .lit _ => sp.exprNdv s input a includeNull
    | a, b => do
      let na ← sp.exprNdv s input a includeNull
      let nb ← sp.exprNdv s input b includeNull
      return min input.rows (na * nb)
  | .call .year arg _ =>
    if input.rows == 0 then some 0
    else
      let rangeBound : Option Nat :=
        match arg with
        | .lit _ => some 1
        | .col i =>
          if (input.bindings.lookup i).isSome then some 1
          else
            (input.origin i).bind fun (name, c) =>
              let cs := s.columns name c
              match cs.lower, cs.upper with
              | some lo, some hi =>
                if hi < lo then some 1
                else
                  let diff := hi - lo
                  let days := diff.num.toNat / diff.den
                  some (days / 365 + 1)
              | _, _ => none
        | _ => none
      let bound := rangeBound.getD 10
      let bound := match sp.exprNdv s input arg includeNull with
        | some d => min d bound
        | none => bound
      some (min input.rows bound)
  | .call .isTrue _ _ | .call .equals _ _ | .call .like _ _
  | .call .startsWith _ _ | .call .inArray _ _
  | .call .boolOr _ _ | .call .boolAnd _ _ | .call .boolNot _ _ =>
    some (min input.rows (if includeNull then 3 else 2))
  | .call (.parameter _ _) _ _ => some (min 1 input.rows)
  | .call (.cast _) a _ | .call (.affine ..) a _ | .call (.slice ..) a _
  | .call .charLength a _ | .call (.dateBucket _) a _
  | .call (.mapChars _) a _ | .call (.field ..) a _ =>
    sp.exprNdv s input a includeNull
  | .call .subtract a b | .call .divide a b | .call (.decimalAdd _) a b =>
    match a, b with
    | .lit _, b => sp.exprNdv s input b includeNull
    | a, .lit _ => sp.exprNdv s input a includeNull
    | a, b => do
      let na ← sp.exprNdv s input a includeNull
      let nb ← sp.exprNdv s input b includeNull
      return min input.rows (na * nb)
  | .call .. => none
termination_by sizeOf e

def StatsProvider.groupRows (sp : StatsProvider) (s : Stats) (input : PlanStats)
    (spec : Grouping) : Nat :=
  ((spec.sets.getD [List.range spec.keys.length]).map fun ks =>
    if ks.isEmpty then 1 else
    let keys := (ks.filterMap (spec.keys[·]?)).eraseDups
    let cols := keys.filterMap fun | .col i => some i | _ => none
    let allCols := keys.all fun | .lit _ | .col _ => true | _ => false
    let counts := keys.map fun e => (sp.exprNdv s input e true).getD input.rows
    let cd := if allCols && cols.length > 1 && input.bindings.isEmpty then
      sp.freshComposite input cols else none
    min input.rows (groupByInterval input.rows cd counts).estimate).sum

/-- Upper bound for equi-semi-join output cardinality. Never exceeds `lRows`,
    and scales `lRows` by `min 1 (rRows / max 1 leftKeyNdv)` when `rRows` is small. -/
def semiUpperBound (lRows rRows leftKeyNdv : Nat) : Nat :=
  if lRows == 0 || rRows == 0 then 0
  else
    let ndvL := max 1 leftKeyNdv
    let scaled := if rRows < ndvL then max 1 ((lRows * rRows) / ndvL) else lRows
    let multBound :=
      if rRows < lRows then rRows * max 1 (lRows / ndvL) else lRows
    min lRows (min scaled multBound)

theorem semiUpperBound_le (lRows rRows leftKeyNdv : Nat) :
    semiUpperBound lRows rRows leftKeyNdv ≤ lRows := by
  unfold semiUpperBound
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- Anti-join floor: when both inputs are non-empty and coverage is not proven,
    clamp to at least `max 1 (lRows / 4)` so cost estimation never collapses to `0`. -/
def antiFloor (lRows rRows est : Nat) : Nat :=
  if lRows > 0 && rRows > 0 then max (max 1 (lRows / 4)) est else est

theorem antiFloor_pos {lRows rRows est : Nat} (hl : 0 < lRows) (hr : 0 < rRows) :
    0 < antiFloor lRows rRows est := by
  unfold antiFloor
  have h : (lRows > 0 && rRows > 0) = true := by simp [hl, hr]
  rw [h]
  simp only [↓reduceIte]
  omega

theorem antiFloor_le {lRows rRows est : Nat} (hest : est ≤ lRows) :
    antiFloor lRows rRows est ≤ lRows := by
  unfold antiFloor
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · exact hest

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

/-- Clamp an inner-join row estimate using the proven unique-key upper bounds:
    - If either input is empty, the join is empty (`0`).
    - If the right key is unique (`rRows ≤ 1` or `rightNdv ≥ rRows`), `|L ⋈ R| ≤ lRows`.
    - If the left key is unique (`lRows ≤ 1` or `leftNdv ≥ lRows`), `|L ⋈ R| ≤ rRows`. -/
def uniqueKeyClamp (lRows rRows : Nat) (leftNdv? rightNdv? : Option Nat) (est : Nat) : Nat :=
  if lRows == 0 || rRows == 0 then 0
  else
    let rightUnique := rRows ≤ 1 || rightNdv?.any (· ≥ rRows)
    let leftUnique := lRows ≤ 1 || leftNdv?.any (· ≥ lRows)
    let est := if rightUnique then min est lRows else est
    if leftUnique then min est rRows else est

theorem uniqueKeyClamp_le (lRows rRows : Nat) (leftNdv? rightNdv? : Option Nat) (est : Nat) :
    uniqueKeyClamp lRows rRows leftNdv? rightNdv? est ≤ est := by
  unfold uniqueKeyClamp
  split
  · exact Nat.zero_le _
  · dsimp only
    split <;> split <;> omega

theorem uniqueKeyClamp_le_left {lRows rRows : Nat} {leftNdv? rightNdv? : Option Nat} {est : Nat}
    (h : rRows ≤ 1 ∨ ∃ n, rightNdv? = some n ∧ n ≥ rRows) :
    uniqueKeyClamp lRows rRows leftNdv? rightNdv? est ≤ lRows := by
  unfold uniqueKeyClamp
  split
  · exact Nat.zero_le _
  · dsimp only
    have hru : (rRows ≤ 1 || rightNdv?.any (· ≥ rRows)) = true := by
      rcases h with hr1 | ⟨n, rfl, hn⟩
      · simp [hr1]
      · simp [hn]
    rw [hru]
    simp only [↓reduceIte]
    split <;> omega

theorem uniqueKeyClamp_le_right {lRows rRows : Nat} {leftNdv? rightNdv? : Option Nat} {est : Nat}
    (h : lRows ≤ 1 ∨ ∃ n, leftNdv? = some n ∧ n ≥ lRows) :
    uniqueKeyClamp lRows rRows leftNdv? rightNdv? est ≤ rRows := by
  unfold uniqueKeyClamp
  split
  · exact Nat.zero_le _
  · dsimp only
    have hlu : (lRows ≤ 1 || leftNdv?.any (· ≥ lRows)) = true := by
      rcases h with hl1 | ⟨n, rfl, hn⟩
      · simp [hl1]
      · simp [hn]
    rw [hlu]
    simp only [↓reduceIte]
    split <;> omega

/-- Prefer observed joint distinct counts. Marginal counts give only a
    ceiling on combinations, bounded by the number of input rows. -/
private def StatsProvider.keyNdv (sp : StatsProvider) (s : Stats) (input : PlanStats)
    (cols : List Nat) : Option Nat := do
  let cols := cols.eraseDups
  let counts := cols.mapM fun i => sp.ndv s input i false
  if cols.length < 2 then return (← counts).prod
  let joint := (sp.freshComposite input cols).map (·.ndv)
  guard (joint.isSome || counts.isSome)
  return min input.rows (min (joint.getD input.rows) ((counts.map List.prod).getD input.rows))

/-- Exact key frequencies account for duplicate fanout and unmatched keys separately.
    After a restriction the scaled inner product is only a cost estimate. -/
private def StatsProvider.keyRows (sp : StatsProvider) (s : Stats) (l r : PlanStats)
    (k : JoinKind) (keys : List (Nat × Nat)) : Option Nat := do
  let lc := keys.map Prod.fst
  let rc := keys.map Prod.snd
  let pairs := l.rows * r.rows
  let leftNdv? := sp.keyNdv s l lc
  let rightNdv? := sp.keyNdv s r rc
  if let [(i,j)] := keys then
    if let some v := l.bindings.lookup i then
      let hits := sp.keyHits r j v
      let n := uniqueKeyClamp l.rows r.rows leftNdv? rightNdv? (l.rows * hits)
      let est := joinOutput k l.rows r.rows n l.rows hits
      let provenCover :=
        match r.bindings.lookup j with
        | some bound => v == bound && v != .null && r.rows > 0
        | none => false
      return match k with
        | .anti => if provenCover then est else antiFloor l.rows r.rows est
        | _ => est
    if let some v := r.bindings.lookup j then
      let hits := sp.keyHits l i v
      let n := uniqueKeyClamp l.rows r.rows leftNdv? rightNdv? (hits * r.rows)
      let est := joinOutput k l.rows r.rows n hits r.rows
      let provenCover :=
        match l.bindings.lookup i with
        | some bound => v == bound && v != .null && r.rows > 0
        | none => false
      return match k with
        | .anti => if provenCover then est else antiFloor l.rows r.rows est
        | _ => est
  if let some a := sp.keyStats l lc then
    if let some b := sp.keyStats r rc then
      let base := a.rowCount * b.rowCount
      if base > 0 then
        let effLeftNdv? := leftNdv?.orElse fun () => some a.ndv
        let effRightNdv? := rightNdv?.orElse fun () => some b.ndv
        let est0 := (a.equiJoinInterval b).estimate
        let rawN :=
          if est0 == 0 || pairs == 0 then 0
          else min pairs (max 1 (est0 * pairs / base))
        let n := uniqueKeyClamp l.rows r.rows effLeftNdv? effRightNdv? rawN
        if a.provenance.isExactFresh && b.provenance.isExactFresh &&
            a.rowCount == l.rows && b.rowCount == r.rows then
          return joinOutput k l.rows r.rows n (freqSemiCount a.frequencies b.frequencies)
            (freqSemiCount b.frequencies a.frequencies)
        let est := joinOutput k l.rows r.rows n n n
        return match k with
          | .semi => min est (semiUpperBound l.rows r.rows (effLeftNdv?.getD a.ndv))
          | .anti => antiFloor l.rows r.rows est
          | _ => est
  match leftNdv?, rightNdv? with
  | some leftNdv, some rightNdv =>
    let denom :=
      if keys.length ≥ 2 && l.rows ≤ leftNdv && r.rows ≤ rightNdv then
        let maxSingle := (lc.filterMap fun i => sp.ndv s l i false).foldl max 1
        let maxSingle := (rc.filterMap fun i => sp.ndv s r i false).foldl max maxSingle
        max maxSingle (min l.rows r.rows)
      else
        max (min l.rows leftNdv) (min r.rows rightNdv)
    let rawN := if pairs == 0 || denom == 0 then 0 else max 1 (pairs / denom)
    let n := uniqueKeyClamp l.rows r.rows (some leftNdv) (some rightNdv) rawN
    let hitL := min n (semiUpperBound l.rows r.rows leftNdv)
    let est := joinOutput k l.rows r.rows n hitL n
    return match k with
      | .semi => min est (semiUpperBound l.rows r.rows leftNdv)
      | .anti => antiFloor l.rows r.rows est
      | _ => est
  | some leftNdv, none =>
    match k with
    | .semi => return semiUpperBound l.rows r.rows leftNdv
    | .anti =>
      let hitL := semiUpperBound l.rows r.rows leftNdv
      return antiFloor l.rows r.rows (l.rows - min l.rows hitL)
    | _ =>
      if l.rows == 0 || r.rows == 0 then
        return joinOutput k l.rows r.rows 0 0 0
      else if r.rows ≤ 1 || l.rows ≤ 1 || leftNdv ≥ l.rows then
        let denom := min l.rows leftNdv
        let rawN := if denom == 0 then 0 else max 1 (pairs / denom)
        let n := uniqueKeyClamp l.rows r.rows (some leftNdv) none rawN
        let hitL := min n (semiUpperBound l.rows r.rows leftNdv)
        return joinOutput k l.rows r.rows n hitL n
      else none
  | none, some rightNdv =>
    if l.rows == 0 || r.rows == 0 then
      return joinOutput k l.rows r.rows 0 0 0
    else if l.rows ≤ 1 || r.rows ≤ 1 || rightNdv ≥ r.rows then
      let denom := min r.rows rightNdv
      let rawN := if denom == 0 then 0 else max 1 (pairs / denom)
      let n := uniqueKeyClamp l.rows r.rows none (some rightNdv) rawN
      let est := joinOutput k l.rows r.rows n n n
      return match k with
        | .anti => antiFloor l.rows r.rows est
        | _ => est
    else none
  | none, none =>
    if l.rows == 0 || r.rows == 0 then
      return joinOutput k l.rows r.rows 0 0 0
    else if r.rows ≤ 1 || l.rows ≤ 1 then
      let rawN := min pairs (max 1 (s.kept (.eq (.col 0) (.col 1)) pairs))
      let n := uniqueKeyClamp l.rows r.rows none none rawN
      let est := joinOutput k l.rows r.rows n n n
      return match k with
        | .anti => antiFloor l.rows r.rows est
        | _ => est
    else none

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
  let restrict := fun rows =>
    if rows == 0 then 0
    else match columnRows cols n rows with
      | some c => c
      | none =>
        match n with
        | .const true => rows
        | .const false | .unknown => 0
        | _ => min rows (max 1 (s.kept n rows))
  let est := joinOutput k l.rows r.rows (restrict pairs)
    (restrict (min pairs l.rows)) (restrict (min pairs r.rows))
  return match k with
    | .semi =>
      match sp.keyNdv s l (keys.map Prod.fst) with
      | some ndv => min est (semiUpperBound l.rows r.rows ndv)
      | none => min est l.rows
    | .anti => antiFloor l.rows r.rows est
    | _ => est

end SummonDB.Statistics
