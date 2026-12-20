import SummonDB.Physical.Join

namespace SummonDB.Physical

/-!
## Multi-Kind Physical Equi-Joins, Runtime Domain Filters, and Memoized Probes

Extends `HashIndex` and `EquiIndex` beyond inner joins to:
- Semi-joins (`JoinKind.semi`)
- Anti-joins (`JoinKind.anti`) with exact 3VL NULL-key retention
- Left outer joins (`JoinKind.left w`) with exact NULL-padding and outer order preservation
- Runtime key-domain pre-filtering (`EquiIndex.domainFilter`) for inner and semi joins
- Memoized probe caching (`memoProbeInnerWithMetrics`, `memoProbeAntiWithMetrics`)
- Unified `selectEquiJoin` / `execEquiJoin` with verified fallback for all `JoinKind`s
-/

namespace HashIndex

variable {κ : Type} [BEq κ] [Hashable κ]

/-- Check whether outer row `a` has at least one matching build row in `idx`. -/
def probeSemiRow (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (a : Row) : Bool :=
  match leftKey? a with
  | none => false
  | some k =>
    let bucket := idx.lookup k
    if residual == .const true then
      !bucket.isEmpty
    else
      bucket.any fun b => test residual (a ++ b)

theorem probeSemiRow_eq (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (a : Row) :
    idx.probeSemiRow leftKey? residual a =
      match leftKey? a with
      | none => false
      | some k => !((idx.lookup k).filter fun b => test residual (a ++ b)).isEmpty := by
  unfold probeSemiRow
  cases leftKey? a with
  | none => rfl
  | some k =>
    dsimp only
    split
    · rename_i h
      have hr : residual = .const true := eq_of_beq h
      subst hr
      simp [test, Pred.eval, Truth.accept]
      rw [List.filter_eq_self.mpr fun _ _ => rfl]
    · cases hb : idx.lookup k with
      | nil => simp
      | cons b bs =>
        cases h : (b :: bs).any (fun x => test residual (a ++ x))
        · have hall : ∀ x ∈ b :: bs, test residual (a ++ x) = false := by
            intro x hx
            by_contra hne
            have ht : test residual (a ++ x) = true := by
              cases hv : test residual (a ++ x)
              · exact absurd hv hne
              · rfl
            have hany : (b :: bs).any (fun x => test residual (a ++ x)) = true :=
              List.any_eq_true.mpr ⟨x, hx, ht⟩
            simp [h] at hany
          have hnil : (b :: bs).filter (fun x => test residual (a ++ x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; simp [hall x hx]
          simp [hnil]
        · obtain ⟨x, hx, htx⟩ := List.any_eq_true.mp h
          have hmem : x ∈ (b :: bs).filter (fun x => test residual (a ++ x)) :=
            List.mem_filter.mpr ⟨hx, htx⟩
          have hne : (b :: bs).filter (fun x => test residual (a ++ x)) ≠ [] :=
            List.ne_nil_of_mem hmem
          cases hf : (b :: bs).filter (fun x => test residual (a ++ x)) with
          | nil => exact absurd hf hne
          | cons _ _ => rfl

/-- Probe an outer table for a semi-join, preserving exact outer order and multiplicity. -/
def probeSemi (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (left : Table) : Table :=
  left.filter (idx.probeSemiRow leftKey? residual)

/-- Probe an outer table for an anti-join, preserving exact outer order and NULL-key rows. -/
def probeAnti (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (left : Table) : Table :=
  left.filter fun a => !idx.probeSemiRow leftKey? residual a

/-- Probe a single outer row for a left outer join with right-side width `rightWidth`. -/
def probeLeftRow (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (rightWidth : Nat) (a : Row) : Table :=
  let hits := idx.probeRow leftKey? residual a
  if hits.isEmpty then [a ++ List.replicate rightWidth .null] else hits

/-- Probe an outer table for a left outer join, preserving exact outer order. -/
def probeLeft (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (rightWidth : Nat) (left : Table) : Table :=
  left.flatMap (idx.probeLeftRow leftKey? residual rightWidth)

private theorem probeSemiRow_eq_filter_nonempty
    (idx : HashIndex κ) (leftKey? rightKey? : Row → Option κ)
    (residual p : Pred) (right : Table) (a : Row)
    (hIdx : idx.Matches rightKey? right)
    (hPred : ∀ b ∈ right,
      test p (a ++ b) =
        match leftKey? a with
        | none => false
        | some k => (rightKey? b == some k) && test residual (a ++ b)) :
    idx.probeSemiRow leftKey? residual a = !(right.filter fun b => test p (a ++ b)).isEmpty := by
  rw [probeSemiRow_eq]
  cases hk : leftKey? a with
  | none =>
    have hnil : right.filter (fun b => test p (a ++ b)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb
      have hp := hPred b hb
      rw [hk] at hp
      simp [hp]
    simp [hnil]
  | some k =>
    dsimp only
    rw [hIdx k, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro b hb
    have hp := hPred b hb
    rw [hk] at hp
    rw [hp, Bool.and_comm]

theorem probeSemi_eq_joinRows
    (idx : HashIndex κ) (leftKey? rightKey? : Row → Option κ)
    (residual p : Pred) (left right : Table)
    (hIdx : idx.Matches rightKey? right)
    (hPred : ∀ a ∈ left, ∀ b ∈ right,
      test p (a ++ b) =
        match leftKey? a with
        | none => false
        | some k => (rightKey? b == some k) && test residual (a ++ b)) :
    idx.probeSemi leftKey? residual left = joinRows .semi p left right := by
  unfold probeSemi joinRows limitRows
  apply List.filter_congr
  intro a ha
  exact probeSemiRow_eq_filter_nonempty idx leftKey? rightKey? residual p right a hIdx (hPred a ha)

theorem probeAnti_eq_joinRows
    (idx : HashIndex κ) (leftKey? rightKey? : Row → Option κ)
    (residual p : Pred) (left right : Table)
    (hIdx : idx.Matches rightKey? right)
    (hPred : ∀ a ∈ left, ∀ b ∈ right,
      test p (a ++ b) =
        match leftKey? a with
        | none => false
        | some k => (rightKey? b == some k) && test residual (a ++ b)) :
    idx.probeAnti leftKey? residual left = joinRows .anti p left right := by
  unfold probeAnti joinRows limitRows
  apply List.filter_congr
  intro a ha
  rw [probeSemiRow_eq_filter_nonempty idx leftKey? rightKey? residual p right a hIdx (hPred a ha)]
  simp

private theorem probeRow_eq_map_filter
    (idx : HashIndex κ) (leftKey? rightKey? : Row → Option κ)
    (residual p : Pred) (right : Table) (a : Row)
    (hIdx : idx.Matches rightKey? right)
    (hPred : ∀ b ∈ right,
      test p (a ++ b) =
        match leftKey? a with
        | none => false
        | some k => (rightKey? b == some k) && test residual (a ++ b)) :
    idx.probeRow leftKey? residual a =
      (right.filter fun b => test p (a ++ b)).map (a ++ ·) := by
  rw [probeRow_eq]
  cases hk : leftKey? a with
  | none =>
    have hnil : right.filter (fun b => test p (a ++ b)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb
      have hp := hPred b hb
      rw [hk] at hp
      simp [hp]
    simp [hnil]
  | some k =>
    dsimp only
    rw [hIdx k, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro b hb
    have hp := hPred b hb
    rw [hk] at hp
    rw [hp, Bool.and_comm]

theorem probeLeft_eq_joinRows
    (idx : HashIndex κ) (leftKey? rightKey? : Row → Option κ)
    (residual p : Pred) (rightWidth : Nat) (left right : Table)
    (hIdx : idx.Matches rightKey? right)
    (hPred : ∀ a ∈ left, ∀ b ∈ right,
      test p (a ++ b) =
        match leftKey? a with
        | none => false
        | some k => (rightKey? b == some k) && test residual (a ++ b)) :
    idx.probeLeft leftKey? residual rightWidth left =
      joinRows (.left rightWidth) p left right := by
  unfold probeLeft joinRows limitRows
  apply ListCompat.flatMap_congr
  intro a ha
  unfold probeLeftRow SummonDB.extend
  rw [probeRow_eq_map_filter idx leftKey? rightKey? residual p right a hIdx (hPred a ha)]
  cases h : right.filter (fun b => test p (a ++ b)) <;> simp [h]

end HashIndex

namespace EquiIndex

/-- Probe a prebuilt `EquiIndex` for an equi semi-join. -/
def probeSemi (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) : Table :=
  idx.index.probeSemi (extractKey? spec.leftCols) spec.residual left

/-- Probe a prebuilt `EquiIndex` for an equi anti-join. -/
def probeAnti (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) : Table :=
  idx.index.probeAnti (extractKey? spec.leftCols) spec.residual left

/-- Probe a prebuilt `EquiIndex` for an equi left outer join. -/
def probeLeft (idx : EquiIndex) (spec : EquiJoinSpec) (rightWidth : Nat) (left : Table) : Table :=
  idx.index.probeLeft (extractKey? spec.leftCols) spec.residual rightWidth left

theorem probeSemi_eq_joinRows (idx : EquiIndex) (spec : EquiJoinSpec) (left right : Table)
    (hCols : idx.cols = spec.rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    idx.probeSemi spec left = joinRows .semi spec.toPred left right := by
  apply HashIndex.probeSemi_eq_joinRows idx.index
    (extractKey? spec.leftCols) (extractKey? spec.rightCols) spec.residual spec.toPred left right
  · exact hCols ▸ hIdx
  · intro a ha b _
    rw [EquiJoinSpec.test_toPred]
    unfold EquiJoinSpec.keysPred EquiJoinSpec.leftCols EquiJoinSpec.rightCols
    rw [test_keysPred_eq spec.leftWidth spec.keys a b (hWidth a ha) hBounds]
    cases extractKey? (spec.keys.map EquiKey.leftCol) a <;> simp

theorem probeAnti_eq_joinRows (idx : EquiIndex) (spec : EquiJoinSpec) (left right : Table)
    (hCols : idx.cols = spec.rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    idx.probeAnti spec left = joinRows .anti spec.toPred left right := by
  apply HashIndex.probeAnti_eq_joinRows idx.index
    (extractKey? spec.leftCols) (extractKey? spec.rightCols) spec.residual spec.toPred left right
  · exact hCols ▸ hIdx
  · intro a ha b _
    rw [EquiJoinSpec.test_toPred]
    unfold EquiJoinSpec.keysPred EquiJoinSpec.leftCols EquiJoinSpec.rightCols
    rw [test_keysPred_eq spec.leftWidth spec.keys a b (hWidth a ha) hBounds]
    cases extractKey? (spec.keys.map EquiKey.leftCol) a <;> simp

theorem probeLeft_eq_joinRows (idx : EquiIndex) (spec : EquiJoinSpec) (rightWidth : Nat)
    (left right : Table)
    (hCols : idx.cols = spec.rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    idx.probeLeft spec rightWidth left = joinRows (.left rightWidth) spec.toPred left right := by
  apply HashIndex.probeLeft_eq_joinRows idx.index
    (extractKey? spec.leftCols) (extractKey? spec.rightCols) spec.residual spec.toPred
    rightWidth left right
  · exact hCols ▸ hIdx
  · intro a ha b _
    rw [EquiJoinSpec.test_toPred]
    unfold EquiJoinSpec.keysPred EquiJoinSpec.leftCols EquiJoinSpec.rightCols
    rw [test_keysPred_eq spec.leftWidth spec.keys a b (hWidth a ha) hBounds]
    cases extractKey? (spec.keys.map EquiKey.leftCol) a <;> simp

theorem probeSemi_extract_eq_joinRows (idx : EquiIndex) (leftWidth : Nat) (p : Pred)
    (left right : Table)
    (hCols : idx.cols = (extractEquiSpec leftWidth p).rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    idx.probeSemi (extractEquiSpec leftWidth p) left = joinRows .semi p left right := by
  rw [probeSemi_eq_joinRows idx (extractEquiSpec leftWidth p) left right hCols hIdx hWidth
        (extractEquiSpec_bounds leftWidth p)]
  unfold joinRows limitRows
  apply List.filter_congr; intro a _
  congr 2; apply List.filter_congr; intro b _
  exact extractEquiSpec_test leftWidth p (a ++ b)

theorem probeAnti_extract_eq_joinRows (idx : EquiIndex) (leftWidth : Nat) (p : Pred)
    (left right : Table)
    (hCols : idx.cols = (extractEquiSpec leftWidth p).rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    idx.probeAnti (extractEquiSpec leftWidth p) left = joinRows .anti p left right := by
  rw [probeAnti_eq_joinRows idx (extractEquiSpec leftWidth p) left right hCols hIdx hWidth
        (extractEquiSpec_bounds leftWidth p)]
  unfold joinRows limitRows
  apply List.filter_congr; intro a _
  congr 1; apply List.filter_congr; intro b _
  exact extractEquiSpec_test leftWidth p (a ++ b)

theorem probeLeft_extract_eq_joinRows (idx : EquiIndex) (leftWidth rightWidth : Nat) (p : Pred)
    (left right : Table)
    (hCols : idx.cols = (extractEquiSpec leftWidth p).rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    idx.probeLeft (extractEquiSpec leftWidth p) rightWidth left =
      joinRows (.left rightWidth) p left right := by
  rw [probeLeft_eq_joinRows idx (extractEquiSpec leftWidth p) rightWidth left right hCols hIdx
        hWidth (extractEquiSpec_bounds leftWidth p)]
  unfold joinRows limitRows
  apply ListCompat.flatMap_congr; intro a _
  congr 1; apply List.filter_congr; intro b _
  exact extractEquiSpec_test leftWidth p (a ++ b)

/-! ### Runtime Key-Domain Pre-Filter (`phys.runtime-filter`, `phys.bloom-autoindex`) -/

/-- Exact membership check against the non-NULL key set of a build-side `EquiIndex`. -/
def containsKey (idx : EquiIndex) (key : List Cell) : Bool :=
  !(idx.lookup key).isEmpty

/-- Pre-filter outer rows by build-side key-domain membership (sideways information passing).
    Sound for inner and semi equi-joins; UNSOUND for left outer and anti joins. -/
def domainFilter (idx : EquiIndex) (leftCols : List Nat) (left : Table) : Table :=
  left.filter fun a =>
    match extractKey? leftCols a with
    | none => false
    | some k => idx.containsKey k

theorem domainFilter_inner_eq (idx : EquiIndex) (leftWidth : Nat) (p : Pred)
    (left right : Table)
    (hCols : idx.cols = (extractEquiSpec leftWidth p).rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    joinRows .inner p (idx.domainFilter (extractEquiSpec leftWidth p).leftCols left) right =
      joinRows .inner p left right := by
  let spec := extractEquiSpec leftWidth p
  have hSubWidth : ∀ a ∈ idx.domainFilter spec.leftCols left, a.length = leftWidth :=
    fun a ha => hWidth a (List.mem_filter.mp ha).1
  rw [← idx.probeInner_extract_eq_joinRows leftWidth p _ right hCols hIdx hSubWidth,
      ← idx.probeInner_extract_eq_joinRows leftWidth p left right hCols hIdx hWidth]
  unfold probeInner HashIndex.probeInner domainFilter
  clear hWidth hSubWidth hCols hIdx
  induction left with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases hk : extractKey? (extractEquiSpec leftWidth p).leftCols a with
    | none =>
      simp only [spec, hk, Bool.false_eq_true, ↓reduceIte, HashIndex.probeRow, List.nil_append]
      exact ih
    | some k =>
      dsimp only
      have hck : idx.containsKey k = !(idx.index.lookup k).isEmpty := rfl
      rw [hck]
      cases hb : idx.index.lookup k with
      | nil =>
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          HashIndex.probeRow, hk, hb, HashIndex.probeBucket, List.filter_nil, List.map_nil,
          ite_self, List.nil_append]
        exact ih
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.flatMap_cons]
        rw [ih]

theorem domainFilter_semi_eq (idx : EquiIndex) (leftWidth : Nat) (p : Pred)
    (left right : Table)
    (hCols : idx.cols = (extractEquiSpec leftWidth p).rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    joinRows .semi p (idx.domainFilter (extractEquiSpec leftWidth p).leftCols left) right =
      joinRows .semi p left right := by
  let spec := extractEquiSpec leftWidth p
  have hSubWidth : ∀ a ∈ idx.domainFilter spec.leftCols left, a.length = leftWidth :=
    fun a ha => hWidth a (List.mem_filter.mp ha).1
  rw [← idx.probeSemi_extract_eq_joinRows leftWidth p _ right hCols hIdx hSubWidth,
      ← idx.probeSemi_extract_eq_joinRows leftWidth p left right hCols hIdx hWidth]
  unfold probeSemi HashIndex.probeSemi domainFilter
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  unfold HashIndex.probeSemiRow containsKey lookup HashIndex.lookup
  cases hk : extractKey? spec.leftCols a with
  | none => simp
  | some k =>
    dsimp only
    cases hb : idx.index.buckets.getD k [] with
    | nil => simp
    | cons b bs => simp

/-! ### Memoized Inner-Side Lookup Cache (`phys.memoize`, `phys.memoize-antijoin`) -/

/-- Runtime counters for memoized probe execution. -/
structure MemoProbeMetrics where
  probeRowsScanned : Nat := 0
  nullKeysSkipped : Nat := 0
  cacheHits : Nat := 0
  cacheMisses : Nat := 0
  rowsEmitted : Nat := 0
  deriving Repr, DecidableEq

/-- Memoized inner probe caching `idx.lookup k` across repeated outer keys. -/
def memoProbeInnerWithMetrics (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) :
    Table × MemoProbeMetrics :=
  let rec go (cache : Std.HashMap (List Cell) Table) (acc : Table) (m : MemoProbeMetrics) :
      Table → Table × MemoProbeMetrics
    | [] => (acc.reverse, m)
    | a :: as =>
      match extractKey? spec.leftCols a with
      | none =>
        go cache acc
          { m with probeRowsScanned := m.probeRowsScanned + 1,
                   nullKeysSkipped := m.nullKeysSkipped + 1 } as
      | some k =>
        let (bucket, cache', hit) :=
          match cache.get? k with
          | some b => (b, cache, true)
          | none =>
            let b := idx.lookup k
            (b, cache.insert k b, false)
        let out := HashIndex.probeBucket spec.residual a bucket
        let m' : MemoProbeMetrics := {
          probeRowsScanned := m.probeRowsScanned + 1
          nullKeysSkipped := m.nullKeysSkipped
          cacheHits := m.cacheHits + if hit then 1 else 0
          cacheMisses := m.cacheMisses + if hit then 0 else 1
          rowsEmitted := m.rowsEmitted + out.length
        }
        go cache' (out.reverse ++ acc) m' as
  go ∅ [] {} left

private theorem memoProbeInner_go_fst (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) (cache : Std.HashMap (List Cell) Table) (acc : Table) (m : MemoProbeMetrics)
    (hCache : ∀ k b, cache.get? k = some b → b = idx.lookup k) :
    (memoProbeInnerWithMetrics.go idx spec cache acc m left).1 =
      acc.reverse ++ idx.probeInner spec left := by
  induction left generalizing cache acc m with
  | nil => simp [memoProbeInnerWithMetrics.go, probeInner, HashIndex.probeInner]
  | cons a as ih =>
    simp only [memoProbeInnerWithMetrics.go, probeInner, HashIndex.probeInner, List.flatMap_cons]
    cases hk : extractKey? spec.leftCols a with
    | none =>
      simp only [HashIndex.probeRow, hk, List.nil_append]
      exact ih cache acc _ hCache
    | some k =>
      dsimp only
      cases hget : cache.get? k with
      | some b =>
        have hb : b = idx.lookup k := hCache k b hget
        subst hb
        rw [ih cache ((HashIndex.probeBucket spec.residual a (idx.lookup k)).reverse ++ acc) _ hCache]
        simp [probeInner, HashIndex.probeInner, HashIndex.probeRow, hk, EquiIndex.lookup,
          List.append_assoc]
      | none =>
        have hCache' : ∀ k' b', (cache.insert k (idx.lookup k)).get? k' = some b' →
            b' = idx.lookup k' := by
          intro k' b' h'
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h'
          by_cases heq : k = k'
          · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h'
            exact h'.symm
          · have hne : (k == k') = false := beq_false_of_ne heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at h'
            exact hCache k' b' (by simpa [Std.HashMap.get?_eq_getElem?] using h')
        rw [ih (cache.insert k (idx.lookup k))
              ((HashIndex.probeBucket spec.residual a (idx.lookup k)).reverse ++ acc) _ hCache']
        simp [probeInner, HashIndex.probeInner, HashIndex.probeRow, hk, EquiIndex.lookup,
          List.append_assoc]

theorem memoProbeInnerWithMetrics_fst (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) :
    (idx.memoProbeInnerWithMetrics spec left).1 = idx.probeInner spec left := by
  unfold memoProbeInnerWithMetrics
  have h := memoProbeInner_go_fst idx spec left ∅ [] {} (fun _ _ h => by simp at h)
  simpa using h

/-- Memoized anti-join probe caching key-match existence across repeated outer keys
    when there is no residual predicate (`phys.memoize-antijoin`). -/
def memoProbeAntiWithMetrics (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) :
    Table × MemoProbeMetrics :=
  let rec go (cache : Std.HashMap (List Cell) Bool) (acc : Table) (m : MemoProbeMetrics) :
      Table → Table × MemoProbeMetrics
    | [] => (acc.reverse, m)
    | a :: as =>
      match extractKey? spec.leftCols a with
      | none =>
        go cache (a :: acc)
          { m with probeRowsScanned := m.probeRowsScanned + 1,
                   nullKeysSkipped := m.nullKeysSkipped + 1,
                   rowsEmitted := m.rowsEmitted + 1 } as
      | some k =>
        if spec.residual == .const true then
          let (matched, cache', hit) :=
            match cache.get? k with
            | some v => (v, cache, true)
            | none =>
              let v := !(idx.lookup k).isEmpty
              (v, cache.insert k v, false)
          let out := if matched then [] else [a]
          let m' : MemoProbeMetrics := {
            probeRowsScanned := m.probeRowsScanned + 1
            nullKeysSkipped := m.nullKeysSkipped
            cacheHits := m.cacheHits + if hit then 1 else 0
            cacheMisses := m.cacheMisses + if hit then 0 else 1
            rowsEmitted := m.rowsEmitted + out.length
          }
          go cache' (out.reverse ++ acc) m' as
        else
          let matched := (idx.lookup k).any fun b => test spec.residual (a ++ b)
          let out := if matched then [] else [a]
          let m' : MemoProbeMetrics := {
            probeRowsScanned := m.probeRowsScanned + 1
            nullKeysSkipped := m.nullKeysSkipped
            cacheHits := m.cacheHits
            cacheMisses := m.cacheMisses + 1
            rowsEmitted := m.rowsEmitted + out.length
          }
          go cache (out.reverse ++ acc) m' as
  go ∅ [] {} left

private theorem memoProbeAnti_go_fst (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) (cache : Std.HashMap (List Cell) Bool) (acc : Table) (m : MemoProbeMetrics)
    (hCache : ∀ k v, cache.get? k = some v → v = !(idx.lookup k).isEmpty) :
    (memoProbeAntiWithMetrics.go idx spec cache acc m left).1 =
      acc.reverse ++ idx.probeAnti spec left := by
  induction left generalizing cache acc m with
  | nil => simp [memoProbeAntiWithMetrics.go, probeAnti, HashIndex.probeAnti]
  | cons a as ih =>
    have hCons : idx.probeAnti spec (a :: as) =
        (if !idx.index.probeSemiRow (extractKey? spec.leftCols) spec.residual a then [a] else []) ++
          idx.probeAnti spec as := by
      unfold probeAnti HashIndex.probeAnti
      rw [List.filter_cons]
      split <;> rfl
    rw [hCons]
    simp only [memoProbeAntiWithMetrics.go]
    cases hk : extractKey? spec.leftCols a with
    | none =>
      rw [ih cache (a :: acc) _ hCache]
      simp [HashIndex.probeSemiRow, hk, List.append_assoc]
    | some k =>
      dsimp only
      split
      · rename_i hres
        have hrow : idx.index.probeSemiRow (extractKey? spec.leftCols) spec.residual a =
            !(idx.lookup k).isEmpty := by
          simp [HashIndex.probeSemiRow, hk, hres, EquiIndex.lookup]
        cases hget : cache.get? k with
        | some v =>
          have hv : v = !(idx.lookup k).isEmpty := hCache k v hget
          subst hv
          rw [ih cache _ _ hCache, hrow]
          cases (idx.lookup k).isEmpty <;> simp [List.append_assoc]
        | none =>
          have hCache' : ∀ k' v', (cache.insert k (!(idx.lookup k).isEmpty)).get? k' = some v' →
              v' = !(idx.lookup k').isEmpty := by
            intro k' v' h'
            simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h'
            by_cases heq : k = k'
            · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h'
              exact h'.symm
            · have hne : (k == k') = false := beq_false_of_ne heq
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at h'
              exact hCache k' v' (by simpa [Std.HashMap.get?_eq_getElem?] using h')
          rw [ih (cache.insert k (!(idx.lookup k).isEmpty)) _ _ hCache', hrow]
          cases (idx.lookup k).isEmpty <;> simp [List.append_assoc]
      · rename_i hres
        have hresF : (spec.residual == .const true) = false := by
          cases h : (spec.residual == .const true) <;> simp_all
        have hrow : idx.index.probeSemiRow (extractKey? spec.leftCols) spec.residual a =
            (idx.lookup k).any (fun b => test spec.residual (a ++ b)) := by
          simp [HashIndex.probeSemiRow, hk, hresF, EquiIndex.lookup]
        rw [ih cache _ _ hCache, hrow]
        cases (idx.lookup k).any (fun b => test spec.residual (a ++ b)) <;>
          simp [List.append_assoc]

theorem memoProbeAntiWithMetrics_fst (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) :
    (idx.memoProbeAntiWithMetrics spec left).1 = idx.probeAnti spec left := by
  unfold memoProbeAntiWithMetrics
  have h := memoProbeAnti_go_fst idx spec left ∅ [] {} (fun _ _ h => by simp at h)
  simpa using h

end EquiIndex

/-- Build a hash index on `right` and probe it for a semi-join. -/
def indexedEquiSemiJoin (spec : EquiJoinSpec) (left right : Table) : Table :=
  (EquiIndex.build spec.rightCols right).probeSemi spec left

/-- Build a hash index on `right` and probe it for an anti-join. -/
def indexedEquiAntiJoin (spec : EquiJoinSpec) (left right : Table) : Table :=
  (EquiIndex.build spec.rightCols right).probeAnti spec left

/-- Build a hash index on `right` and probe it for a left outer join. -/
def indexedEquiLeftJoin (spec : EquiJoinSpec) (rightWidth : Nat) (left right : Table) : Table :=
  (EquiIndex.build spec.rightCols right).probeLeft spec rightWidth left

theorem indexedEquiSemiJoin_extract_eq_joinRows (leftWidth : Nat) (p : Pred)
    (left right : Table) (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    indexedEquiSemiJoin (extractEquiSpec leftWidth p) left right = joinRows .semi p left right :=
  EquiIndex.probeSemi_extract_eq_joinRows
    (EquiIndex.build (extractEquiSpec leftWidth p).rightCols right) leftWidth p left right
    rfl (EquiIndex.build_matches _ right) hWidth

theorem indexedEquiAntiJoin_extract_eq_joinRows (leftWidth : Nat) (p : Pred)
    (left right : Table) (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    indexedEquiAntiJoin (extractEquiSpec leftWidth p) left right = joinRows .anti p left right :=
  EquiIndex.probeAnti_extract_eq_joinRows
    (EquiIndex.build (extractEquiSpec leftWidth p).rightCols right) leftWidth p left right
    rfl (EquiIndex.build_matches _ right) hWidth

theorem indexedEquiLeftJoin_extract_eq_joinRows (leftWidth rightWidth : Nat) (p : Pred)
    (left right : Table) (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    indexedEquiLeftJoin (extractEquiSpec leftWidth p) rightWidth left right =
      joinRows (.left rightWidth) p left right :=
  EquiIndex.probeLeft_extract_eq_joinRows
    (EquiIndex.build (extractEquiSpec leftWidth p).rightCols right) leftWidth rightWidth p
    left right rfl (EquiIndex.build_matches _ right) hWidth

/-! ### Unified Multi-Kind Join Selection, Costing, and Execution -/

/-- Join kinds supported by hash/index-lookup equi-join execution. -/
def supportsEquiHash : JoinKind → Bool
  | .inner | .semi | .anti | .left _ => true
  | .right _ | .full _ _ => false

/-- Resource model for any `JoinKind` under `PhysicalJoinAlgo`.
    Matches `innerJoinResources` for `.inner` and `Cost.Node.localResources` for `.nestedLoop`. -/
def equiJoinResources (w : Weights) (sz : Cost.RowSizing) (kind : JoinKind)
    (l r : Nat) (p : Pred) (algo : PhysicalJoinAlgo) (out : Nat := 0) : Cost.ResourceVector :=
  if supportsEquiHash kind then
    innerJoinResources w sz l r p algo out
  else
    innerJoinResources w sz l r p .nestedLoop out

theorem equiJoinResources_nestedLoop_eq (s : Stats) (w : Weights) (sz : Cost.RowSizing)
    (kind : JoinKind) (rows : Nat → Nat) (p : Pred) (i j out : Nat) :
    equiJoinResources w sz kind (rows i) (rows j) p .nestedLoop out =
      Cost.Node.localResources s w sz rows out (.join kind p i j) := by
  unfold equiJoinResources innerJoinResources
  split <;> rfl

/-- Select the lowest-cost eligible physical algorithm for any `JoinKind`. -/
def selectEquiJoin (w : Weights := {}) (caps : JoinCapabilities := {})
    (kind : JoinKind) (leftSchema : Schema) (l r : Nat) (p : Pred) : JoinCandidate :=
  if supportsEquiHash kind then
    selectInnerJoin w caps leftSchema l r p
  else
    ⟨.nestedLoop, estimateInnerJoinCost w l r p .nestedLoop caps.prices caps.sizing, 0⟩

theorem selectEquiJoin_le (w : Weights) (caps : JoinCapabilities) (kind : JoinKind)
    (s : Schema) (l r : Nat) (p : Pred) :
    (selectEquiJoin w caps kind s l r p).estimatedCost ≤
      estimateInnerJoinCost w l r p .nestedLoop caps.prices caps.sizing := by
  unfold selectEquiJoin
  split
  · exact selectInnerJoin_le w caps s l r p
  · exact Nat.le_refl _

/-- Execute a physical join of any `JoinKind` with verified fallback to `joinRows`. -/
def execEquiJoin (kind : JoinKind) (algo : PhysicalJoinAlgo)
    (prebuilt : Option EquiIndex := none) (p : Pred) (left right : Table) : Table :=
  match kind with
  | .inner =>
    match algo, prebuilt with
    | .indexLookup spec, some idx =>
      if idx.cols == spec.rightCols && left.all (fun a => a.length == spec.leftWidth) &&
          spec.eligible then
        (idx.memoProbeInnerWithMetrics spec left).1
      else nestedLoopInnerJoin p left right
    | _, _ => execInnerJoin algo prebuilt p left right
  | .semi =>
    match algo with
    | .nestedLoop => joinRows .semi p left right
    | .hashIndex spec =>
      if left.all (fun a => a.length == spec.leftWidth) && spec.eligible then
        indexedEquiSemiJoin spec left right
      else joinRows .semi p left right
    | .indexLookup spec =>
      match prebuilt with
      | some idx =>
        if idx.cols == spec.rightCols && left.all (fun a => a.length == spec.leftWidth) &&
            spec.eligible then
          idx.probeSemi spec (idx.domainFilter spec.leftCols left)
        else joinRows .semi p left right
      | none => joinRows .semi p left right
  | .anti =>
    match algo with
    | .nestedLoop => joinRows .anti p left right
    | .hashIndex spec =>
      if left.all (fun a => a.length == spec.leftWidth) && spec.eligible then
        indexedEquiAntiJoin spec left right
      else joinRows .anti p left right
    | .indexLookup spec =>
      match prebuilt with
      | some idx =>
        if idx.cols == spec.rightCols && left.all (fun a => a.length == spec.leftWidth) &&
            spec.eligible then
          (idx.memoProbeAntiWithMetrics spec left).1
        else joinRows .anti p left right
      | none => joinRows .anti p left right
  | .left w =>
    match algo with
    | .nestedLoop => joinRows (.left w) p left right
    | .hashIndex spec =>
      if left.all (fun a => a.length == spec.leftWidth) && spec.eligible then
        indexedEquiLeftJoin spec w left right
      else joinRows (.left w) p left right
    | .indexLookup spec =>
      match prebuilt with
      | some idx =>
        if idx.cols == spec.rightCols && left.all (fun a => a.length == spec.leftWidth) &&
            spec.eligible then
          idx.probeLeft spec w left
        else joinRows (.left w) p left right
      | none => joinRows (.left w) p left right
  | .right w => joinRows (.right w) p left right
  | .full u v => joinRows (.full u v) p left right

theorem execEquiJoin_correct (kind : JoinKind) (width : Nat) (p : Pred) (left right : Table)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches right)
    (algo : PhysicalJoinAlgo)
    (ha : algo ∈ [.nestedLoop, .hashIndex (extractEquiSpec width p),
      .indexLookup (extractEquiSpec width p)]) :
    execEquiJoin kind algo prebuilt p left right = joinRows kind p left right := by
  cases kind with
  | inner =>
    rw [← execInnerJoin_correct width p left right prebuilt hIdx algo ha]
    cases algo <;> cases prebuilt <;> try rfl
    simp only [execEquiJoin, execInnerJoin, EquiIndex.memoProbeInnerWithMetrics_fst]
  | right w => rfl
  | full u v => rfl
  | semi =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rfl
    · simp only [execEquiJoin]
      split
      · next h =>
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
        exact indexedEquiSemiJoin_extract_eq_joinRows width p left right h.1
      · rfl
    · cases hPre : prebuilt with
      | none => rfl
      | some idx =>
        simp only [execEquiJoin]
        split
        · next h =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          rw [EquiIndex.probeSemi_extract_eq_joinRows idx width p (idx.domainFilter (extractEquiSpec width p).leftCols left) right
            h.1.1 (hIdx idx hPre) (fun a ha => h.1.2 a (List.mem_filter.mp ha).1)]
          exact idx.domainFilter_semi_eq width p left right h.1.1 (hIdx idx hPre) h.1.2
        · rfl
  | anti =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rfl
    · simp only [execEquiJoin]
      split
      · next h =>
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
        exact indexedEquiAntiJoin_extract_eq_joinRows width p left right h.1
      · rfl
    · cases hPre : prebuilt with
      | none => rfl
      | some idx =>
        simp only [execEquiJoin]
        split
        · next h =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          rw [EquiIndex.memoProbeAntiWithMetrics_fst]
          exact EquiIndex.probeAnti_extract_eq_joinRows idx width p left right
            h.1.1 (hIdx idx hPre) h.1.2
        · rfl
  | left w =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rfl
    · simp only [execEquiJoin]
      split
      · next h =>
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
        exact indexedEquiLeftJoin_extract_eq_joinRows width w p left right h.1
      · rfl
    · cases hPre : prebuilt with
      | none => rfl
      | some idx =>
        simp only [execEquiJoin]
        split
        · next h =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          exact EquiIndex.probeLeft_extract_eq_joinRows idx width w p left right
            h.1.1 (hIdx idx hPre) h.1.2
        · rfl

theorem selectEquiJoin_node_exec_eq (db : DB) (get : Nat → Table)
    (w : Weights) (caps : JoinCapabilities) (kind : JoinKind) (leftSchema : Schema)
    (leftRows rightRows : Nat) (p : Pred) (i j : Nat)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches (get j)) :
    execEquiJoin kind (selectEquiJoin w caps kind leftSchema leftRows rightRows p).algo
      prebuilt p (get i) (get j) = (DAG.Node.join kind p i j).exec db get := by
  apply execEquiJoin_correct kind leftSchema.length p (get i) (get j) prebuilt hIdx
  unfold selectEquiJoin
  split
  · exact selectInnerJoin_algo_mem w caps leftSchema leftRows rightRows p
  · simp

end SummonDB.Physical
