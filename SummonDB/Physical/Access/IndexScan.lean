import SummonDB.Physical.Join.EquiIndex
import SummonDB.Cost.Pricing.Weights

namespace SummonDB.Physical

/-!
## Index Scan, Point Lookup, Index Condition Pushdown (ICP), and Composite Literal Probes

Covers:
- `access.index-scan` & `access.icp`: point-equality key extraction (`col c = lit v`, `v ≠ .null`)
  with exact residual predicate (ICP) and exact order-preserving equality against `List.filter (test p)`.
- `access.index-only`: residual-free fast path when all filter conjuncts are satisfied by the index key.
- `access.composite-literal-probes` / `access.seek-scan`: multi-key literal probe with bag-equivalence proof.
- Cost-based `selectAccessPath` with `ResourceWeights` pricing (supporting non-legacy `randIO` vs `seqIO`
  price reversals) and verified fallback on missing or mismatched indexes.
- Instrumented `AccessMetrics` separating index lookups, bucket rows examined, residual checks, and fallback.
-/

/-- A single column-to-literal equality predicate `col = val`. -/
structure PointKey where
  col : Nat
  val : Cell
  deriving Repr, DecidableEq, Hashable

/-- Point-lookup specification extracted from a filter predicate. -/
structure PointLookupSpec where
  keys : List PointKey
  residual : Pred := .const true
  deriving Repr, DecidableEq, Hashable

def PointKey.toPred (k : PointKey) : Pred :=
  .eq (.col k.col) (.lit k.val)

def PointLookupSpec.cols (spec : PointLookupSpec) : List Nat :=
  spec.keys.map PointKey.col

def PointLookupSpec.vals (spec : PointLookupSpec) : List Cell :=
  spec.keys.map PointKey.val

def PointLookupSpec.eligible (spec : PointLookupSpec) : Bool :=
  !spec.keys.isEmpty && spec.keys.all fun k => k.val != .null

def PointLookupSpec.keysPred (spec : PointLookupSpec) : Pred :=
  conjoinPreds (spec.keys.map PointKey.toPred)

def PointLookupSpec.toPred (spec : PointLookupSpec) : Pred :=
  if spec.residual == .const true then spec.keysPred else .and spec.keysPred spec.residual

theorem PointLookupSpec.test_toPred (spec : PointLookupSpec) (r : Row) :
    test spec.toPred r = (test spec.keysPred r && test spec.residual r) := by
  unfold toPred
  split
  · rename_i h
    have hr : spec.residual = .const true := eq_of_beq h
    rw [hr]
    simp [test, Pred.eval, Truth.accept]
  · exact test_and _ _ _

/-- Recognize a non-NULL column-to-literal equality `col c = lit v` or `lit v = col c`. -/
def extractPointPair : Pred → Option PointKey
  | .eq (.col c) (.lit v) => if v == .null then none else some ⟨c, v⟩
  | .eq (.lit v) (.col c) => if v == .null then none else some ⟨c, v⟩
  | _ => none

/-- Split a conjunctive filter predicate into non-NULL point-lookup keys and ICP residual. -/
def extractPointParts : Pred → List PointKey × List Pred
  | .and a b =>
    let (ka, ra) := extractPointParts a
    let (kb, rb) := extractPointParts b
    (ka ++ kb, ra ++ rb)
  | p =>
    match extractPointPair p with
    | some k => ([k], [])
    | none => ([], [p])

/-- Extract a `PointLookupSpec` from an arbitrary filter predicate `p`. -/
def extractPointLookup (p : Pred) : PointLookupSpec :=
  let (keys, residuals) := extractPointParts p
  ⟨keys, conjoinPreds residuals⟩

private theorem extractPointPair_sound (p : Pred) (k : PointKey)
    (h : extractPointPair p = some k) :
    k.val ≠ .null ∧ ∀ r : Row, test k.toPred r = test p r := by
  cases p with
  | eq e1 e2 =>
    cases e1 with
    | col c =>
      cases e2 with
      | lit v =>
        unfold extractPointPair at h
        dsimp only at h
        split at h
        · contradiction
        · rename_i hnn
          injection h with hk; subst hk
          refine ⟨fun hv => hnn (beq_iff_eq.mpr hv), fun r => rfl⟩
      | _ => simp [extractPointPair] at h
    | lit v =>
      cases e2 with
      | col c =>
        unfold extractPointPair at h
        dsimp only at h
        split at h
        · contradiction
        · rename_i hnn
          injection h with hk; subst hk
          refine ⟨fun hv => hnn (beq_iff_eq.mpr hv), fun r => ?_⟩
          exact test_eq_comm (.col c) (.lit v) r
      | _ => simp [extractPointPair] at h
    | _ => simp [extractPointPair] at h
  | _ => simp [extractPointPair] at h

private theorem extractPointParts_sound (p : Pred) :
    (∀ k ∈ (extractPointParts p).1, k.val ≠ .null) ∧
    (∀ r : Row,
      (test (conjoinPreds ((extractPointParts p).1.map PointKey.toPred)) r &&
        test (conjoinPreds (extractPointParts p).2) r) = test p r) := by
  induction p with
  | and a b iha ihb =>
    rcases iha with ⟨haN, haT⟩
    rcases ihb with ⟨hbN, hbT⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      simp only [extractPointParts, List.mem_append] at hk
      exact hk.elim (haN k) (hbN k)
    · intro r
      simp only [extractPointParts, List.map_append, test_conjoinPreds_append, test_and]
      rw [← haT r, ← hbT r]
      cases test (conjoinPreds ((extractPointParts a).1.map PointKey.toPred)) r <;>
        cases test (conjoinPreds (extractPointParts a).2) r <;>
        cases test (conjoinPreds ((extractPointParts b).1.map PointKey.toPred)) r <;>
        cases test (conjoinPreds (extractPointParts b).2) r <;>
        rfl
  | _ =>
    unfold extractPointParts
    cases hp : extractPointPair _ with
    | none =>
      refine ⟨by simp, fun r => ?_⟩
      simp [conjoinPreds, test, Pred.eval, Truth.accept]
    | some k =>
      rcases extractPointPair_sound _ k hp with ⟨hnn, htest⟩
      refine ⟨?_, fun r => ?_⟩
      · intro k' hk'
        simp only [List.mem_singleton] at hk'
        exact hk' ▸ hnn
      · simp only [conjoinPreds, List.map_singleton, htest r]
        simp [test, Pred.eval, Truth.accept]

theorem extractPointLookup_nonNull (p : Pred) :
    ∀ k ∈ (extractPointLookup p).keys, k.val ≠ .null :=
  (extractPointParts_sound p).1

theorem extractPointLookup_test (p : Pred) (r : Row) :
    test (extractPointLookup p).toPred r = test p r := by
  rw [PointLookupSpec.test_toPred]
  exact (extractPointParts_sound p).2 r

private theorem extractKey?_cons_point (c : Nat) (cs : List Nat) (r : Row) :
    extractKey? (c :: cs) r =
      if Row.atCol r c = .null then none
      else (extractKey? cs r).map (Row.atCol r c :: ·) := by
  unfold extractKey?
  simp only [List.mapM_cons]
  split
  · rfl
  · simp only [bind, Option.bind, Option.map]
    cases List.mapM (fun c => if Row.atCol r c = .null then none else some (Row.atCol r c)) cs <;>
      rfl

theorem test_pointKeysPred_eq (keys : List PointKey) (r : Row)
    (hNonNull : ∀ k ∈ keys, k.val ≠ .null) :
    test (conjoinPreds (keys.map PointKey.toPred)) r =
      (extractKey? (keys.map PointKey.col) r == some (keys.map PointKey.val)) := by
  induction keys with
  | nil =>
    simp [conjoinPreds, extractKey?, test, Pred.eval, Truth.accept]
  | cons k ks ih =>
    have hknn : k.val ≠ .null := hNonNull k List.mem_cons_self
    have hks : ∀ k' ∈ ks, k'.val ≠ .null :=
      fun k' hk' => hNonNull k' (List.mem_cons_of_mem k hk')
    simp only [List.map_cons, test_conjoinPreds_cons]
    rw [ih hks, extractKey?_cons_point]
    have hkTest : test k.toPred r = decide (Row.atCol r k.col = k.val) := by
      simp only [PointKey.toPred, test, Pred.eval, Expr.eval, Cell.sqlEq]
      by_cases hr : Row.atCol r k.col = .null
      · simp [hr, Ne.symm hknn, Truth.accept]
      · simp [hr, hknn, Truth.accept]
    rw [hkTest]
    by_cases hr : Row.atCol r k.col = .null
    · simp [hr, Ne.symm hknn]
    · simp only [hr, ↓reduceIte]
      cases htail : extractKey? (ks.map PointKey.col) r with
      | none => simp
      | some vs =>
        by_cases hv : Row.atCol r k.col = k.val
        · by_cases hts : vs = ks.map PointKey.val
          · simp [hv, hts]
          · simp [hv, hts]
        · simp [hv]

/-! ### Index Point Scan & ICP Execution -/

/-- Execute a point lookup against an `EquiIndex`, applying the ICP residual predicate
    only when it is not trivially `.const true`. -/
def EquiIndex.pointScan (idx : EquiIndex) (spec : PointLookupSpec) : Table :=
  let bucket := idx.lookup spec.vals
  if spec.residual == .const true then bucket else bucket.filter (test spec.residual)

theorem EquiIndex.pointScan_eq_filter (idx : EquiIndex) (spec : PointLookupSpec) (t : Table)
    (hCols : idx.cols = spec.cols)
    (hIdx : idx.Matches t)
    (hNonNull : ∀ k ∈ spec.keys, k.val ≠ .null) :
    idx.pointScan spec = t.filter (test spec.toPred) := by
  unfold pointScan
  have hLookup : idx.lookup spec.vals =
      t.filter fun r => extractKey? spec.cols r == some spec.vals := by
    have h := hIdx spec.vals
    rw [hCols] at h
    exact h
  have hKeys : ∀ r, test spec.keysPred r = (extractKey? spec.cols r == some spec.vals) :=
    fun r => test_pointKeysPred_eq spec.keys r hNonNull
  split
  · rename_i hres
    have hr : spec.residual = .const true := eq_of_beq hres
    rw [hLookup]
    apply List.filter_congr
    intro r _
    rw [PointLookupSpec.test_toPred, hr, hKeys r]
    simp [test, Pred.eval, Truth.accept]
  · rw [hLookup, List.filter_filter]
    apply List.filter_congr
    intro r _
    rw [PointLookupSpec.test_toPred, hKeys r, Bool.and_comm]

theorem EquiIndex.pointScan_extract_eq_filter (idx : EquiIndex) (p : Pred) (t : Table)
    (hCols : idx.cols = (extractPointLookup p).cols)
    (hIdx : idx.Matches t) :
    idx.pointScan (extractPointLookup p) = t.filter (test p) := by
  rw [idx.pointScan_eq_filter (extractPointLookup p) t hCols hIdx (extractPointLookup_nonNull p)]
  apply List.filter_congr
  intro r _
  exact extractPointLookup_test p r

/-! ### Composite Literal Multi-Probe (`access.composite-literal-probes`, `access.seek-scan`) -/

/-- Deduplicate a list of composite literal keys. -/
def dedupKeys : List (List Cell) → List (List Cell)
  | [] => []
  | k :: ks =>
    let rest := dedupKeys ks
    if rest.contains k then rest else k :: rest

private theorem dedupKeys_mem (k : List Cell) :
    ∀ ks : List (List Cell), k ∈ dedupKeys ks ↔ k ∈ ks
  | [] => by simp [dedupKeys]
  | a :: as => by
    simp only [dedupKeys, List.mem_cons]
    split
    · next hc =>
      have ha : a ∈ dedupKeys as := List.elem_iff.mp (by simpa [List.contains_eq_mem] using hc)
      rw [dedupKeys_mem k as]
      have ha' : a ∈ as := (dedupKeys_mem a as).mp ha
      constructor
      · intro h; exact .inr h
      · rintro (rfl | h); exact ha'; exact h
    · rw [List.mem_cons, dedupKeys_mem k as]

private theorem dedupKeys_nodup : ∀ ks : List (List Cell), (dedupKeys ks).Nodup
  | [] => List.nodup_nil
  | a :: as => by
    simp only [dedupKeys]
    split
    · exact dedupKeys_nodup as
    · next hnot =>
      rw [List.nodup_cons]
      refine ⟨?_, dedupKeys_nodup as⟩
      intro hmem
      exact hnot (by simpa [List.contains_eq_mem] using hmem)

/-- Probe a list of distinct composite literal keys against an `EquiIndex` with residual filter. -/
def EquiIndex.multiProbe (idx : EquiIndex) (keys : List (List Cell)) (residual : Pred) : Table :=
  let rows := (dedupKeys keys).flatMap idx.lookup
  if residual == .const true then rows else rows.filter (test residual)

private theorem flatMap_filter_disjoint_perm
    (f : Row → Option (List Cell)) (t : Table) :
    ∀ ks : List (List Cell), ks.Nodup →
      (ks.flatMap fun k => t.filter fun r => f r == some k).Perm
        (t.filter fun r => match f r with | none => false | some v => ks.contains v)
  | [], _ => by
    have hnil : t.filter (fun r => match f r with | none => false | some _ => false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r _; cases f r <;> simp
    simp [hnil]
  | k :: ks, hnd => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_tl⟩
    rw [List.flatMap_cons]
    have ih := flatMap_filter_disjoint_perm f t ks hnd_tl
    refine (List.Perm.append_left _ ih).trans ?_
    clear ih
    induction t with
    | nil => simp
    | cons r rs ihr =>
      simp only [List.filter_cons]
      cases hfr : f r with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnone : (none == some k) = false := rfl
        simpa [hnone] using ihr
      | some v =>
        by_cases hvk : v = k
        · subst hvk
          have hnot : ks.contains v = false := by
            cases hc : ks.contains v
            · rfl
            · exact absurd (List.elem_iff.mp (by simpa [List.contains_eq_mem] using hc)) hnotmem
          simp only [beq_self_eq_true, ↓reduceIte, hnot, List.contains_cons, Bool.true_or,
            Bool.false_eq_true, List.cons_append]
          exact List.Perm.cons r ihr
        · have hne : (some v == some k) = false := by simp [hvk]
          have hne' : (v == k) = false := beq_false_of_ne hvk
          have hck : (k :: ks).contains v = ks.contains v := by
            simp [List.contains_cons, hvk]
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hck]
          by_cases hc : ks.contains v = true
          · simp only [hc, ↓reduceIte]
            exact List.perm_middle.trans (List.Perm.cons r ihr)
          · simp only [hc, ↓reduceIte]
            exact ihr

theorem EquiIndex.multiProbe_perm (idx : EquiIndex) (keys : List (List Cell))
    (residual : Pred) (t : Table) (hIdx : idx.Matches t) :
    (idx.multiProbe keys residual).Perm
      (t.filter fun r =>
        (match extractKey? idx.cols r with
         | none => false
         | some v => (dedupKeys keys).contains v) && test residual r) := by
  unfold multiProbe
  have hflat : ((dedupKeys keys).flatMap idx.lookup).Perm
      (t.filter fun r => match extractKey? idx.cols r with
        | none => false | some v => (dedupKeys keys).contains v) := by
    have hcongr : (dedupKeys keys).flatMap idx.lookup =
        (dedupKeys keys).flatMap (fun k => t.filter fun r => extractKey? idx.cols r == some k) := by
      apply List.flatMap_congr
      intro k _
      exact hIdx k
    rw [hcongr]
    exact flatMap_filter_disjoint_perm (extractKey? idx.cols) t (dedupKeys keys) (dedupKeys_nodup keys)
  split
  · rename_i hres
    have hr : residual = .const true := eq_of_beq hres
    refine hflat.trans ?_
    rw [show (t.filter fun r =>
        (match extractKey? idx.cols r with | none => false | some v => (dedupKeys keys).contains v) &&
        test residual r) =
      (t.filter fun r =>
        match extractKey? idx.cols r with | none => false | some v => (dedupKeys keys).contains v) by
      apply List.filter_congr; intro r _; simp [hr, test, Pred.eval, Truth.accept]]
  · have hf := hflat.filter (test residual)
    rw [List.filter_filter] at hf
    refine hf.trans ?_
    rw [show (t.filter fun r =>
        (match extractKey? idx.cols r with | none => false | some v => (dedupKeys keys).contains v) &&
        test residual r) =
      (t.filter fun r =>
        test residual r &&
        match extractKey? idx.cols r with | none => false | some v => (dedupKeys keys).contains v) by
      apply List.filter_congr; intro r _; exact Bool.and_comm _ _]

/-! ### Access Path Cost Model, Selection, and Verified Fallback -/

/-- Physical access path choices for a filter over an indexed source. -/
inductive AccessPath where
  | fullScan
  | pointLookup (spec : PointLookupSpec)
  deriving Repr, DecidableEq, Hashable

/-- Storage and pricing capabilities for access-path selection. -/
structure AccessCapabilities where
  prices : Cost.ResourceWeights := .legacy
  rowBytes : Nat := 64
  pageBytes : Nat := 4096
  /-- Whether a verified index is available on the given column list. -/
  hasIndex : List Nat → Bool := fun _ => false

/-- Selected access path candidate with modeled price. -/
structure AccessCandidate where
  path : AccessPath
  estimatedCost : Nat
  deriving Repr, DecidableEq

/-- Modeled resource vector for executing a filter via `AccessPath`. -/
def accessResources (w : Weights) (rowBytes pageBytes : Nat) (inputRows outRows : Nat)
    (p : Pred) (path : AccessPath) : Cost.ResourceVector :=
  match path with
  | .fullScan =>
    let work := inputRows * p.work * w.scalar
    let b := (inputRows + outRows) * rowBytes
    let seq := Cost.ceilDiv (inputRows * rowBytes) (max 1 pageBytes)
    { work := work
      seqIO := seq
      bytes := b
      peakMemory := if inputRows = 0 then 0 else rowBytes
      latency := work + seq }
  | .pointLookup spec =>
    let resWork := if spec.residual == .const true then 0 else outRows * spec.residual.work * w.scalar
    let work := spec.keys.length * w.scalar + resWork
    let b := outRows * rowBytes
    let rnd := 1 + Cost.ceilDiv b (max 1 pageBytes)
    { work := work
      randIO := rnd
      bytes := b
      peakMemory := if outRows = 0 then 0 else rowBytes
      latency := work + rnd }

def estimateAccessCost (w : Weights) (inputRows outRows : Nat) (p : Pred) (path : AccessPath)
    (prices : Cost.ResourceWeights := .legacy) (rowBytes : Nat := 64) (pageBytes : Nat := 4096) : Nat :=
  prices.price (accessResources w rowBytes pageBytes inputRows outRows p path)

/-- Cost-based access-path selector with verified fallback to `fullScan`. -/
def selectAccessPath (w : Weights := {}) (caps : AccessCapabilities := {})
    (inputRows outRows : Nat) (p : Pred) : AccessCandidate :=
  let spec := extractPointLookup p
  let scanCost := estimateAccessCost w inputRows outRows p .fullScan caps.prices caps.rowBytes caps.pageBytes
  let baseline : AccessCandidate := ⟨.fullScan, scanCost⟩
  if spec.eligible && caps.hasIndex spec.cols then
    let idxCost := estimateAccessCost w inputRows outRows p (.pointLookup spec)
      caps.prices caps.rowBytes caps.pageBytes
    if idxCost < scanCost then ⟨.pointLookup spec, idxCost⟩ else baseline
  else baseline

theorem selectAccessPath_optimal (w : Weights) (caps : AccessCapabilities)
    (inputRows outRows : Nat) (p : Pred) :
    let spec := extractPointLookup p
    let best := (selectAccessPath w caps inputRows outRows p).estimatedCost
    let score := fun path =>
      estimateAccessCost w inputRows outRows p path caps.prices caps.rowBytes caps.pageBytes
    best ≤ score .fullScan ∧
    (spec.eligible && caps.hasIndex spec.cols → best ≤ score (.pointLookup spec)) := by
  unfold selectAccessPath
  dsimp only
  split_ifs <;> dsimp only <;> constructor <;> (try intro _) <;> (try omega)
  all_goals exact absurd ‹_› ‹_›

/-- Execute a filter node using `AccessPath` with verified fallback when the index is
    absent or has mismatched columns. -/
def execFilterWithIndex (path : AccessPath) (prebuilt : Option EquiIndex)
    (p : Pred) (t : Table) : Table :=
  match path with
  | .fullScan => t.filter (test p)
  | .pointLookup spec =>
    match prebuilt with
    | some idx =>
      if idx.cols == spec.cols && spec.eligible then
        idx.pointScan spec
      else
        t.filter (test p)
    | none => t.filter (test p)

theorem execFilterWithIndex_correct (p : Pred) (t : Table) (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches t)
    (path : AccessPath)
    (hp : path ∈ [.fullScan, .pointLookup (extractPointLookup p)]) :
    execFilterWithIndex path prebuilt p t = t.filter (test p) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rfl
  · cases hPre : prebuilt with
    | none => rfl
    | some idx =>
      simp only [execFilterWithIndex]
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact idx.pointScan_extract_eq_filter p t h.1 (hIdx idx hPre)
      · rfl

theorem selectAccessPath_node_exec_eq (db : DB) (get : Nat → Table)
    (w : Weights) (caps : AccessCapabilities) (inputRows outRows : Nat)
    (p : Pred) (i : Nat) (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches (get i)) :
    execFilterWithIndex (selectAccessPath w caps inputRows outRows p).path prebuilt p (get i) =
      (DAG.Node.filter p i).exec db get := by
  apply execFilterWithIndex_correct p (get i) prebuilt hIdx
  unfold selectAccessPath
  dsimp only
  split_ifs <;> simp

/-! ### Instrumented Access Metrics -/

/-- Exact runtime operation counters for filter / index-scan execution. -/
structure AccessMetrics where
  rowsScanned : Nat := 0
  indexLookups : Nat := 0
  bucketRowsExamined : Nat := 0
  residualChecks : Nat := 0
  rowsEmitted : Nat := 0
  usedFallback : Bool := false
  deriving Repr, DecidableEq

/-- Execute `execFilterWithIndex` while recording exact operation counts. -/
def execFilterWithIndexMetrics (path : AccessPath) (prebuilt : Option EquiIndex)
    (p : Pred) (t : Table) : Table × AccessMetrics :=
  match path with
  | .fullScan =>
    let out := t.filter (test p)
    (out, { rowsScanned := t.length, residualChecks := t.length, rowsEmitted := out.length })
  | .pointLookup spec =>
    match prebuilt with
    | some idx =>
      if idx.cols == spec.cols && spec.eligible then
        let bucket := idx.lookup spec.vals
        let out := if spec.residual == .const true then bucket else bucket.filter (test spec.residual)
        let resChecks := if spec.residual == .const true then 0 else bucket.length
        (out, {
          indexLookups := 1
          bucketRowsExamined := bucket.length
          residualChecks := resChecks
          rowsEmitted := out.length
        })
      else
        let out := t.filter (test p)
        (out, { rowsScanned := t.length, residualChecks := t.length,
                rowsEmitted := out.length, usedFallback := true })
    | none =>
      let out := t.filter (test p)
      (out, { rowsScanned := t.length, residualChecks := t.length,
              rowsEmitted := out.length, usedFallback := true })

theorem execFilterWithIndexMetrics_fst (path : AccessPath) (prebuilt : Option EquiIndex)
    (p : Pred) (t : Table) :
    (execFilterWithIndexMetrics path prebuilt p t).1 =
      execFilterWithIndex path prebuilt p t := by
  cases path with
  | fullScan => rfl
  | pointLookup spec =>
    cases prebuilt with
    | none => rfl
    | some idx =>
      unfold execFilterWithIndexMetrics execFilterWithIndex EquiIndex.pointScan
      dsimp only
      split <;> rfl

theorem execFilterWithIndexMetrics_emitted (path : AccessPath) (prebuilt : Option EquiIndex)
    (p : Pred) (t : Table) :
    (execFilterWithIndexMetrics path prebuilt p t).2.rowsEmitted =
      (execFilterWithIndexMetrics path prebuilt p t).1.length := by
  cases path with
  | fullScan => rfl
  | pointLookup spec =>
    cases prebuilt with
    | none => rfl
    | some idx =>
      unfold execFilterWithIndexMetrics
      dsimp only
      split <;> rfl

end SummonDB.Physical
