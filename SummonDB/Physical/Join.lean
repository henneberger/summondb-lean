import Std.Data.HashMap
import SummonDB.IR.Types.Schema
import SummonDB.Semantics.Joins
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Evaluation
import SummonDB.Cost.Resources
import SummonDB.Cost.Operators.Scalar

namespace SummonDB.Physical

/-!
# Physical Join Implementations

Verified physical inner join operators refining `SummonDB.joinRows .inner`.
Preserves exact row sequence, duplicates, NULL semantics and input ordering.
-/

/-- Generic hash-indexed bucket map over a lawful key type. -/
structure HashIndex (κ : Type) [BEq κ] [Hashable κ] where
  buckets : Std.HashMap κ Table

namespace HashIndex

variable {κ : Type} [BEq κ] [Hashable κ]

/-- Insert a row into its key bucket, skipping rows with a `none` (NULL) key. -/
def insertRow (keyOf : Row → Option κ) (m : Std.HashMap κ Table) (r : Row) :
    Std.HashMap κ Table :=
  match keyOf r with
  | none => m
  | some k => m.insert k (r :: m.getD k [])

/-- Build a hash index preserving original input order inside every bucket. -/
def build (keyOf : Row → Option κ) (rows : Table) : HashIndex κ :=
  ⟨rows.reverse.foldl (insertRow keyOf) ∅⟩

/-- Look up the ordered bucket of build rows matching `k`. -/
def lookup (idx : HashIndex κ) (k : κ) : Table :=
  idx.buckets.getD k []

/-- Number of distinct non-NULL key buckets stored in the index. -/
def bucketCount (idx : HashIndex κ) : Nat :=
  idx.buckets.size

/-- Index completeness and exact order invariant against a build table. -/
def Matches (idx : HashIndex κ) (keyOf : Row → Option κ) (rows : Table) : Prop :=
  ∀ k : κ, idx.lookup k = rows.filter fun b => keyOf b == some k

private theorem lawfulHashable_of_lawfulBEq [LawfulBEq κ] : LawfulHashable κ :=
  ⟨fun _ _ h => by rw [eq_of_beq h]⟩

theorem insertRow_getD [LawfulBEq κ] (keyOf : Row → Option κ)
    (m : Std.HashMap κ Table) (r : Row) (k : κ) :
    (insertRow keyOf m r).getD k [] =
      if keyOf r == some k then r :: m.getD k [] else m.getD k [] := by
  haveI : LawfulHashable κ := lawfulHashable_of_lawfulBEq
  unfold insertRow
  cases hk : keyOf r with
  | none => simp
  | some k' =>
    rw [Std.HashMap.getD_insert]
    by_cases h : k' = k
    · subst h; simp
    · have hne : (k' == k) = false := beq_false_of_ne h
      have hne' : (some k' == some k) = false := by simp [h]
      simp [hne, hne']

theorem build_matches [LawfulBEq κ] (keyOf : Row → Option κ) (rows : Table) :
    (build keyOf rows).Matches keyOf rows := by
  intro k
  unfold lookup build
  rw [List.foldl_reverse]
  induction rows with
  | nil =>
    simp
  | cons r rs ih =>
    simp only [List.foldr_cons, List.filter_cons]
    rw [insertRow_getD, ih]

/-- Probe a single outer row against the hash index with an optional residual predicate. -/
def probeRow (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (a : Row) : Table :=
  match leftKey? a with
  | none => []
  | some k =>
    let bucket := idx.lookup k
    if residual == .const true then
      bucket.map (a ++ ·)
    else
      (bucket.filter fun b => test residual (a ++ b)).map (a ++ ·)

theorem probeRow_eq (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (a : Row) :
    idx.probeRow leftKey? residual a =
      match leftKey? a with
      | none => []
      | some k => ((idx.lookup k).filter fun b => test residual (a ++ b)).map (a ++ ·) := by
  unfold probeRow
  cases leftKey? a with
  | none => rfl
  | some k =>
    dsimp only
    split
    · rename_i h
      have hr : residual = .const true := eq_of_beq h
      subst hr
      simp [test, Pred.eval, Truth.accept]
    · rfl

/-- Probe an entire outer table against the hash index. -/
def probeInner (idx : HashIndex κ) (leftKey? : Row → Option κ)
    (residual : Pred) (left : Table) : Table :=
  left.flatMap (idx.probeRow leftKey? residual)

end HashIndex

/-- Exact nested-loop formulation of `joinRows .inner`. -/
def nestedLoopInnerJoin (p : Pred) (left right : Table) : Table :=
  left.flatMap fun a => (right.filter fun b => test p (a ++ b)).map (a ++ ·)

theorem nestedLoopInnerJoin_eq_joinRows (p : Pred) (left right : Table) :
    nestedLoopInnerJoin p left right = joinRows .inner p left right := by
  simp [nestedLoopInnerJoin, joinRows, List.filter_flatMap, List.filter_map, Function.comp_def]

theorem HashIndex.probeInner_eq_joinRows {κ : Type} [BEq κ] [Hashable κ]
    (idx : HashIndex κ) (leftKey? rightKey? : Row → Option κ)
    (residual p : Pred) (left right : Table)
    (hIdx : idx.Matches rightKey? right)
    (hPred : ∀ a ∈ left, ∀ b ∈ right,
      test p (a ++ b) =
        match leftKey? a with
        | none => false
        | some k => (rightKey? b == some k) && test residual (a ++ b)) :
    idx.probeInner leftKey? residual left = joinRows .inner p left right := by
  rw [← nestedLoopInnerJoin_eq_joinRows]
  unfold HashIndex.probeInner nestedLoopInnerJoin
  induction left with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    congr 1
    · rw [HashIndex.probeRow_eq]
      have ha : a ∈ a :: as := List.mem_cons_self
      cases hk : leftKey? a with
      | none =>
        have hnil : right.filter (fun b => test p (a ++ b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have hp := hPred a ha b hb
          rw [hk] at hp
          simp [hp]
        rw [hnil]
        rfl
      | some k =>
        dsimp only
        rw [hIdx k, List.filter_filter]
        congr 1
        apply List.filter_congr
        intro b hb
        have hp := hPred a ha b hb
        rw [hk] at hp
        rw [hp, Bool.and_comm]
    · exact ih (fun x hx b hb => hPred x (List.mem_cons_of_mem a hx) b hb)

/-!
## Equi-Join Key Extraction and Predicate Decomposition
-/

/-- A single column-equality key pair `(leftCol, rightCol)`. -/
structure EquiKey where
  leftCol : Nat
  rightCol : Nat
  deriving Repr, DecidableEq, Hashable

/-- Equi-join specification over a fixed left-row width plus a residual predicate. -/
structure EquiJoinSpec where
  leftWidth : Nat
  keys : List EquiKey
  residual : Pred := .const true
  deriving Repr, DecidableEq, Hashable

def conjoinPreds : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (conjoinPreds ps)

theorem test_conjoinPreds_cons (p : Pred) (ps : List Pred) (r : Row) :
    test (conjoinPreds (p :: ps)) r = (test p r && test (conjoinPreds ps) r) := by
  cases ps with
  | nil => simp [conjoinPreds, test, Pred.eval, Truth.accept]
  | cons q qs => simp [conjoinPreds, test_and]

theorem test_conjoinPreds_append (ps qs : List Pred) (r : Row) :
    test (conjoinPreds (ps ++ qs)) r =
      (test (conjoinPreds ps) r && test (conjoinPreds qs) r) := by
  induction ps with
  | nil => simp [conjoinPreds, test, Pred.eval, Truth.accept]
  | cons p ps ih =>
    simp only [List.cons_append, test_conjoinPreds_cons, ih, Bool.and_assoc]

def EquiKey.toPred (leftWidth : Nat) (k : EquiKey) : Pred :=
  .eq (.col k.leftCol) (.col (leftWidth + k.rightCol))

def EquiJoinSpec.leftCols (spec : EquiJoinSpec) : List Nat :=
  spec.keys.map EquiKey.leftCol

def EquiJoinSpec.rightCols (spec : EquiJoinSpec) : List Nat :=
  spec.keys.map EquiKey.rightCol

def EquiJoinSpec.eligible (spec : EquiJoinSpec) : Bool :=
  !spec.keys.isEmpty && spec.keys.all fun k => k.leftCol < spec.leftWidth

def EquiJoinSpec.keysPred (spec : EquiJoinSpec) : Pred :=
  conjoinPreds (spec.keys.map (EquiKey.toPred spec.leftWidth))

def EquiJoinSpec.toPred (spec : EquiJoinSpec) : Pred :=
  if spec.residual == .const true then spec.keysPred else .and spec.keysPred spec.residual

theorem EquiJoinSpec.test_toPred (spec : EquiJoinSpec) (r : Row) :
    test spec.toPred r = (test spec.keysPred r && test spec.residual r) := by
  unfold toPred
  split
  · rename_i h
    have hr : spec.residual = .const true := eq_of_beq h
    rw [hr]
    simp [test, Pred.eval, Truth.accept]
  · exact test_and _ _ _

/-- Extract a composite non-NULL join key from a row; returns `none` if any key column is `.null`. -/
def extractKey? (cols : List Nat) (r : Row) : Option (List Cell) :=
  cols.mapM fun c =>
    let v := Row.atCol r c
    if v = .null then none else some v

theorem atCol_append_left (a b : Row) {i : Nat} (hi : i < a.length) :
    Row.atCol (a ++ b) i = Row.atCol a i := by
  simp [Row.atCol, List.getElem?_append_left hi]

theorem atCol_append_right (a b : Row) (j : Nat) :
    Row.atCol (a ++ b) (a.length + j) = Row.atCol b j := by
  have hle : a.length ≤ a.length + j := Nat.le_add_right a.length j
  simp [Row.atCol, List.getElem?_append_right hle]

theorem test_eq_comm (x y : Expr) (r : Row) :
    test (.eq x y) r = test (.eq y x) r := by
  simp only [test, Pred.eval, Cell.sqlEq]
  by_cases hx : x.eval r = .null <;> by_cases hy : y.eval r = .null <;> simp [hx, hy, eq_comm]

theorem test_equiKey_toPred (leftWidth : Nat) (k : EquiKey) (a b : Row)
    (ha : a.length = leftWidth) (hBound : k.leftCol < leftWidth) :
    test (k.toPred leftWidth) (a ++ b) =
      let va := Row.atCol a k.leftCol
      let vb := Row.atCol b k.rightCol
      decide (va ≠ .null ∧ vb ≠ .null ∧ va = vb) := by
  have hi : k.leftCol < a.length := ha ▸ hBound
  have h1 : Row.atCol (a ++ b) k.leftCol = Row.atCol a k.leftCol := atCol_append_left a b hi
  have h2 : Row.atCol (a ++ b) (leftWidth + k.rightCol) = Row.atCol b k.rightCol := by
    rw [← ha]; exact atCol_append_right a b k.rightCol
  simp only [EquiKey.toPred, test, Pred.eval, Expr.eval, Cell.sqlEq, h1, h2]
  by_cases hva : Row.atCol a k.leftCol = .null <;>
    by_cases hvb : Row.atCol b k.rightCol = .null <;>
    simp [hva, hvb, Truth.accept]

private theorem extractKey?_cons (c : Nat) (cs : List Nat) (r : Row) :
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

theorem test_keysPred_eq (leftWidth : Nat) (keys : List EquiKey) (a b : Row)
    (ha : a.length = leftWidth) (hBounds : ∀ k ∈ keys, k.leftCol < leftWidth) :
    test (conjoinPreds (keys.map (EquiKey.toPred leftWidth))) (a ++ b) =
      match extractKey? (keys.map EquiKey.leftCol) a with
      | none => false
      | some lk => extractKey? (keys.map EquiKey.rightCol) b == some lk := by
  induction keys with
  | nil =>
    simp [conjoinPreds, extractKey?, test, Pred.eval, Truth.accept]
  | cons k ks ih =>
    have hk : k.leftCol < leftWidth := hBounds k List.mem_cons_self
    have hks : ∀ k' ∈ ks, k'.leftCol < leftWidth :=
      fun k' hk' => hBounds k' (List.mem_cons_of_mem k hk')
    simp only [List.map_cons, test_conjoinPreds_cons]
    rw [test_equiKey_toPred leftWidth k a b ha hk, ih hks,
        extractKey?_cons, extractKey?_cons]
    by_cases hva : Row.atCol a k.leftCol = .null
    · simp [hva]
    · by_cases hvb : Row.atCol b k.rightCol = .null
      · simp [hva, hvb]
        cases extractKey? (ks.map EquiKey.leftCol) a <;> rfl
      · simp only [hva, hvb, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        cases hlk : extractKey? (ks.map EquiKey.leftCol) a with
        | none => simp
        | some lks =>
          cases hrk : extractKey? (ks.map EquiKey.rightCol) b with
          | none => simp
          | some rks =>
            by_cases hv : Row.atCol a k.leftCol = Row.atCol b k.rightCol
            · by_cases htail : rks = lks
              · simp [hv, htail]
              · simp [hv, htail]
            · have hv' : Row.atCol b k.rightCol ≠ Row.atCol a k.leftCol := Ne.symm hv
              simp [hv, hv']

/-- Recognize a cross-side column equality `col i = col j` for a given `leftWidth`. -/
def extractEquiPair (leftWidth : Nat) : Pred → Option EquiKey
  | .eq (.col i) (.col j) =>
    if i < leftWidth && leftWidth ≤ j then
      some ⟨i, j - leftWidth⟩
    else if j < leftWidth && leftWidth ≤ i then
      some ⟨j, i - leftWidth⟩
    else none
  | _ => none

/-- Split a conjunctive predicate into equi-join keys and non-equi residual conjuncts. -/
def extractEquiParts (leftWidth : Nat) : Pred → List EquiKey × List Pred
  | .and a b =>
    let (ka, ra) := extractEquiParts leftWidth a
    let (kb, rb) := extractEquiParts leftWidth b
    (ka ++ kb, ra ++ rb)
  | p =>
    match extractEquiPair leftWidth p with
    | some k => ([k], [])
    | none => ([], [p])

/-- Extract an `EquiJoinSpec` from an arbitrary join predicate `p`. -/
def extractEquiSpec (leftWidth : Nat) (p : Pred) : EquiJoinSpec :=
  let (keys, residuals) := extractEquiParts leftWidth p
  ⟨leftWidth, keys, conjoinPreds residuals⟩

private theorem extractEquiPair_sound (leftWidth : Nat) (p : Pred) (k : EquiKey)
    (h : extractEquiPair leftWidth p = some k) :
    k.leftCol < leftWidth ∧ ∀ r : Row, test (k.toPred leftWidth) r = test p r := by
  cases p with
  | eq e1 e2 =>
    cases e1 with
    | col i =>
      cases e2 with
      | col j =>
        unfold extractEquiPair at h
        dsimp only at h
        split at h
        · rename_i hcond
          have hi : i < leftWidth := (Bool.and_eq_true _ _ ▸ hcond).1 |> of_decide_eq_true
          have hj : leftWidth ≤ j := (Bool.and_eq_true _ _ ▸ hcond).2 |> of_decide_eq_true
          injection h with hk
          subst hk
          refine ⟨hi, fun r => ?_⟩
          simp [EquiKey.toPred, Nat.add_sub_of_le hj]
        · split at h
          · rename_i hcond
            have hj : j < leftWidth := (Bool.and_eq_true _ _ ▸ hcond).1 |> of_decide_eq_true
            have hi : leftWidth ≤ i := (Bool.and_eq_true _ _ ▸ hcond).2 |> of_decide_eq_true
            injection h with hk
            subst hk
            refine ⟨hj, fun r => ?_⟩
            simp [EquiKey.toPred, Nat.add_sub_of_le hi, test_eq_comm]
          · contradiction
      | _ => simp [extractEquiPair] at h
    | _ => simp [extractEquiPair] at h
  | _ => simp [extractEquiPair] at h

private theorem extractEquiParts_sound (leftWidth : Nat) (p : Pred) :
    (∀ k ∈ (extractEquiParts leftWidth p).1, k.leftCol < leftWidth) ∧
    (∀ r : Row,
      (test (conjoinPreds ((extractEquiParts leftWidth p).1.map (EquiKey.toPred leftWidth))) r &&
        test (conjoinPreds (extractEquiParts leftWidth p).2) r) = test p r) := by
  induction p with
  | and a b iha ihb =>
    rcases iha with ⟨haB, haT⟩
    rcases ihb with ⟨hbB, hbT⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      simp only [extractEquiParts, List.mem_append] at hk
      exact hk.elim (haB k) (hbB k)
    · intro r
      simp only [extractEquiParts, List.map_append, test_conjoinPreds_append, test_and]
      rw [← haT r, ← hbT r]
      cases test (conjoinPreds ((extractEquiParts leftWidth a).1.map (EquiKey.toPred leftWidth))) r <;>
        cases test (conjoinPreds (extractEquiParts leftWidth a).2) r <;>
        cases test (conjoinPreds ((extractEquiParts leftWidth b).1.map (EquiKey.toPred leftWidth))) r <;>
        cases test (conjoinPreds (extractEquiParts leftWidth b).2) r <;>
        rfl
  | _ =>
    unfold extractEquiParts
    cases hp : extractEquiPair leftWidth _ with
    | none =>
      refine ⟨by simp, fun r => ?_⟩
      simp [conjoinPreds, test, Pred.eval, Truth.accept]
    | some k =>
      rcases extractEquiPair_sound leftWidth _ k hp with ⟨hBound, hTest⟩
      refine ⟨?_, fun r => ?_⟩
      · intro k' hk'
        simp only [List.mem_singleton] at hk'
        exact hk' ▸ hBound
      · simp only [conjoinPreds, List.map_singleton, hTest r]
        simp [test, Pred.eval, Truth.accept]

theorem extractEquiSpec_bounds (leftWidth : Nat) (p : Pred) :
    ∀ k ∈ (extractEquiSpec leftWidth p).keys, k.leftCol < leftWidth :=
  (extractEquiParts_sound leftWidth p).1

theorem extractEquiSpec_test (leftWidth : Nat) (p : Pred) (r : Row) :
    test (extractEquiSpec leftWidth p).toPred r = test p r := by
  rw [EquiJoinSpec.test_toPred]
  exact (extractEquiParts_sound leftWidth p).2 r

/-!
## Reusable Indexed Equi-Join Operator and Exact Refinement Proofs
-/

/-- Reusable hash index over specific build-side column positions. -/
structure EquiIndex where
  cols : List Nat
  index : HashIndex (List Cell)

namespace EquiIndex

/-- Build an `EquiIndex` on `rightCols` over `right`, preserving bucket order. -/
def build (rightCols : List Nat) (right : Table) : EquiIndex :=
  ⟨rightCols, HashIndex.build (extractKey? rightCols) right⟩

/-- Look up the ordered bucket of build rows for a composite non-NULL key. -/
def lookup (idx : EquiIndex) (key : List Cell) : Table :=
  idx.index.lookup key

/-- Number of distinct non-NULL buckets in the index. -/
def bucketCount (idx : EquiIndex) : Nat :=
  idx.index.bucketCount

/-- Exact correspondence between an `EquiIndex` and a build table `right`. -/
def Matches (idx : EquiIndex) (right : Table) : Prop :=
  idx.index.Matches (extractKey? idx.cols) right

theorem build_matches (rightCols : List Nat) (right : Table) :
    (build rightCols right).Matches right :=
  HashIndex.build_matches (extractKey? rightCols) right

/-- Probe a prebuilt `EquiIndex` for an equi inner join (supports shared build). -/
def probeInner (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) : Table :=
  idx.index.probeInner (extractKey? spec.leftCols) spec.residual left

theorem probeInner_eq_joinRows (idx : EquiIndex) (spec : EquiJoinSpec) (left right : Table)
    (hCols : idx.cols = spec.rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    idx.probeInner spec left = joinRows .inner spec.toPred left right := by
  apply HashIndex.probeInner_eq_joinRows idx.index
    (extractKey? spec.leftCols) (extractKey? spec.rightCols) spec.residual spec.toPred left right
  · exact hCols ▸ hIdx
  · intro a ha b _
    rw [EquiJoinSpec.test_toPred]
    unfold EquiJoinSpec.keysPred EquiJoinSpec.leftCols EquiJoinSpec.rightCols
    rw [test_keysPred_eq spec.leftWidth spec.keys a b (hWidth a ha) hBounds]
    cases extractKey? (spec.keys.map EquiKey.leftCol) a <;> simp

theorem probeInner_extract_eq_joinRows (idx : EquiIndex) (leftWidth : Nat) (p : Pred)
    (left right : Table)
    (hCols : idx.cols = (extractEquiSpec leftWidth p).rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    idx.probeInner (extractEquiSpec leftWidth p) left = joinRows .inner p left right := by
  rw [probeInner_eq_joinRows idx (extractEquiSpec leftWidth p) left right hCols hIdx hWidth
        (extractEquiSpec_bounds leftWidth p)]
  rw [← nestedLoopInnerJoin_eq_joinRows, ← nestedLoopInnerJoin_eq_joinRows]
  unfold nestedLoopInnerJoin
  congr 1; funext a
  congr 1; apply List.filter_congr; intro b _
  exact extractEquiSpec_test leftWidth p (a ++ b)

end EquiIndex

/-- Build a hash index on `right` and probe it with `left` for an equi inner join. -/
def indexedEquiInnerJoin (spec : EquiJoinSpec) (left right : Table) : Table :=
  (EquiIndex.build spec.rightCols right).probeInner spec left

theorem indexedEquiInnerJoin_eq_joinRows (spec : EquiJoinSpec) (left right : Table)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    indexedEquiInnerJoin spec left right = joinRows .inner spec.toPred left right :=
  EquiIndex.probeInner_eq_joinRows (EquiIndex.build spec.rightCols right) spec left right
    rfl (EquiIndex.build_matches spec.rightCols right) hWidth hBounds

theorem indexedEquiInnerJoin_extract_eq_joinRows (leftWidth : Nat) (p : Pred)
    (left right : Table) (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    indexedEquiInnerJoin (extractEquiSpec leftWidth p) left right = joinRows .inner p left right :=
  EquiIndex.probeInner_extract_eq_joinRows
    (EquiIndex.build (extractEquiSpec leftWidth p).rightCols right) leftWidth p left right
    rfl (EquiIndex.build_matches _ right) hWidth

theorem schema_accepts_length (s : Schema) (l : Table) (hAcc : l.all s.accepts = true) :
    ∀ a ∈ l, a.length = s.length := by
  intro a ha
  have h := List.all_eq_true.mp hAcc a ha
  simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.symm

theorem indexedEquiInnerJoin_of_schema (leftSchema : Schema) (p : Pred)
    (left right : Table) (hAcc : left.all leftSchema.accepts = true) :
    indexedEquiInnerJoin (extractEquiSpec leftSchema.length p) left right =
      joinRows .inner p left right :=
  indexedEquiInnerJoin_extract_eq_joinRows leftSchema.length p left right
    (schema_accepts_length leftSchema left hAcc)

theorem node_exec_join_inner_eq (db : DB) (get : Nat → Table) (leftSchema : Schema)
    (p : Pred) (i j : Nat) (hAcc : (get i).all leftSchema.accepts = true) :
    indexedEquiInnerJoin (extractEquiSpec leftSchema.length p) (get i) (get j) =
      (DAG.Node.join .inner p i j).exec db get :=
  indexedEquiInnerJoin_of_schema leftSchema p (get i) (get j) hAcc

/-!
## Operation Counters and Instrumented Execution
-/

/-- Exact runtime operation counts for physical join execution and access measurement. -/
structure JoinMetrics where
  buildRowsScanned : Nat := 0
  buildRowsIndexed : Nat := 0
  buildNullKeysSkipped : Nat := 0
  distinctBuckets : Nat := 0
  probeRowsScanned : Nat := 0
  probeNullKeysSkipped : Nat := 0
  indexLookups : Nat := 0
  bucketRowsExamined : Nat := 0
  residualChecks : Nat := 0
  rowsEmitted : Nat := 0
  deriving Repr, DecidableEq

/-- Build an `EquiIndex` while recording exact build-side metrics. -/
def EquiIndex.buildWithMetrics (rightCols : List Nat) (right : Table) :
    EquiIndex × JoinMetrics :=
  let idx := EquiIndex.build rightCols right
  let indexed := (right.filter fun r => (extractKey? rightCols r).isSome).length
  let metrics : JoinMetrics := {
    buildRowsScanned := right.length
    buildRowsIndexed := indexed
    buildNullKeysSkipped := right.length - indexed
    distinctBuckets := idx.bucketCount
  }
  (idx, metrics)

theorem EquiIndex.buildWithMetrics_fst (rightCols : List Nat) (right : Table) :
    (EquiIndex.buildWithMetrics rightCols right).1 = EquiIndex.build rightCols right := rfl

private def probeRowWithMetrics (idx : EquiIndex) (spec : EquiJoinSpec) (a : Row) :
    Table × JoinMetrics :=
  match extractKey? spec.leftCols a with
  | none =>
    ([], { probeRowsScanned := 1, probeNullKeysSkipped := 1 })
  | some k =>
    let bucket := idx.lookup k
    let out :=
      if spec.residual == .const true then
        bucket.map (a ++ ·)
      else
        (bucket.filter fun b => test spec.residual (a ++ b)).map (a ++ ·)
    let resChecks := if spec.residual == .const true then 0 else bucket.length
    (out, {
      probeRowsScanned := 1
      indexLookups := 1
      bucketRowsExamined := bucket.length
      residualChecks := resChecks
      rowsEmitted := out.length
    })

private theorem probeRowWithMetrics_fst (idx : EquiIndex) (spec : EquiJoinSpec) (a : Row) :
    (probeRowWithMetrics idx spec a).1 =
      idx.index.probeRow (extractKey? spec.leftCols) spec.residual a := by
  unfold probeRowWithMetrics HashIndex.probeRow EquiIndex.lookup
  cases extractKey? spec.leftCols a with
  | none => rfl
  | some k => rfl

def JoinMetrics.add (a b : JoinMetrics) : JoinMetrics where
  buildRowsScanned := a.buildRowsScanned + b.buildRowsScanned
  buildRowsIndexed := a.buildRowsIndexed + b.buildRowsIndexed
  buildNullKeysSkipped := a.buildNullKeysSkipped + b.buildNullKeysSkipped
  distinctBuckets := max a.distinctBuckets b.distinctBuckets
  probeRowsScanned := a.probeRowsScanned + b.probeRowsScanned
  probeNullKeysSkipped := a.probeNullKeysSkipped + b.probeNullKeysSkipped
  indexLookups := a.indexLookups + b.indexLookups
  bucketRowsExamined := a.bucketRowsExamined + b.bucketRowsExamined
  residualChecks := a.residualChecks + b.residualChecks
  rowsEmitted := a.rowsEmitted + b.rowsEmitted

/-- Probe a prebuilt `EquiIndex` while accumulating exact runtime counters. -/
def EquiIndex.probeInnerWithMetrics (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) (base : JoinMetrics := {}) : Table × JoinMetrics :=
  left.foldr (fun a (accRows, accM) =>
    let (rows, m) := probeRowWithMetrics idx spec a
    (rows ++ accRows, m.add accM)) ([], base)

theorem EquiIndex.probeInnerWithMetrics_fst (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) (base : JoinMetrics := {}) :
    (idx.probeInnerWithMetrics spec left base).1 = idx.probeInner spec left := by
  unfold probeInnerWithMetrics probeInner HashIndex.probeInner
  induction left with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, List.flatMap_cons]
    rw [probeRowWithMetrics_fst, ih]

/-- Build and probe an indexed equi inner join while recording exact operation counts. -/
def indexedEquiInnerJoinWithMetrics (spec : EquiJoinSpec) (left right : Table) :
    Table × JoinMetrics :=
  let (idx, buildM) := EquiIndex.buildWithMetrics spec.rightCols right
  idx.probeInnerWithMetrics spec left buildM

theorem indexedEquiInnerJoinWithMetrics_fst (spec : EquiJoinSpec) (left right : Table) :
    (indexedEquiInnerJoinWithMetrics spec left right).1 =
      indexedEquiInnerJoin spec left right := by
  simp only [indexedEquiInnerJoinWithMetrics, indexedEquiInnerJoin,
    EquiIndex.probeInnerWithMetrics_fst, EquiIndex.buildWithMetrics_fst]

theorem indexedEquiInnerJoinWithMetrics_eq_joinRows (spec : EquiJoinSpec) (left right : Table)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    (indexedEquiInnerJoinWithMetrics spec left right).1 =
      joinRows .inner spec.toPred left right := by
  rw [indexedEquiInnerJoinWithMetrics_fst]
  exact indexedEquiInnerJoin_eq_joinRows spec left right hWidth hBounds

/-- Exactness of build-side row accounting in `buildWithMetrics`. -/
theorem EquiIndex.buildWithMetrics_accounting (rightCols : List Nat) (right : Table) :
    let m := (EquiIndex.buildWithMetrics rightCols right).2
    m.buildRowsScanned = right.length ∧
    m.buildRowsIndexed + m.buildNullKeysSkipped = right.length := by
  refine ⟨rfl, Nat.add_sub_of_le (List.length_filter_le _ _)⟩

private theorem probeRowWithMetrics_accounting (idx : EquiIndex) (spec : EquiJoinSpec) (a : Row) :
    let res := probeRowWithMetrics idx spec a
    res.2.buildRowsScanned = 0 ∧
    res.2.buildRowsIndexed = 0 ∧
    res.2.buildNullKeysSkipped = 0 ∧
    res.2.probeRowsScanned = 1 ∧
    res.2.indexLookups + res.2.probeNullKeysSkipped = 1 ∧
    res.2.rowsEmitted = res.1.length := by
  unfold probeRowWithMetrics
  cases extractKey? spec.leftCols a <;> simp

private theorem probeInnerWithMetrics_accounting_aux (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) (base : JoinMetrics) :
    let res := idx.probeInnerWithMetrics spec left base
    res.2.buildRowsScanned = base.buildRowsScanned ∧
    res.2.buildRowsIndexed = base.buildRowsIndexed ∧
    res.2.buildNullKeysSkipped = base.buildNullKeysSkipped ∧
    res.2.probeRowsScanned = left.length + base.probeRowsScanned ∧
    res.2.indexLookups + res.2.probeNullKeysSkipped =
      left.length + (base.indexLookups + base.probeNullKeysSkipped) ∧
    res.2.rowsEmitted = res.1.length + base.rowsEmitted := by
  unfold EquiIndex.probeInnerWithMetrics
  induction left with
  | nil => simp
  | cons a as ih =>
    have hRow := probeRowWithMetrics_accounting idx spec a
    rcases hRow with ⟨r1, r2, r3, r4, r5, r6⟩
    rw [List.foldr_cons]
    generalize List.foldr (fun a x => match x with
      | (accRows, accM) =>
        match probeRowWithMetrics idx spec a with
        | (rows, m) => (rows ++ accRows, m.add accM)) ([], base) as = tail at ih ⊢
    rcases tail with ⟨tailRows, tailM⟩
    dsimp only at ih
    rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [JoinMetrics.add, List.length_append, List.length_cons]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exactness of probe-side row, lookup and emission accounting in `probeInnerWithMetrics`. -/
theorem EquiIndex.probeInnerWithMetrics_accounting (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) :
    let res := idx.probeInnerWithMetrics spec left
    res.2.probeRowsScanned = left.length ∧
    res.2.indexLookups + res.2.probeNullKeysSkipped = left.length ∧
    res.2.rowsEmitted = res.1.length := by
  have h := probeInnerWithMetrics_accounting_aux idx spec left {}
  simp only at h
  rcases h with ⟨_, _, _, h4, h5, h6⟩
  exact ⟨by omega, by omega, by omega⟩

/-- Exactness of combined build+probe row accounting in `indexedEquiInnerJoinWithMetrics`. -/
theorem indexedEquiInnerJoinWithMetrics_accounting (spec : EquiJoinSpec) (left right : Table) :
    let res := indexedEquiInnerJoinWithMetrics spec left right
    res.2.buildRowsScanned = right.length ∧
    res.2.buildRowsIndexed + res.2.buildNullKeysSkipped = right.length ∧
    res.2.probeRowsScanned = left.length ∧
    res.2.indexLookups + res.2.probeNullKeysSkipped = left.length ∧
    res.2.rowsEmitted = res.1.length := by
  have hBuild := EquiIndex.buildWithMetrics_accounting spec.rightCols right
  unfold indexedEquiInnerJoinWithMetrics
  have hProbe := probeInnerWithMetrics_accounting_aux
    (EquiIndex.buildWithMetrics spec.rightCols right).1 spec left
    (EquiIndex.buildWithMetrics spec.rightCols right).2
  have hZero :
      (EquiIndex.buildWithMetrics spec.rightCols right).2.probeRowsScanned = 0 ∧
      (EquiIndex.buildWithMetrics spec.rightCols right).2.indexLookups = 0 ∧
      (EquiIndex.buildWithMetrics spec.rightCols right).2.probeNullKeysSkipped = 0 ∧
      (EquiIndex.buildWithMetrics spec.rightCols right).2.rowsEmitted = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  dsimp only at hBuild hProbe ⊢
  omega

/-!
## Observable Order Preservation
-/

theorem sortKey_compareRows_append_left (key : SortKey) (a₁ a₂ b₁ b₂ : Row)
    (h1 : key.col < a₁.length) (h2 : key.col < a₂.length) :
    key.compareRows (a₁ ++ b₁) (a₂ ++ b₂) = key.compareRows a₁ a₂ := by
  simp only [SortKey.compareRows, atCol_append_left a₁ b₁ h1, atCol_append_left a₂ b₂ h2]

theorem compareRows_append_left (keys : List SortKey) (a₁ a₂ b₁ b₂ : Row)
    (h1 : ∀ k ∈ keys, k.col < a₁.length) (h2 : ∀ k ∈ keys, k.col < a₂.length) :
    compareRows (a₁ ++ b₁) (a₂ ++ b₂) keys = compareRows a₁ a₂ keys := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [compareRows]
    rw [sortKey_compareRows_append_left k a₁ a₂ b₁ b₂
      (h1 k List.mem_cons_self) (h2 k List.mem_cons_self)]
    cases k.compareRows a₁ a₂ <;> simp [ih
      (fun k' hk' => h1 k' (List.mem_cons_of_mem k hk'))
      (fun k' hk' => h2 k' (List.mem_cons_of_mem k hk'))]

private theorem sortKey_compareRows_refl (key : SortKey) (r : Row) :
    key.compareRows r r = .eq := by
  simp [SortKey.compareRows]

theorem compareRows_refl (keys : List SortKey) (r : Row) :
    compareRows r r keys = .eq := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp [compareRows, sortKey_compareRows_refl, ih]

/-- Observable outer order (ascending or descending, any `nullsFirst`) is preserved by
    `indexedEquiInnerJoin` on left-side sort keys. -/
theorem indexedEquiInnerJoin_preserves_outer_order (spec : EquiJoinSpec)
    (keys : List SortKey) (left right : Table)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth)
    (hKeys : ∀ k ∈ keys, k.col < spec.leftWidth)
    (hSorted : left.Pairwise fun a₁ a₂ => compareRows a₁ a₂ keys != .gt) :
    (indexedEquiInnerJoin spec left right).Pairwise
      fun r₁ r₂ => compareRows r₁ r₂ keys != .gt := by
  rw [indexedEquiInnerJoin_eq_joinRows spec left right hWidth hBounds,
      ← nestedLoopInnerJoin_eq_joinRows]
  unfold nestedLoopInnerJoin
  induction left with
  | nil => exact .nil
  | cons a as ih =>
    rw [List.pairwise_cons] at hSorted
    rcases hSorted with ⟨hHead, hTail⟩
    have haLen : a.length = spec.leftWidth := hWidth a List.mem_cons_self
    have hAsLen : ∀ x ∈ as, x.length = spec.leftWidth :=
      fun x hx => hWidth x (List.mem_cons_of_mem a hx)
    simp only [List.flatMap_cons]
    rw [List.pairwise_append]
    refine ⟨?_, ih hAsLen hTail, ?_⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.imp (R := fun _ _ => True)
      · intro b₁ b₂ _
        rw [compareRows_append_left keys a a b₁ b₂
          (fun k hk => haLen ▸ hKeys k hk) (fun k hk => haLen ▸ hKeys k hk),
          compareRows_refl]
        decide
      · exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
    · intro r₁ hr₁ r₂ hr₂
      simp only [List.mem_map, List.mem_filter] at hr₁
      rcases hr₁ with ⟨b₁, _, rfl⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hr₂
      rcases hr₂ with ⟨a₂, ha₂, b₂, _, rfl⟩
      have ha₂Len : a₂.length = spec.leftWidth := hAsLen a₂ ha₂
      rw [compareRows_append_left keys a a₂ b₁ b₂
        (fun k hk => haLen ▸ hKeys k hk) (fun k hk => ha₂Len ▸ hKeys k hk)]
      exact hHead a₂ ha₂

/-!
## Physical Join Algorithm Selection and Legal Fallbacks
-/

/-- Physical implementation choices for inner joins. -/
inductive PhysicalJoinAlgo where
  | nestedLoop
  | hashIndex (spec : EquiJoinSpec)
  | indexLookup (spec : EquiJoinSpec)
  deriving Repr, DecidableEq, Hashable

/-- Runtime/storage capability gates for selecting a physical join algorithm. -/
structure JoinCapabilities where
  /-- Optional upper bound on build-side rows allowed in memory. -/
  maxBuildRows : Option Nat := none
  /-- Whether a verified right-side index is already available on the given columns. -/
  hasRightIndex : List Nat → Bool := fun _ => false

/-- Physical join candidate returned with cost and memory requirements. -/
structure JoinCandidate where
  algo : PhysicalJoinAlgo
  estimatedCost : Nat
  requiresBuildMemory : Nat
  deriving Repr, DecidableEq

/-- Modeled cost for physical inner join alternatives using `SummonDB.Weights`. -/
def estimateInnerJoinCost (w : Weights) (leftRows rightRows : Nat) (p : Pred) :
    PhysicalJoinAlgo → Nat
  | .nestedLoop =>
    leftRows * rightRows * (w.pair + p.work * w.scalar)
  | .hashIndex spec =>
    let resFactor := if spec.residual == .const true then 0 else spec.residual.work * w.scalar
    rightRows * (w.scan + spec.keys.length * w.scalar) +
      leftRows * (w.pair + spec.keys.length * w.scalar + resFactor)
  | .indexLookup spec =>
    let resFactor := if spec.residual == .const true then 0 else spec.residual.work * w.scalar
    leftRows * (w.pair + spec.keys.length * w.scalar + resFactor)

/-- Select a legal physical inner join candidate respecting eligibility and capabilities. -/
private def indexedCandidate (w : Weights := {}) (caps : JoinCapabilities := {})
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) : JoinCandidate :=
  let spec := extractEquiSpec leftSchema.length p
  let nlCost := estimateInnerJoinCost w leftRows rightRows p .nestedLoop
  if spec.eligible then
    if caps.hasRightIndex spec.rightCols then
      let algo := PhysicalJoinAlgo.indexLookup spec
      ⟨algo, estimateInnerJoinCost w leftRows rightRows p algo, 0⟩
    else if caps.maxBuildRows.all (rightRows ≤ ·) then
      let algo := PhysicalJoinAlgo.hashIndex spec
      ⟨algo, estimateInnerJoinCost w leftRows rightRows p algo, rightRows⟩
    else
      ⟨.nestedLoop, nlCost, 0⟩
  else
    ⟨.nestedLoop, nlCost, 0⟩

/-- Execute a selected physical inner join algorithm with safe fallback if an index is absent. -/
def execInnerJoin (algo : PhysicalJoinAlgo) (prebuilt : Option EquiIndex := none)
    (p : Pred) (left right : Table) : Table :=
  match algo with
  | .nestedLoop => nestedLoopInnerJoin p left right
  | .hashIndex spec =>
    if left.all (fun a => a.length == spec.leftWidth) && spec.eligible then
      indexedEquiInnerJoin spec left right
    else
      nestedLoopInnerJoin p left right
  | .indexLookup spec =>
    match prebuilt with
    | some idx =>
      if idx.cols == spec.rightCols && left.all (fun a => a.length == spec.leftWidth) &&
          spec.eligible then
        idx.probeInner spec left
      else
        nestedLoopInnerJoin p left right
    | none =>
      nestedLoopInnerJoin p left right

/-- Fast-path confirmation: valid schema + eligible spec executes `indexedEquiInnerJoin` directly. -/
theorem execInnerJoin_hashIndex_fastPath (leftSchema : Schema) (p : Pred)
    (prebuilt : Option EquiIndex) (left right : Table)
    (hAcc : left.all leftSchema.accepts = true)
    (hElig : (extractEquiSpec leftSchema.length p).eligible = true) :
    execInnerJoin (.hashIndex (extractEquiSpec leftSchema.length p)) prebuilt p left right =
      indexedEquiInnerJoin (extractEquiSpec leftSchema.length p) left right := by
  have hLen : left.all (fun a => a.length == (extractEquiSpec leftSchema.length p).leftWidth) = true := by
    rw [List.all_eq_true]
    intro a ha
    exact beq_iff_eq.mpr (schema_accepts_length leftSchema left hAcc a ha)
  simp [execInnerJoin, hLen, hElig]

/-- Fast-path confirmation: valid schema + matching prebuilt index probes directly without rebuilding. -/
theorem execInnerJoin_indexLookup_fastPath (leftSchema : Schema) (p : Pred)
    (idx : EquiIndex) (left right : Table)
    (hAcc : left.all leftSchema.accepts = true)
    (hElig : (extractEquiSpec leftSchema.length p).eligible = true)
    (hCols : idx.cols = (extractEquiSpec leftSchema.length p).rightCols) :
    execInnerJoin (.indexLookup (extractEquiSpec leftSchema.length p)) (some idx) p left right =
      idx.probeInner (extractEquiSpec leftSchema.length p) left := by
  have hLen : left.all (fun a => a.length == (extractEquiSpec leftSchema.length p).leftWidth) = true := by
    rw [List.all_eq_true]
    intro a ha
    exact beq_iff_eq.mpr (schema_accepts_length leftSchema left hAcc a ha)
  simp [execInnerJoin, hLen, hElig, hCols]

/-- Unconditional soundness of the actual candidate chosen by `selectInnerJoin` against
    `joinRows .inner`, including runtime fallback on ragged rows, memory pressure, non-equi
    predicates and missing/mismatched prebuilt indexes. -/
private theorem indexedCandidate_sound (w : Weights) (caps : JoinCapabilities)
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) (left right : Table)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches right) :
    execInnerJoin (indexedCandidate w caps leftSchema leftRows rightRows p).algo
      prebuilt p left right = joinRows .inner p left right := by
  unfold indexedCandidate
  dsimp only
  split
  · split
    · -- indexLookup branch
      unfold execInnerJoin
      dsimp only
      cases hPre : prebuilt with
      | none => exact nestedLoopInnerJoin_eq_joinRows p left right
      | some idx =>
        dsimp only
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCond
          exact EquiIndex.probeInner_extract_eq_joinRows idx leftSchema.length p left right
            hCond.1.1 (hIdx idx hPre) hCond.1.2
        · exact nestedLoopInnerJoin_eq_joinRows p left right
    · split
      · -- hashIndex branch
        unfold execInnerJoin
        dsimp only
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hCond
          exact indexedEquiInnerJoin_extract_eq_joinRows leftSchema.length p left right hCond.1
        · exact nestedLoopInnerJoin_eq_joinRows p left right
      · -- memory-pressure fallback to nestedLoop
        exact nestedLoopInnerJoin_eq_joinRows p left right
  · -- non-equi fallback to nestedLoop
    exact nestedLoopInnerJoin_eq_joinRows p left right

def selectInnerJoin (w : Weights := {}) (caps : JoinCapabilities := {})
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) : JoinCandidate :=
  let candidate := indexedCandidate w caps leftSchema leftRows rightRows p
  let baseline := estimateInnerJoinCost w leftRows rightRows p .nestedLoop
  if candidate.estimatedCost < baseline then candidate else ⟨.nestedLoop, baseline, 0⟩

theorem selectInnerJoin_le (w : Weights) (caps : JoinCapabilities) (s : Schema)
    (l r : Nat) (p : Pred) :
    (selectInnerJoin w caps s l r p).estimatedCost ≤ estimateInnerJoinCost w l r p .nestedLoop := by
  unfold selectInnerJoin
  dsimp only
  split
  · exact Nat.le_of_lt (by assumption)
  · exact Nat.le_refl _

theorem selectInnerJoin_sound (w : Weights) (caps : JoinCapabilities)
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) (left right : Table)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches right) :
    execInnerJoin (selectInnerJoin w caps leftSchema leftRows rightRows p).algo
      prebuilt p left right = joinRows .inner p left right := by
  unfold selectInnerJoin
  dsimp only
  split
  · exact indexedCandidate_sound _ _ _ _ _ _ _ _ _ hIdx
  · exact nestedLoopInnerJoin_eq_joinRows p left right

/-- End-to-end refinement against frozen `DAG.Node.exec` for selected physical inner joins. -/
theorem selectInnerJoin_node_exec_eq (db : DB) (get : Nat → Table)
    (w : Weights) (caps : JoinCapabilities) (leftSchema : Schema)
    (leftRows rightRows : Nat) (p : Pred) (i j : Nat)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches (get j)) :
    execInnerJoin (selectInnerJoin w caps leftSchema leftRows rightRows p).algo
      prebuilt p (get i) (get j) = (DAG.Node.join .inner p i j).exec db get :=
  selectInnerJoin_sound w caps leftSchema leftRows rightRows p (get i) (get j) prebuilt hIdx

end SummonDB.Physical
