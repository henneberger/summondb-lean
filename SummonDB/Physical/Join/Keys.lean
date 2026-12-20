import SummonDB.Physical.Join.HashIndex

namespace SummonDB.Physical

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
  simp [Row.atCol, List.getElem?_append_right hle, Nat.add_sub_cancel_left]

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

end SummonDB.Physical
