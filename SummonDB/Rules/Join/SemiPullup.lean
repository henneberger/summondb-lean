import SummonDB.Rules.Join.Elimination
import SummonDB.Rewrite.Expansion
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rules.Predicate.Unshift
import SummonDB.Metadata.Width

namespace SummonDB.DAG

/-!
# Inner-Join Pushdown Below Semi / Anti Joins (`join.inner-below-semi`)

Pulls `.semi` / `.anti` joins above `.inner` joins (equivalently pushing the inner join below
the semi/anti join), preserving exact row order (`=`):

1. Left child semi/anti:
   `(A ⋉_q B) ⋈_p R  =  (A ⋈_p R) ⋉_{q'} B` (and identically for `.anti`),
   where `q' = predShiftAbove wA wR q` leaves columns `< wA` unchanged and shifts columns `≥ wA`
   by `+ wR`, given certified uniform row widths `wA` for `A` and `wR` for `R`.
2. Right child semi/anti:
   `L ⋈_p (A ⋉_q B)  =  (L ⋈_p A) ⋉_{q'} B` (and identically for `.anti`),
   where `q' = predShiftCols wL q` shifts all columns by `+ wL`, given certified uniform row
   width `wL` for `L`.
-/

/-- Shift column references `≥ cut` upward by `shift`, leaving references `< cut` unchanged. -/
def exprShiftAbove (cut shift : Nat) : Expr → Expr
  | .abs x => .abs (exprShiftAbove cut shift x)
  | .lit v => .lit v
  | .col i => .col (if i < cut then i else i + shift)
  | .add a b => .add (exprShiftAbove cut shift a) (exprShiftAbove cut shift b)
  | .mul a b => .mul (exprShiftAbove cut shift a) (exprShiftAbove cut shift b)
  | .call op a b => .call op (exprShiftAbove cut shift a) (exprShiftAbove cut shift b)

/-- Shift predicate column references `≥ cut` upward by `shift`. -/
def predShiftAbove (cut shift : Nat) (p : Pred) : Pred :=
  p.mapExpr (exprShiftAbove cut shift)

theorem expr_eval_shiftAbove (a r b : Row) :
    ∀ e : Expr, (exprShiftAbove a.length r.length e).eval ((a ++ r) ++ b) = e.eval (a ++ b)
  | .abs x => by simp only [exprShiftAbove, Expr.eval, expr_eval_shiftAbove a r b x]
  | .lit _ => rfl
  | .col i => by
    simp only [exprShiftAbove, Expr.eval, Row.atCol]
    split
    · next hlt =>
      rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · next hnlt =>
      have hge : a.length ≤ i := Nat.le_of_not_lt hnlt
      rw [List.getElem?_append_right (by simp; omega : (a ++ r).length ≤ i + r.length),
        List.getElem?_append_right hge]
      simp only [List.length_append]
      have hidx : i + r.length - (a.length + r.length) = i - a.length := by omega
      rw [hidx]
  | .add x y => by
    simp only [exprShiftAbove, Expr.eval, expr_eval_shiftAbove a r b x, expr_eval_shiftAbove a r b y]
  | .mul x y => by
    simp only [exprShiftAbove, Expr.eval, expr_eval_shiftAbove a r b x, expr_eval_shiftAbove a r b y]
  | .call op x y => by
    simp only [exprShiftAbove, Expr.eval, expr_eval_shiftAbove a r b x, expr_eval_shiftAbove a r b y]

theorem pred_eval_shiftAbove (a r b : Row) (p : Pred) :
    (predShiftAbove a.length r.length p).eval ((a ++ r) ++ b) = p.eval (a ++ b) :=
  Pred.map_eval (exprShiftAbove a.length r.length) ((a ++ r) ++ b) (a ++ b)
    (expr_eval_shiftAbove a r b) p

theorem pred_test_shiftAbove (a r b : Row) (p : Pred) :
    test (predShiftAbove a.length r.length p) ((a ++ r) ++ b) = test p (a ++ b) :=
  congrArg Truth.accept (pred_eval_shiftAbove a r b p)

private theorem filter_comm (xs : Table) (f g : Row → Bool) :
    (xs.filter f).filter g = (xs.filter g).filter f := by
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr (fun _ _ => Bool.and_comm ..)

private theorem filter_flatMap_by_outer (xs : Table) (F : Row → Table) (f g : Row → Bool)
    (h : ∀ a ∈ xs, ∀ x ∈ F a, f x = g a) :
    (xs.flatMap F).filter f = (xs.filter g).flatMap F := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have hfa : (F a).filter f = if g a then F a else [] := by
      cases hga : g a
      · rw [if_neg (by simp), List.filter_eq_nil_iff]
        intro x hx
        rw [h a (List.mem_cons_self ..) x hx, hga]
        simp
      · rw [if_pos (by simp), List.filter_eq_self]
        intro x hx
        rw [h a (List.mem_cons_self ..) x hx]
        exact hga
    have htl : (tl.flatMap F).filter f = (tl.filter g).flatMap F :=
      ih (fun a' ha' x hx => h a' (List.mem_cons_of_mem a ha') x hx)
    rw [List.flatMap_cons, List.filter_append, hfa, htl, List.filter_cons]
    cases hga : g a <;> simp [hga]

private theorem joinRows_inner_below_semi_left (wA wR : Nat) (q p : Pred) (A B R : Table)
    (hA : ∀ a ∈ A, a.length = wA) (hR : ∀ r ∈ R, r.length = wR) :
    joinRows .semi (predShiftAbove wA wR q) (joinRows .inner p A R none) B none =
      joinRows .inner p (joinRows .semi q A B none) R none := by
  simp only [joinRows, limitRows]
  rw [filter_comm]
  congr 1
  apply filter_flatMap_by_outer
  intro a ha x hx
  rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
  have hfilt : (B.filter fun b => test (predShiftAbove wA wR q) ((a ++ r) ++ b)) =
      (B.filter fun b => test q (a ++ b)) := by
    apply List.filter_congr
    intro b _
    rw [← hA a ha, ← hR r hr]
    exact pred_test_shiftAbove a r b q
  rw [hfilt]

private theorem joinRows_inner_below_anti_left (wA wR : Nat) (q p : Pred) (A B R : Table)
    (hA : ∀ a ∈ A, a.length = wA) (hR : ∀ r ∈ R, r.length = wR) :
    joinRows .anti (predShiftAbove wA wR q) (joinRows .inner p A R none) B none =
      joinRows .inner p (joinRows .anti q A B none) R none := by
  simp only [joinRows, limitRows]
  rw [filter_comm]
  congr 1
  apply filter_flatMap_by_outer
  intro a ha x hx
  rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
  have hfilt : (B.filter fun b => test (predShiftAbove wA wR q) ((a ++ r) ++ b)) =
      (B.filter fun b => test q (a ++ b)) := by
    apply List.filter_congr
    intro b _
    rw [← hA a ha, ← hR r hr]
    exact pred_test_shiftAbove a r b q
  rw [hfilt]

private theorem joinRows_inner_below_semi_right (wL : Nat) (q p : Pred) (L A B : Table)
    (hL : ∀ x ∈ L, x.length = wL) :
    joinRows .semi (predShiftCols wL q) (joinRows .inner p L A none) B none =
      joinRows .inner p L (joinRows .semi q A B none) none := by
  simp only [joinRows, limitRows]
  rw [filter_comm]
  congr 1
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro x hx
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  have hfilt : (B.filter fun b => test (predShiftCols wL q) ((x ++ a) ++ b)) =
      (B.filter fun b => test q (a ++ b)) := by
    apply List.filter_congr
    intro b _
    rw [List.append_assoc, ← hL x hx]
    exact pred_test_shiftCols_append x (a ++ b) q
  rw [Function.comp_apply, hfilt]

private theorem joinRows_inner_below_anti_right (wL : Nat) (q p : Pred) (L A B : Table)
    (hL : ∀ x ∈ L, x.length = wL) :
    joinRows .anti (predShiftCols wL q) (joinRows .inner p L A none) B none =
      joinRows .inner p L (joinRows .anti q A B none) none := by
  simp only [joinRows, limitRows]
  rw [filter_comm]
  congr 1
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro x hx
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  have hfilt : (B.filter fun b => test (predShiftCols wL q) ((x ++ a) ++ b)) =
      (B.filter fun b => test q (a ++ b)) := by
    apply List.filter_congr
    intro b _
    rw [List.append_assoc, ← hL x hx]
    exact pred_test_shiftCols_append x (a ++ b) q
  rw [Function.comp_apply, hfilt]

private def widthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

private theorem pullup_result (db : DB) (g : Graph) (k : JoinKind) (q' p : Pred)
    (xIdx yIdx bIdx : Nat) :
    Replacement.result ⟨[.join k q' 0 (bIdx + 1), .join .inner p xIdx yIdx], 0⟩ db g =
      joinRows k q'
        (joinRows .inner p (read (tables db g) xIdx) (read (tables db g) yIdx) none)
        (read (tables db g) bIdx) none := by
  simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons, Node.exec]
  rfl

private def pullLeftSemi (g : Graph) (p : Pred) (lIdx rIdx : Nat) : Option Replacement :=
  match prior g lIdx with
  | .join .semi q aIdx bIdx =>
    match widthAt g aIdx, widthAt g rIdx with
    | some wA, some wR =>
      some ⟨[.join .semi (predShiftAbove wA wR q) 0 (bIdx + 1), .join .inner p aIdx rIdx], 0⟩
    | _, _ => none
  | .join .anti q aIdx bIdx =>
    match widthAt g aIdx, widthAt g rIdx with
    | some wA, some wR =>
      some ⟨[.join .anti (predShiftAbove wA wR q) 0 (bIdx + 1), .join .inner p aIdx rIdx], 0⟩
    | _, _ => none
  | _ => none

private def pullRightSemi (g : Graph) (p : Pred) (lIdx rIdx : Nat) : Option Replacement :=
  match prior g rIdx with
  | .join .semi q aIdx bIdx =>
    match widthAt g lIdx with
    | some wL =>
      some ⟨[.join .semi (predShiftCols wL q) 0 (bIdx + 1), .join .inner p lIdx aIdx], 0⟩
    | none => none
  | .join .anti q aIdx bIdx =>
    match widthAt g lIdx with
    | some wL =>
      some ⟨[.join .anti (predShiftCols wL q) 0 (bIdx + 1), .join .inner p lIdx aIdx], 0⟩
    | none => none
  | _ => none

private theorem pullLeftSemi_sound (db : DB) (g : Graph) (p : Pred) (lIdx rIdx : Nat)
    {rep : Replacement} (h : pullLeftSemi g p lIdx rIdx = some rep) :
    rep.result db g = (Node.join .inner p lIdx rIdx).exec db (read (tables db g)) := by
  unfold pullLeftSemi at h
  have hpr := (prior_exec db g lIdx).symm
  cases hp : prior g lIdx with
  | join k q aIdx bIdx =>
    rw [hp] at h hpr
    cases k with
    | semi =>
      cases hwa : widthAt g aIdx with
      | none => simp [hwa] at h
      | some wA =>
        cases hwr : widthAt g rIdx with
        | none => simp [hwa, hwr] at h
        | some wR =>
          simp only [hwa, hwr, Option.some.injEq] at h
          subst h
          rw [pullup_result]
          simp only [Node.exec, hpr]
          exact joinRows_inner_below_semi_left wA wR q p _ _ _
            (rowWidthProperty.correct db trivial g aIdx wA hwa)
            (rowWidthProperty.correct db trivial g rIdx wR hwr)
    | anti =>
      cases hwa : widthAt g aIdx with
      | none => simp [hwa] at h
      | some wA =>
        cases hwr : widthAt g rIdx with
        | none => simp [hwa, hwr] at h
        | some wR =>
          simp only [hwa, hwr, Option.some.injEq] at h
          subst h
          rw [pullup_result]
          simp only [Node.exec, hpr]
          exact joinRows_inner_below_anti_left wA wR q p _ _ _
            (rowWidthProperty.correct db trivial g aIdx wA hwa)
            (rowWidthProperty.correct db trivial g rIdx wR hwr)
    | _ => simp at h
  | _ => simp [hp] at h

private theorem pullRightSemi_sound (db : DB) (g : Graph) (p : Pred) (lIdx rIdx : Nat)
    {rep : Replacement} (h : pullRightSemi g p lIdx rIdx = some rep) :
    rep.result db g = (Node.join .inner p lIdx rIdx).exec db (read (tables db g)) := by
  unfold pullRightSemi at h
  have hpr := (prior_exec db g rIdx).symm
  cases hp : prior g rIdx with
  | join k q aIdx bIdx =>
    rw [hp] at h hpr
    cases k with
    | semi =>
      cases hwl : widthAt g lIdx with
      | none => simp [hwl] at h
      | some wL =>
        simp only [hwl, Option.some.injEq] at h
        subst h
        rw [pullup_result]
        simp only [Node.exec, hpr]
        exact joinRows_inner_below_semi_right wL q p _ _ _
          (rowWidthProperty.correct db trivial g lIdx wL hwl)
    | anti =>
      cases hwl : widthAt g lIdx with
      | none => simp [hwl] at h
      | some wL =>
        simp only [hwl, Option.some.injEq] at h
        subst h
        rw [pullup_result]
        simp only [Node.exec, hpr]
        exact joinRows_inner_below_anti_right wL q p _ _ _
          (rowWidthProperty.correct db trivial g lIdx wL hwl)
    | _ => simp at h
  | _ => simp [hp] at h

/-- Verified exact `Expansion` pushing an inner join below a `.semi` or `.anti` child join
(`join.inner-below-semi`). -/
def innerBelowSemiExpansion : Expansion where
  apply g n := match n with
    | .join .inner p lIdx rIdx =>
      match pullLeftSemi g p lIdx rIdx with
      | some rep => rep
      | none => (pullRightSemi g p lIdx rIdx).getD (.keep n)
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p lIdx rIdx =>
      cases k with
      | inner =>
        dsimp only
        cases hl : pullLeftSemi g p lIdx rIdx with
        | some rep => exact pullLeftSemi_sound db g p lIdx rIdx hl
        | none =>
          cases hr : pullRightSemi g p lIdx rIdx with
          | some rep => exact pullRightSemi_sound db g p lIdx rIdx hr
          | none => rfl
      | _ => rfl
    | _ => rfl

/-!
# Semi / Anti Join Pushdown Below Inner Join (`join.semi-below-inner`)

Pushes `.semi` / `.anti` joins below an `.inner` left child when the semi/anti predicate
references only one side of the inner join together with the right side `S`, preserving
exact row order (`=`):

1. Left pushdown (`q` references no columns in `[lw, lw + rw)`):
   `(L ⋈_p R) ⋉_q S  =  (L ⋉_{q'} S) ⋈_p R` (and identically for `.anti`),
   where `q' = predUnshiftAbove lw rw q` leaves columns `< lw` unchanged and shifts
   columns `≥ lw + rw` down by `rw`.
2. Right pushdown (`q` references no columns `< lw`):
   `(L ⋈_p R) ⋉_q S  =  L ⋈_p (R ⋉_{q''} S)` (and identically for `.anti`),
   where `q'' = predUnshiftCols lw q` shifts all columns down by `lw`.
-/

/-- Unshift column references `≥ cut + shift` downward by `shift`, leaving references `< cut`
unchanged, and returning `none` if any column falls in `[cut, cut + shift)`. -/
def exprUnshiftAbove (cut shift : Nat) : Expr → Option Expr
  | .abs x => match exprUnshiftAbove cut shift x with
    | some x' => some (.abs x')
    | none => none
  | .lit v => some (.lit v)
  | .col i =>
    if i < cut then some (.col i)
    else if cut + shift ≤ i then some (.col (i - shift))
    else none
  | .add a b => match exprUnshiftAbove cut shift a, exprUnshiftAbove cut shift b with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b => match exprUnshiftAbove cut shift a, exprUnshiftAbove cut shift b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none
  | .call op a b => match exprUnshiftAbove cut shift a, exprUnshiftAbove cut shift b with
    | some a', some b' => some (.call op a' b')
    | _, _ => none

/-- Unshift predicate column references `≥ cut + shift` downward by `shift`, returning `none` if
any column falls in `[cut, cut + shift)`. -/
def predUnshiftAbove (cut shift : Nat) : Pred → Option Pred
  | .const b => some (.const b)
  | .unknown => some .unknown
  | .isNull a => match exprUnshiftAbove cut shift a with
    | some a' => some (.isNull a')
    | none => none
  | .notDistinct a b => match exprUnshiftAbove cut shift a, exprUnshiftAbove cut shift b with
    | some a', some b' => some (.notDistinct a' b')
    | _, _ => none
  | .gt a b => match exprUnshiftAbove cut shift a, exprUnshiftAbove cut shift b with
    | some a', some b' => some (.gt a' b')
    | _, _ => none
  | .eq a b => match exprUnshiftAbove cut shift a, exprUnshiftAbove cut shift b with
    | some a', some b' => some (.eq a' b')
    | _, _ => none
  | .and a b => match predUnshiftAbove cut shift a, predUnshiftAbove cut shift b with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | .or a b => match predUnshiftAbove cut shift a, predUnshiftAbove cut shift b with
    | some a', some b' => some (.or a' b')
    | _, _ => none
  | .neg p => match predUnshiftAbove cut shift p with
    | some p' => some (.neg p')
    | none => none

theorem exprShiftAbove_of_unshiftAbove (cut shift : Nat) :
    ∀ {e e' : Expr}, exprUnshiftAbove cut shift e = some e' →
      exprShiftAbove cut shift e' = e
  | .lit _, _, h => by cases h; rfl
  | .col i, _, h => by
    unfold exprUnshiftAbove at h
    split at h
    · next hlt =>
      cases h
      simp [exprShiftAbove, hlt]
    · next hnlt =>
      split at h
      · next hge =>
        cases h
        have hnotlt : ¬(i - shift < cut) := by omega
        have hadd : i - shift + shift = i := by omega
        simp [exprShiftAbove, hnotlt, hadd]
      · cases h
  | .abs x, _, h => by
    unfold exprUnshiftAbove at h
    cases hx : exprUnshiftAbove cut shift x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx, Option.some.injEq] at h
      subst h
      simp [exprShiftAbove, exprShiftAbove_of_unshiftAbove cut shift hx]
  | .add a b, _, h => by
    unfold exprUnshiftAbove at h
    cases ha : exprUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftAbove cut shift b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [exprShiftAbove, exprShiftAbove_of_unshiftAbove cut shift ha,
          exprShiftAbove_of_unshiftAbove cut shift hb]
  | .mul a b, _, h => by
    unfold exprUnshiftAbove at h
    cases ha : exprUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftAbove cut shift b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [exprShiftAbove, exprShiftAbove_of_unshiftAbove cut shift ha,
          exprShiftAbove_of_unshiftAbove cut shift hb]
  | .call op a b, _, h => by
    unfold exprUnshiftAbove at h
    cases ha : exprUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftAbove cut shift b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [exprShiftAbove, exprShiftAbove_of_unshiftAbove cut shift ha,
          exprShiftAbove_of_unshiftAbove cut shift hb]

theorem predShiftAbove_of_unshiftAbove (cut shift : Nat) :
    ∀ {p p' : Pred}, predUnshiftAbove cut shift p = some p' →
      predShiftAbove cut shift p' = p
  | .const _, _, h => by cases h; rfl
  | .unknown, _, h => by cases h; rfl
  | .isNull a, _, h => by
    unfold predUnshiftAbove at h
    cases ha : exprUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      simp only [ha, Option.some.injEq] at h
      subst h
      simp [predShiftAbove, Pred.mapExpr, exprShiftAbove_of_unshiftAbove cut shift ha]
  | .notDistinct a b, _, h => by
    unfold predUnshiftAbove at h
    cases ha : exprUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftAbove cut shift b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [predShiftAbove, Pred.mapExpr, exprShiftAbove_of_unshiftAbove cut shift ha,
          exprShiftAbove_of_unshiftAbove cut shift hb]
  | .gt a b, _, h => by
    unfold predUnshiftAbove at h
    cases ha : exprUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftAbove cut shift b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [predShiftAbove, Pred.mapExpr, exprShiftAbove_of_unshiftAbove cut shift ha,
          exprShiftAbove_of_unshiftAbove cut shift hb]
  | .eq a b, _, h => by
    unfold predUnshiftAbove at h
    cases ha : exprUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftAbove cut shift b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [predShiftAbove, Pred.mapExpr, exprShiftAbove_of_unshiftAbove cut shift ha,
          exprShiftAbove_of_unshiftAbove cut shift hb]
  | .and a b, _, h => by
    unfold predUnshiftAbove at h
    cases ha : predUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : predUnshiftAbove cut shift b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [predShiftAbove, Pred.mapExpr]
        exact congrArg₂ Pred.and (predShiftAbove_of_unshiftAbove cut shift ha)
          (predShiftAbove_of_unshiftAbove cut shift hb)
  | .or a b, _, h => by
    unfold predUnshiftAbove at h
    cases ha : predUnshiftAbove cut shift a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : predUnshiftAbove cut shift b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [predShiftAbove, Pred.mapExpr]
        exact congrArg₂ Pred.or (predShiftAbove_of_unshiftAbove cut shift ha)
          (predShiftAbove_of_unshiftAbove cut shift hb)
  | .neg p, _, h => by
    unfold predUnshiftAbove at h
    cases hp : predUnshiftAbove cut shift p with
    | none => simp [hp] at h
    | some p' =>
      simp only [hp, Option.some.injEq] at h
      subst h
      simp only [predShiftAbove, Pred.mapExpr]
      exact congrArg Pred.neg (predShiftAbove_of_unshiftAbove cut shift hp)

private theorem exprShiftCols_of_unshiftCols (w : Nat) :
    ∀ {e e' : Expr}, exprUnshiftCols w e = some e' → exprShiftCols w e' = e
  | .lit _, _, h => by cases h; rfl
  | .col i, _, h => by
    unfold exprUnshiftCols at h
    split at h
    · next hle =>
      cases h
      simp [exprShiftCols, Nat.add_sub_of_le hle]
    · cases h
  | .abs x, _, h => by
    unfold exprUnshiftCols at h
    cases hx : exprUnshiftCols w x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx, Option.some.injEq] at h
      subst h
      simp [exprShiftCols, exprShiftCols_of_unshiftCols w hx]
  | .add a b, _, h => by
    unfold exprUnshiftCols at h
    cases ha : exprUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftCols w b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [exprShiftCols, exprShiftCols_of_unshiftCols w ha, exprShiftCols_of_unshiftCols w hb]
  | .mul a b, _, h => by
    unfold exprUnshiftCols at h
    cases ha : exprUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftCols w b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [exprShiftCols, exprShiftCols_of_unshiftCols w ha, exprShiftCols_of_unshiftCols w hb]
  | .call op a b, _, h => by
    unfold exprUnshiftCols at h
    cases ha : exprUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftCols w b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [exprShiftCols, exprShiftCols_of_unshiftCols w ha, exprShiftCols_of_unshiftCols w hb]

private theorem predShiftCols_of_unshiftCols (w : Nat) :
    ∀ {p p' : Pred}, predUnshiftCols w p = some p' → predShiftCols w p' = p
  | .const _, _, h => by cases h; rfl
  | .unknown, _, h => by cases h; rfl
  | .isNull a, _, h => by
    unfold predUnshiftCols at h
    cases ha : exprUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      simp only [ha, Option.some.injEq] at h
      subst h
      simp [predShiftCols, Pred.mapExpr, exprShiftCols_of_unshiftCols w ha]
  | .notDistinct a b, _, h => by
    unfold predUnshiftCols at h
    cases ha : exprUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftCols w b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [predShiftCols, Pred.mapExpr, exprShiftCols_of_unshiftCols w ha,
          exprShiftCols_of_unshiftCols w hb]
  | .gt a b, _, h => by
    unfold predUnshiftCols at h
    cases ha : exprUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftCols w b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [predShiftCols, Pred.mapExpr, exprShiftCols_of_unshiftCols w ha,
          exprShiftCols_of_unshiftCols w hb]
  | .eq a b, _, h => by
    unfold predUnshiftCols at h
    cases ha : exprUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : exprUnshiftCols w b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp [predShiftCols, Pred.mapExpr, exprShiftCols_of_unshiftCols w ha,
          exprShiftCols_of_unshiftCols w hb]
  | .and a b, _, h => by
    unfold predUnshiftCols at h
    cases ha : predUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : predUnshiftCols w b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [predShiftCols, Pred.mapExpr]
        exact congrArg₂ Pred.and (predShiftCols_of_unshiftCols w ha)
          (predShiftCols_of_unshiftCols w hb)
  | .or a b, _, h => by
    unfold predUnshiftCols at h
    cases ha : predUnshiftCols w a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : predUnshiftCols w b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [predShiftCols, Pred.mapExpr]
        exact congrArg₂ Pred.or (predShiftCols_of_unshiftCols w ha)
          (predShiftCols_of_unshiftCols w hb)
  | .neg p, _, h => by
    unfold predUnshiftCols at h
    cases hp : predUnshiftCols w p with
    | none => simp [hp] at h
    | some p' =>
      simp only [hp, Option.some.injEq] at h
      subst h
      simp only [predShiftCols, Pred.mapExpr]
      exact congrArg Pred.neg (predShiftCols_of_unshiftCols w hp)

private theorem pushLeft_result (db : DB) (g : Graph) (k : JoinKind) (p q' : Pred)
    (lIdx rIdx sIdx : Nat) :
    Replacement.result ⟨[.join .inner p 0 (rIdx + 1), .join k q' lIdx sIdx], 0⟩ db g =
      joinRows .inner p
        (joinRows k q' (read (tables db g) lIdx) (read (tables db g) sIdx) none)
        (read (tables db g) rIdx) none := by
  simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons, Node.exec]
  rfl

private theorem pushRight_result (db : DB) (g : Graph) (k : JoinKind) (p q'' : Pred)
    (lIdx rIdx sIdx : Nat) :
    Replacement.result ⟨[.join .inner p (lIdx + 1) 0, .join k q'' rIdx sIdx], 0⟩ db g =
      joinRows .inner p
        (read (tables db g) lIdx)
        (joinRows k q'' (read (tables db g) rIdx) (read (tables db g) sIdx) none) none := by
  simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons, Node.exec]
  rfl

private def pushSemiLeft (g : Graph) (k : JoinKind) (q : Pred) (lrIdx sIdx : Nat) :
    Option Replacement :=
  match prior g lrIdx with
  | .join .inner p lIdx rIdx =>
    match widthAt g lIdx, widthAt g rIdx with
    | some lw, some rw =>
      match predUnshiftAbove lw rw q with
      | some q' => some ⟨[.join .inner p 0 (rIdx + 1), .join k q' lIdx sIdx], 0⟩
      | none => none
    | _, _ => none
  | _ => none

private def pushSemiRight (g : Graph) (k : JoinKind) (q : Pred) (lrIdx sIdx : Nat) :
    Option Replacement :=
  match prior g lrIdx with
  | .join .inner p lIdx rIdx =>
    match widthAt g lIdx with
    | some lw =>
      match predUnshiftCols lw q with
      | some q'' => some ⟨[.join .inner p (lIdx + 1) 0, .join k q'' rIdx sIdx], 0⟩
      | none => none
    | none => none
  | _ => none

private theorem pushSemiLeft_sound (db : DB) (g : Graph) (k : JoinKind)
    (hk : k = .semi ∨ k = .anti) (q : Pred) (lrIdx sIdx : Nat)
    {rep : Replacement} (h : pushSemiLeft g k q lrIdx sIdx = some rep) :
    rep.result db g = (Node.join k q lrIdx sIdx).exec db (read (tables db g)) := by
  unfold pushSemiLeft at h
  have hpr := (prior_exec db g lrIdx).symm
  cases hp : prior g lrIdx with
  | join ik p lIdx rIdx =>
    rw [hp] at h hpr
    cases ik with
    | inner =>
      cases hwl : widthAt g lIdx with
      | none => simp [hwl] at h
      | some lw =>
        cases hwr : widthAt g rIdx with
        | none => simp [hwl, hwr] at h
        | some rw =>
          cases hq' : predUnshiftAbove lw rw q with
          | none => simp [hwl, hwr, hq'] at h
          | some q' =>
            simp only [hwl, hwr, hq', Option.some.injEq] at h
            subst h
            rw [pushLeft_result]
            simp only [Node.exec, hpr]
            rw [← predShiftAbove_of_unshiftAbove lw rw hq']
            rcases hk with rfl | rfl
            · exact (joinRows_inner_below_semi_left lw rw q' p _ _ _
                (rowWidthProperty.correct db trivial g lIdx lw hwl)
                (rowWidthProperty.correct db trivial g rIdx rw hwr)).symm
            · exact (joinRows_inner_below_anti_left lw rw q' p _ _ _
                (rowWidthProperty.correct db trivial g lIdx lw hwl)
                (rowWidthProperty.correct db trivial g rIdx rw hwr)).symm
    | _ => simp at h
  | _ => simp [hp] at h

private theorem pushSemiRight_sound (db : DB) (g : Graph) (k : JoinKind)
    (hk : k = .semi ∨ k = .anti) (q : Pred) (lrIdx sIdx : Nat)
    {rep : Replacement} (h : pushSemiRight g k q lrIdx sIdx = some rep) :
    rep.result db g = (Node.join k q lrIdx sIdx).exec db (read (tables db g)) := by
  unfold pushSemiRight at h
  have hpr := (prior_exec db g lrIdx).symm
  cases hp : prior g lrIdx with
  | join ik p lIdx rIdx =>
    rw [hp] at h hpr
    cases ik with
    | inner =>
      cases hwl : widthAt g lIdx with
      | none => simp [hwl] at h
      | some lw =>
        cases hq'' : predUnshiftCols lw q with
        | none => simp [hwl, hq''] at h
        | some q'' =>
          simp only [hwl, hq'', Option.some.injEq] at h
          subst h
          rw [pushRight_result]
          simp only [Node.exec, hpr]
          rw [← predShiftCols_of_unshiftCols lw hq'']
          rcases hk with rfl | rfl
          · exact (joinRows_inner_below_semi_right lw q'' p _ _ _
              (rowWidthProperty.correct db trivial g lIdx lw hwl)).symm
          · exact (joinRows_inner_below_anti_right lw q'' p _ _ _
              (rowWidthProperty.correct db trivial g lIdx lw hwl)).symm
    | _ => simp at h
  | _ => simp [hp] at h

private def hasEquiKey (w : Nat) : Pred → Bool
  | .and a b => hasEquiKey w a || hasEquiKey w b
  | .eq (.col a) (.col b) | .notDistinct (.col a) (.col b) =>
    (a < w && w ≤ b) || (b < w && w ≤ a)
  | _ => false

/-- Verified exact `Expansion` pushing a `.semi` or equi-predicate `.anti` join below an `.inner`
left child when the predicate references only `L` and `S` or only `R` and `S`
(`join.semi-below-inner`). Non-equi `.anti` joins (such as `NOT IN` with `OR / IS NULL`) are
intentionally left above the inner join to avoid turning them into large nested loops. -/
def semiBelowInnerExpansion : Expansion where
  apply g n := match n with
    | .join .semi q lrIdx sIdx =>
      match pushSemiLeft g .semi q lrIdx sIdx with
      | some rep => rep
      | none => (pushSemiRight g .semi q lrIdx sIdx).getD (.keep n)
    | .join .anti q lrIdx sIdx =>
      match widthAt g lrIdx with
      | some w =>
        if !hasEquiKey w q then .keep n
        else
          match pushSemiLeft g .anti q lrIdx sIdx with
          | some rep => rep
          | none => (pushSemiRight g .anti q lrIdx sIdx).getD (.keep n)
      | none => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k q lrIdx sIdx =>
      cases k with
      | semi =>
        dsimp only
        cases hl : pushSemiLeft g .semi q lrIdx sIdx with
        | some rep => exact pushSemiLeft_sound db g .semi (Or.inl rfl) q lrIdx sIdx hl
        | none =>
          cases hr : pushSemiRight g .semi q lrIdx sIdx with
          | some rep => exact pushSemiRight_sound db g .semi (Or.inl rfl) q lrIdx sIdx hr
          | none => rfl
      | anti =>
        dsimp only
        cases hw : widthAt g lrIdx with
        | none => rfl
        | some w =>
          dsimp only
          split
          · rfl
          · cases hl : pushSemiLeft g .anti q lrIdx sIdx with
            | some rep => exact pushSemiLeft_sound db g .anti (Or.inr rfl) q lrIdx sIdx hl
            | none =>
              cases hr : pushSemiRight g .anti q lrIdx sIdx with
              | some rep => exact pushSemiRight_sound db g .anti (Or.inr rfl) q lrIdx sIdx hr
              | none => rfl
      | _ => rfl
    | _ => rfl

/-- A projection restoring a reordered join's layout may hide the side that a
    semi/anti probe references. Substitute the projected columns and retain the
    right input's suffix so the existing one-sided matcher can run unchanged. -/
private def semiLayout (es : List Expr) (wl wr : Nat) :=
  es ++ (identityExprs wr).map (exprShiftCols wl)

private theorem semiLayout_eval (es : List Expr) (a b : Row)
    (he : es.all (exprColsBelow a.length)) :
    project (semiLayout es a.length b.length) (a ++ b) = project es a ++ b := by
  unfold semiLayout project
  rw [List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun e h => expr_eval_append_left a b e (List.all_eq_true.mp he e h)
  · refine Eq.trans ?_ (project_identityExprs b)
    exact List.map_congr_left fun e _ => expr_eval_shiftCols_append a b e

private theorem semiLayout_join (es : List Expr) (wl wr : Nat) (q : Pred) (k : JoinKind)
    (hk : k = .semi ∨ k = .anti) (A B : Table)
    (ha : ∀ a ∈ A, a.length = wl) (hb : ∀ b ∈ B, b.length = wr)
    (he : es.all (exprColsBelow wl)) :
    (joinRows k (q.mapExpr (Expr.substCols (semiLayout es wl wr))) A B).map (project es) =
    joinRows k q (A.map (project es)) B := by
  have heq (a : Row) (h : a ∈ A) :
      B.filter (fun b => test (q.mapExpr (Expr.substCols (semiLayout es wl wr))) (a ++ b)) =
      B.filter (fun b => test q (project es a ++ b)) := by
    apply List.filter_congr
    intro b h'
    rw [← ha a h, ← hb b h']
    unfold test
    rw [Pred.map_eval _ _ _ (Expr.subst_eval _ _), semiLayout_eval es a b (by rwa [ha a h])]
  rcases hk with rfl | rfl <;> simp only [joinRows, limitRows, List.filter_map, Function.comp_def] <;>
    congr 1 <;> apply List.filter_congr <;> intro a h <;> rw [heq a h]

private def innerTarget : Node → Bool
  | .join .inner .. => true
  | _ => false

private def exposeSemiInput : Expansion where
  apply g n := match n with
    | .join k q i j =>
      if k == .semi || k == .anti then
        match prior g i with
        | .project es a =>
          match widthAt g a, widthAt g j with
          | some wl, some wr =>
            if es.all (exprColsBelow wl) && hasEquiKey es.length q &&
               innerTarget (prior g a) then
              ⟨[.project es 0, .join k (q.mapExpr (Expr.substCols (semiLayout es wl wr))) a j], 0⟩
            else .keep n
          | _, _ => .keep n
        | _ => .keep n
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | join k q i j =>
      dsimp only
      split
      · next hk =>
        have hpr := (prior_exec db g i).symm
        cases hi : prior g i with
        | project es a =>
          rw [hi] at hpr
          dsimp only
          cases hl : widthAt g a <;> cases hr : widthAt g j <;> try rfl
          dsimp only
          split
          · next he =>
            simp only [Bool.and_eq_true] at he
            simp only [Replacement.result, List.cons_append, List.nil_append,
              tables_cons, read_cons, Node.exec, hpr]
            exact semiLayout_join es _ _ q k (by simpa using hk) _ _
              (rowWidthProperty.correct db trivial g a _ hl)
              (rowWidthProperty.correct db trivial g j _ hr) he.1.1
          · rfl
        | _ => rfl
      · rfl
    | _ => rfl

private def projectedSemiRound : Pass where
  name := "join.projected-semi-round"
  run m :=
    let e := (exposeSemiInput.toPass "").run m
    if e == m then m else (semiBelowInnerExpansion.toPass "").run e
  preserves db m := by
    dsimp only
    split
    · rfl
    · rw [(semiBelowInnerExpansion.toPass "").preserves, (exposeSemiInput.toPass "").preserves]

/-- A first move can expose another semi or anti probe above the same projection. -/
def projectedSemiPush : Pass where
  name := "join.projected-semi-push"
  run m := projectedSemiRound.run (projectedSemiRound.run m)
  preserves db m := by rw [projectedSemiRound.preserves, projectedSemiRound.preserves]

end SummonDB.DAG
