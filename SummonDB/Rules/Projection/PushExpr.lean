import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Width
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rules.Projection.Compose
import SummonDB.Rules.Join.Elimination

namespace SummonDB

namespace ProjectionPushExpr

/-- Shift column references at or above `wl` (the right side of a join) by `+ k`,
    leaving left-side column references `< wl` untouched. -/
def shiftRightExpr (wl k : Nat) : Expr → Expr
  | .abs x => .abs (shiftRightExpr wl k x)
  | .lit v => .lit v
  | .col i => .col (if i < wl then i else i + k)
  | .add a b => .add (shiftRightExpr wl k a) (shiftRightExpr wl k b)
  | .call builtin a b => .call builtin (shiftRightExpr wl k a) (shiftRightExpr wl k b)
  | .mul a b => .mul (shiftRightExpr wl k a) (shiftRightExpr wl k b)

/-- Lift `shiftRightExpr` across all scalar expressions in a predicate. -/
def shiftRightPred (wl k : Nat) (p : Pred) : Pred :=
  p.mapExpr (shiftRightExpr wl k)

theorem shiftRightExpr_eval (a c b : Row) :
    ∀ e : Expr, (shiftRightExpr a.length c.length e).eval ((a ++ c) ++ b) = e.eval (a ++ b)
  | .abs x => by simp only [shiftRightExpr, Expr.eval, shiftRightExpr_eval a c b x]
  | .lit _ => rfl
  | .col i => by
    simp only [shiftRightExpr, Expr.eval, Row.atCol]
    split
    · next hi =>
      rw [List.append_assoc, List.getElem?_append_left hi, List.getElem?_append_left hi]
    · next hge =>
      have h1 : a.length ≤ i := Nat.le_of_not_lt hge
      have h2 : a.length ≤ i + c.length := Nat.le_trans h1 (Nat.le_add_right i c.length)
      rw [List.append_assoc, List.getElem?_append_right h2, List.getElem?_append_right h1]
      have h3 : c.length ≤ i + c.length - a.length := by omega
      rw [List.getElem?_append_right h3]
      have hidx : i + c.length - a.length - c.length = i - a.length := by omega
      rw [hidx]
  | .add x y => by
    simp only [shiftRightExpr, Expr.eval,
      shiftRightExpr_eval a c b x, shiftRightExpr_eval a c b y]
  | .call builtin x y => by
    simp only [shiftRightExpr, Expr.eval,
      shiftRightExpr_eval a c b x, shiftRightExpr_eval a c b y]
  | .mul x y => by
    simp only [shiftRightExpr, Expr.eval,
      shiftRightExpr_eval a c b x, shiftRightExpr_eval a c b y]

theorem shiftRightPred_eval (a c b : Row) (p : Pred) :
    (shiftRightPred a.length c.length p).eval ((a ++ c) ++ b) = p.eval (a ++ b) :=
  Pred.map_eval (shiftRightExpr a.length c.length) ((a ++ c) ++ b) (a ++ b)
    (shiftRightExpr_eval a c b) p

theorem shiftRightPred_test (a c b : Row) (p : Pred) :
    test (shiftRightPred a.length c.length p) ((a ++ c) ++ b) = test p (a ++ b) :=
  congrArg Truth.accept (shiftRightPred_eval a c b p)

/-- Extract nontrivial computed expressions (`e.size > 1`) into a pushed list while
    rewriting their outer slots to column references starting at `nextCol`. Trivial
    expressions (`e.size ≤ 1`, i.e., `.col` and `.lit`) remain in place. -/
def splitComputedAux (nextCol : Nat) : List Expr → List Expr × List Expr
  | [] => ([], [])
  | e :: es =>
    if e.size > 1 then
      let (computed, restore) := splitComputedAux (nextCol + 1) es
      (e :: computed, .col nextCol :: restore)
    else
      let (computed, restore) := splitComputedAux nextCol es
      (computed, e :: restore)

def splitComputed (wl : Nat) (es : List Expr) : List Expr × List Expr :=
  splitComputedAux wl es

/-- Guarded split: succeeds iff every expression in `es` only reads left columns `< wl`
    and at least one expression is nontrivial (`e.size > 1`). -/
def pushableComputed? (wl : Nat) (es : List Expr) : Option (List Expr × List Expr) :=
  if es.all (exprColsBelow wl) then
    let p := splitComputed wl es
    if p.1.isEmpty then none else some p
  else
    none

private theorem project_splitComputedAux (nextCol : Nat) (es : List Expr) (a pre b : Row)
    (hpre : a.length + pre.length = nextCol)
    (hes : es.all (exprColsBelow a.length) = true) :
    let p := splitComputedAux nextCol es
    project p.2 ((a ++ (pre ++ project p.1 a)) ++ b) = project es (a ++ b) := by
  induction es generalizing nextCol pre with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hes
    rcases hes with ⟨he, htl⟩
    simp only [splitComputedAux]
    split
    · simp only [project, List.map_cons, List.cons.injEq]
      constructor
      · simp only [Expr.eval, Row.atCol]
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        have hsub : nextCol - a.length = pre.length := by omega
        rw [hsub, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        exact (expr_eval_append_left a b e he).symm
      · have hrow : pre ++ (e.eval a :: (splitComputedAux (nextCol + 1) es).1.map (Expr.eval a)) =
            (pre ++ [e.eval a]) ++ (splitComputedAux (nextCol + 1) es).1.map (Expr.eval a) := by
          simp [List.append_assoc]
        rw [hrow]
        exact ih (nextCol + 1) (pre ++ [e.eval a]) (by simp; omega) htl
    · simp only [project, List.map_cons, List.cons.injEq]
      constructor
      · rw [List.append_assoc, expr_eval_append_left a _ e he, expr_eval_append_left a b e he]
      · exact ih nextCol pre hpre htl

theorem project_splitComputed (es : List Expr) (a b : Row)
    (hes : es.all (exprColsBelow a.length) = true) :
    let p := splitComputed a.length es
    project p.2 ((a ++ project p.1 a) ++ b) = project es (a ++ b) := by
  simpa [splitComputed] using project_splitComputedAux a.length es a [] b (by simp) hes

theorem project_identityExprs_append (a : Row) (computed : List Expr) :
    project (DAG.identityExprs a.length ++ computed) a = a ++ project computed a := by
  unfold project
  rw [List.map_append]
  congr 1
  exact DAG.project_identityExprs a

theorem project_joinRows_inner_pushLeft (p : Pred) (l r : Table) (wl : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    (joinRows .inner (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).map (project restore) =
      (joinRows .inner p l r none).map (project es) := by
  simp only [pushableComputed?] at hpush
  split at hpush
  · rename_i hes
    split at hpush
    · cases hpush
    · have hp := Option.some.inj hpush
      have h1 : (splitComputed wl es).1 = computed := congrArg Prod.fst hp
      have h2 : (splitComputed wl es).2 = restore := congrArg Prod.snd hp
      simp only [joinRows, List.flatMap_map, List.filter_flatMap, List.map_flatMap]
      apply List.flatMap_congr
      intro a ha
      have haLen : a.length = wl := hl a ha
      subst haLen
      rw [project_identityExprs_append a computed]
      rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
      have hfilt : (r.filter (test (shiftRightPred a.length computed.length p) ∘
            fun b => (a ++ project computed a) ++ b)) =
          (r.filter (test p ∘ fun b => a ++ b)) := by
        apply List.filter_congr
        intro b _
        simp only [Function.comp_def]
        have hclen : (project computed a).length = computed.length := by simp [project]
        rw [← hclen]
        exact shiftRightPred_test a (project computed a) b p
      rw [hfilt]
      apply List.map_congr_left
      intro b _
      simp only [Function.comp_def, ← h1, ← h2]
      exact project_splitComputed es a b hes
  · cases hpush

theorem calc_joinRows_inner_pushLeft (q p : Pred) (l r : Table) (wl : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    ((joinRows .inner (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).filter
        (test (shiftRightPred wl computed.length q))).map (project restore) =
      ((joinRows .inner p l r none).filter (test q)).map (project es) := by
  simp only [pushableComputed?] at hpush
  split at hpush
  · rename_i hes
    split at hpush
    · cases hpush
    · have hp := Option.some.inj hpush
      have h1 : (splitComputed wl es).1 = computed := congrArg Prod.fst hp
      have h2 : (splitComputed wl es).2 = restore := congrArg Prod.snd hp
      simp only [joinRows, List.flatMap_map, List.filter_flatMap, List.map_flatMap]
      apply List.flatMap_congr
      intro a ha
      have haLen : a.length = wl := hl a ha
      subst haLen
      rw [project_identityExprs_append a computed]
      rw [List.filter_map, List.filter_map, List.filter_map, List.filter_map,
        List.map_map, List.map_map]
      have hclen : (project computed a).length = computed.length := by simp [project]
      have hfilt1 : (r.filter (test (shiftRightPred a.length computed.length p) ∘
            fun b => (a ++ project computed a) ++ b)) =
          (r.filter (test p ∘ fun b => a ++ b)) := by
        apply List.filter_congr
        intro b _
        simp only [Function.comp_def]
        rw [← hclen]
        exact shiftRightPred_test a (project computed a) b p
      rw [hfilt1]
      have hfilt2 : ((r.filter (test p ∘ fun b => a ++ b)).filter
            (test (shiftRightPred a.length computed.length q) ∘
              fun b => (a ++ project computed a) ++ b)) =
          ((r.filter (test p ∘ fun b => a ++ b)).filter (test q ∘ fun b => a ++ b)) := by
        apply List.filter_congr
        intro b _
        simp only [Function.comp_def]
        rw [← hclen]
        exact shiftRightPred_test a (project computed a) b q
      rw [hfilt2]
      apply List.map_congr_left
      intro b _
      simp only [Function.comp_def, ← h1, ← h2]
      exact project_splitComputed es a b hes
  · cases hpush

/-! ## Generalization: right-input push, outer-join kinds, and NULL-extension guards -/

/-- All column references in an expression are at or above `lo`. -/
def exprColsAtLeast (lo : Nat) : Expr → Bool
  | .abs x => exprColsAtLeast lo x
  | .lit _ => true
  | .col i => decide (lo ≤ i)
  | .add a b | .mul a b | .call _ a b => exprColsAtLeast lo a && exprColsAtLeast lo b

/-- Re-index a right-side expression (`cols ≥ lo`) down to the right input row. -/
def shiftDownExpr (lo : Nat) : Expr → Expr
  | .abs x => .abs (shiftDownExpr lo x)
  | .lit v => .lit v
  | .col i => .col (i - lo)
  | .add a b => .add (shiftDownExpr lo a) (shiftDownExpr lo b)
  | .call op a b => .call op (shiftDownExpr lo a) (shiftDownExpr lo b)
  | .mul a b => .mul (shiftDownExpr lo a) (shiftDownExpr lo b)

theorem shiftDownExpr_eval (lo : Nat) (a b : Row) (ha : a.length = lo) :
    ∀ e : Expr, exprColsAtLeast lo e = true →
      (shiftDownExpr lo e).eval b = e.eval (a ++ b)
  | .abs x, h => by
    simp only [exprColsAtLeast] at h
    simp only [shiftDownExpr, Expr.eval, shiftDownExpr_eval lo a b ha x h]
  | .lit _, _ => rfl
  | .col i, h => by
    have h' := h
    simp only [exprColsAtLeast] at h'
    have hi : lo ≤ i := of_decide_eq_true h'
    have hai : a.length ≤ i := by omega
    simp only [shiftDownExpr, Expr.eval, Row.atCol]
    rw [List.getElem?_append_right hai, ha]
  | .add x y, h => by
    simp only [exprColsAtLeast, Bool.and_eq_true] at h
    simp only [shiftDownExpr, Expr.eval, shiftDownExpr_eval lo a b ha x h.1,
      shiftDownExpr_eval lo a b ha y h.2]
  | .call op x y, h => by
    simp only [exprColsAtLeast, Bool.and_eq_true] at h
    simp only [shiftDownExpr, Expr.eval, shiftDownExpr_eval lo a b ha x h.1,
      shiftDownExpr_eval lo a b ha y h.2]
  | .mul x y, h => by
    simp only [exprColsAtLeast, Bool.and_eq_true] at h
    simp only [shiftDownExpr, Expr.eval, shiftDownExpr_eval lo a b ha x h.1,
      shiftDownExpr_eval lo a b ha y h.2]

theorem exprColsBelow_shiftDownExpr (lo wr : Nat) :
    ∀ e : Expr, exprColsAtLeast lo e = true → exprColsBelow (lo + wr) e = true →
      exprColsBelow wr (shiftDownExpr lo e) = true
  | .abs x, h1, h2 => by
    simp only [exprColsAtLeast] at h1
    simp only [exprColsBelow] at h2
    simp only [shiftDownExpr, exprColsBelow]
    exact exprColsBelow_shiftDownExpr lo wr x h1 h2
  | .lit _, _, _ => rfl
  | .col i, h1, h2 => by
    have h1' := h1
    have h2' := h2
    simp only [exprColsAtLeast] at h1'
    simp only [exprColsBelow] at h2'
    have hge : lo ≤ i := of_decide_eq_true h1'
    have hlt : i < lo + wr := of_decide_eq_true h2'
    simp only [shiftDownExpr, exprColsBelow]
    simp [show i - lo < wr by omega]
  | .add x y, h1, h2 => by
    simp only [exprColsAtLeast, Bool.and_eq_true] at h1
    simp only [exprColsBelow, Bool.and_eq_true] at h2
    simp only [shiftDownExpr, exprColsBelow, Bool.and_eq_true]
    exact ⟨exprColsBelow_shiftDownExpr lo wr x h1.1 h2.1,
      exprColsBelow_shiftDownExpr lo wr y h1.2 h2.2⟩
  | .call op x y, h1, h2 => by
    simp only [exprColsAtLeast, Bool.and_eq_true] at h1
    simp only [exprColsBelow, Bool.and_eq_true] at h2
    simp only [shiftDownExpr, exprColsBelow, Bool.and_eq_true]
    exact ⟨exprColsBelow_shiftDownExpr lo wr x h1.1 h2.1,
      exprColsBelow_shiftDownExpr lo wr y h1.2 h2.2⟩
  | .mul x y, h1, h2 => by
    simp only [exprColsAtLeast, Bool.and_eq_true] at h1
    simp only [exprColsBelow, Bool.and_eq_true] at h2
    simp only [shiftDownExpr, exprColsBelow, Bool.and_eq_true]
    exact ⟨exprColsBelow_shiftDownExpr lo wr x h1.1 h2.1,
      exprColsBelow_shiftDownExpr lo wr y h1.2 h2.2⟩

/-- Out-of-range column references (reading NULL) are made explicit as `.lit .null` so a
    predicate stays sound after computed columns are appended to its input row. -/
def capExpr (bound : Nat) : Expr → Expr
  | .abs x => .abs (capExpr bound x)
  | .lit v => .lit v
  | .col i => if i < bound then .col i else .lit .null
  | .add a b => .add (capExpr bound a) (capExpr bound b)
  | .call op a b => .call op (capExpr bound a) (capExpr bound b)
  | .mul a b => .mul (capExpr bound a) (capExpr bound b)

def capPred (bound : Nat) (p : Pred) : Pred := p.mapExpr (capExpr bound)

theorem capExpr_eval (bound : Nat) (r d : Row) (hr : r.length = bound) :
    ∀ e : Expr, (capExpr bound e).eval (r ++ d) = e.eval r
  | .abs x => by
    simp only [capExpr, Expr.eval, capExpr_eval bound r d hr x]
  | .lit _ => rfl
  | .col i => by
    by_cases hi : i < bound
    · simp only [capExpr, if_pos hi, Expr.eval, Row.atCol]
      rw [List.getElem?_append_left (by rw [hr]; exact hi)]
    · simp only [capExpr, if_neg hi, Expr.eval, Row.atCol]
      rw [List.getElem?_eq_none (show r.length ≤ i by omega)]
      rfl
  | .add x y => by
    simp only [capExpr, Expr.eval, capExpr_eval bound r d hr x, capExpr_eval bound r d hr y]
  | .call op x y => by
    simp only [capExpr, Expr.eval, capExpr_eval bound r d hr x, capExpr_eval bound r d hr y]
  | .mul x y => by
    simp only [capExpr, Expr.eval, capExpr_eval bound r d hr x, capExpr_eval bound r d hr y]

theorem capPred_test (bound : Nat) (r d : Row) (hr : r.length = bound) (p : Pred) :
    test (capPred bound p) (r ++ d) = test p r :=
  congrArg Truth.accept (Pred.map_eval (capExpr bound) (r ++ d) r (capExpr_eval bound r d hr) p)

/-- Guarded right-side split: succeeds iff every expression only reads columns in
    `[wl, wl + wr)` and at least one expression is nontrivial after re-indexing. -/
def pushableRight? (wl wr : Nat) (es : List Expr) : Option (List Expr × List Expr) :=
  if es.all (fun e => exprColsAtLeast wl e && exprColsBelow (wl + wr) e) then
    let p := splitComputed wr (es.map (shiftDownExpr wl))
    if p.1.isEmpty then none else some p
  else
    none

private theorem pushableRight?_facts {wl wr : Nat} {es computed restore : List Expr}
    (h : pushableRight? wl wr es = some (computed, restore)) :
    es.all (fun e => exprColsAtLeast wl e && exprColsBelow (wl + wr) e) = true ∧
    splitComputed wr (es.map (shiftDownExpr wl)) = (computed, restore) := by
  unfold pushableRight? at h
  split at h
  · rename_i hall
    dsimp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      rw [h]
      exact ⟨hall, rfl⟩
  · cases h

private theorem pushableComputed?_split {wl : Nat} {es computed restore : List Expr}
    (h : pushableComputed? wl es = some (computed, restore)) :
    es.all (exprColsBelow wl) = true ∧ splitComputed wl es = (computed, restore) := by
  unfold pushableComputed? at h
  split at h
  · rename_i hall
    dsimp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      rw [h]
      exact ⟨hall, rfl⟩
  · cases h

private theorem colsBelow_of_all_right {wl wr : Nat} :
    ∀ (es : List Expr),
      es.all (fun e => exprColsAtLeast wl e && exprColsBelow (wl + wr) e) = true →
      (es.map (shiftDownExpr wl)).all (exprColsBelow wr) = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨he, hrest⟩ := h
    simp only [List.all_cons, List.map_cons, Bool.and_eq_true]
    exact ⟨exprColsBelow_shiftDownExpr wl wr e he.1 he.2, colsBelow_of_all_right es hrest⟩

private theorem project_shiftDown_es (wl wr : Nat) (a b : Row) (ha : a.length = wl)
    (es : List Expr)
    (hall : es.all (fun e => exprColsAtLeast wl e && exprColsBelow (wl + wr) e) = true) :
    project (es.map (shiftDownExpr wl)) b = project es (a ++ b) := by
  unfold project
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_def]
  have hge : exprColsAtLeast wl e = true := by
    have h := List.all_eq_true.mp hall e he
    simp only [Bool.and_eq_true] at h
    exact h.1
  exact shiftDownExpr_eval wl a b ha e hge

private theorem project_rightShift_restore (wl wr : Nat) (a b : Row) (ha : a.length = wl)
    (hb : b.length = wr) (es computedR restoreR : List Expr)
    (hall : es.all (fun e => exprColsAtLeast wl e && exprColsBelow (wl + wr) e) = true)
    (hsplit : splitComputed wr (es.map (shiftDownExpr wl)) = (computedR, restoreR)) :
    project (restoreR.map (exprShiftCols wl)) (a ++ (b ++ project computedR b)) =
      project es (a ++ b) := by
  have hesR : (es.map (shiftDownExpr wl)).all (exprColsBelow wr) = true :=
    colsBelow_of_all_right es hall
  have hesRb : (es.map (shiftDownExpr wl)).all (exprColsBelow b.length) = true := by
    rw [hb]; exact hesR
  have hdict : splitComputed b.length (es.map (shiftDownExpr wl)) = (computedR, restoreR) := by
    rw [hb]; exact hsplit
  have hstep1 : project (restoreR.map (exprShiftCols wl)) (a ++ (b ++ project computedR b)) =
      project restoreR (b ++ project computedR b) := by
    unfold project
    rw [List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_def]
    have h := expr_eval_shiftCols_append a (b ++ project computedR b) e
    rw [ha] at h
    exact h
  have hp := project_splitComputed (es.map (shiftDownExpr wl)) b [] hesRb
  dsimp only at hp
  rw [hdict] at hp
  simp only [List.append_nil] at hp
  rw [hstep1, hp]
  exact project_shiftDown_es wl wr a b ha es hall

private theorem capPred_test_ab (wl wr : Nat) (a b d : Row) (ha : a.length = wl)
    (hb : b.length = wr) (p : Pred) :
    test (capPred (wl + wr) p) ((a ++ b) ++ d) = test p (a ++ b) := by
  have hr : (a ++ b).length = wl + wr := by simp [ha, hb]
  exact capPred_test (wl + wr) (a ++ b) d hr p

/-- For a projection over an inner join, pushing right-only expressions to the right input
    yields the same rows as computing them after the join. -/
theorem project_joinRows_inner_pushRight (p : Pred) (l r : Table) (wl wr : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr)
    (hpush : pushableRight? wl wr es = some (computed, restore)) :
    (joinRows .inner (capPred (wl + wr) p)
        l (r.map (project (DAG.identityExprs wr ++ computed))) none).map
        (project (restore.map (exprShiftCols wl))) =
      (joinRows .inner p l r none).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableRight?_facts hpush
  simp only [joinRows, List.flatMap_map, List.filter_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  have haLen : a.length = wl := hl a ha
  have hstep : ∀ b ∈ r,
      project (DAG.identityExprs wr ++ computed) b = b ++ project computed b := by
    intro b hb
    have hw : b.length = wr := hr b hb
    rw [← hw]
    exact project_identityExprs_append b computed
  -- For each right row, compare cap test, computed row and restored projection.
  have hrow : ∀ b ∈ r,
      test (capPred (wl + wr) p) (a ++ project (DAG.identityExprs wr ++ computed) b) =
        test p (a ++ b) ∧
      project (restore.map (exprShiftCols wl)) (a ++ project (DAG.identityExprs wr ++ computed) b) =
        project es (a ++ b) := by
    intro b hb
    have hbLen : b.length = wr := hr b hb
    have hproj : project (DAG.identityExprs wr ++ computed) b = b ++ project computed b :=
      hstep b hb
    constructor
    · rw [hproj, ← List.append_assoc]
      exact capPred_test_ab wl wr a b (project computed b) haLen hbLen p
    · rw [hproj]
      exact project_rightShift_restore wl wr a b haLen hbLen es computed restore hall hsplit
  -- Rewrite both sides to per-right-row filter/map form.
  simp only [List.map_map, Function.comp_def]
  rw [List.filter_map, List.filter_map]
  simp only [List.map_map, Function.comp_def]
  have hfilter : r.filter
        (fun b => test (capPred (wl + wr) p)
          (a ++ project (DAG.identityExprs wr ++ computed) b)) =
      r.filter (fun b => test p (a ++ b)) := by
    apply List.filter_congr
    intro b hb
    exact (hrow b hb).1
  rw [hfilter]
  apply List.map_congr_left
  intro b hb
  exact (hrow b (List.mem_filter.mp hb).1).2

private theorem extend_nil (a : Row) (n : Nat) :
    extend a (some n) [] = [a ++ List.replicate n Cell.null] := rfl

private theorem extend_cons (a : Row) (n : Nat) (x : Row) (xs : Table) :
    extend a (some n) (x :: xs) = (x :: xs).map (a ++ ·) := rfl

private theorem extend_none_cons (a : Row) (x : Row) (xs : Table) :
    extend a none (x :: xs) = (x :: xs).map (a ++ ·) := rfl

private theorem extend_none_nil (a : Row) : extend a none [] = [] := rfl

private theorem extend_none_any (a : Row) : ∀ (xs : Table), extend a none xs = xs.map (a ++ ·)
  | [] => rfl
  | _ :: _ => rfl

/-- Projection push-down below a LEFT join (left input is never NULL-extended). -/
theorem project_joinRows_left_pushLeft (w : Nat) (p : Pred) (l r : Table) (wl : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    (joinRows (.left w) (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).map (project restore) =
      (joinRows (.left w) p l r none).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableComputed?_split hpush
  simp only [joinRows, limitRows, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  have haLen : a.length = wl := hl a ha
  have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
    rw [← haLen]
    exact project_identityExprs_append a computed
  rw [hproj]
  have hclen : (project computed a).length = computed.length := by simp [project]
  have hhits : (r.filter fun b => test (shiftRightPred wl computed.length p)
        ((a ++ project computed a) ++ b))
      = (r.filter fun b => test p (a ++ b)) := by
    apply List.filter_congr
    intro b _
    rw [← haLen, ← hclen]
    exact shiftRightPred_test a (project computed a) b p
  rw [hhits]
  have hes' : es.all (exprColsBelow a.length) = true := by rw [haLen]; exact hall
  have hdict : splitComputed a.length es = (computed, restore) := by
    rw [haLen]; exact hsplit
  have hper : ∀ b : Row,
      project restore ((a ++ project computed a) ++ b) = project es (a ++ b) := by
    intro b
    have hp := project_splitComputed es a b hes'
    dsimp only at hp
    rw [hdict] at hp
    exact hp
  cases hH : (r.filter fun b => test p (a ++ b)) with
  | nil =>
    simp only [hH, extend_nil, List.filter_cons, List.filter_nil,
      List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (hper (List.replicate w Cell.null))
  | cons b bs =>
    simp only [hH, extend_cons, List.filter_map, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro b' _
    exact hper b'

/-- Projection push-down below a SEMI join (output is the left input rows). -/
theorem project_joinRows_semi_pushLeft (p : Pred) (l r : Table) (wl : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    (joinRows .semi (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).map (project restore) =
      (joinRows .semi p l r none).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableComputed?_split hpush
  simp only [joinRows, limitRows, List.filter_map, List.map_map, Function.comp_def]
  have hfilter : (l.filter fun a => !(r.filter fun b =>
        test (shiftRightPred wl computed.length p)
          ((project (DAG.identityExprs wl ++ computed) a) ++ b)).isEmpty) =
      (l.filter fun a => !(r.filter fun b => test p (a ++ b)).isEmpty) := by
    apply List.filter_congr
    intro a ha
    have haLen : a.length = wl := hl a ha
    have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
      rw [← haLen]
      exact project_identityExprs_append a computed
    rw [hproj]
    have hclen : (project computed a).length = computed.length := by simp [project]
    have hhits : (r.filter fun b => test (shiftRightPred wl computed.length p)
          ((a ++ project computed a) ++ b)) = (r.filter fun b => test p (a ++ b)) := by
      apply List.filter_congr
      intro b _
      rw [← haLen, ← hclen]
      exact shiftRightPred_test a (project computed a) b p
    rw [hhits]
  rw [hfilter]
  apply List.map_congr_left
  intro a ha
  have haL : a ∈ l := (List.mem_filter.mp ha).1
  have haLen : a.length = wl := hl a haL
  have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
    rw [← haLen]
    exact project_identityExprs_append a computed
  rw [hproj]
  have hes' : es.all (exprColsBelow a.length) = true := by rw [haLen]; exact hall
  have hdict : splitComputed a.length es = (computed, restore) := by
    rw [haLen]; exact hsplit
  have hp := project_splitComputed es a [] hes'
  dsimp only at hp
  rw [hdict] at hp
  simpa using hp

/-- Projection push-down below an ANTI join (output is the left input rows). -/
theorem project_joinRows_anti_pushLeft (p : Pred) (l r : Table) (wl : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    (joinRows .anti (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).map (project restore) =
      (joinRows .anti p l r none).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableComputed?_split hpush
  simp only [joinRows, limitRows, List.filter_map, List.map_map, Function.comp_def]
  have hfilter : (l.filter fun a => (r.filter fun b =>
        test (shiftRightPred wl computed.length p)
          ((project (DAG.identityExprs wl ++ computed) a) ++ b)).isEmpty) =
      (l.filter fun a => (r.filter fun b => test p (a ++ b)).isEmpty) := by
    apply List.filter_congr
    intro a ha
    have haLen : a.length = wl := hl a ha
    have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
      rw [← haLen]
      exact project_identityExprs_append a computed
    rw [hproj]
    have hclen : (project computed a).length = computed.length := by simp [project]
    have hhits : (r.filter fun b => test (shiftRightPred wl computed.length p)
          ((a ++ project computed a) ++ b)) = (r.filter fun b => test p (a ++ b)) := by
      apply List.filter_congr
      intro b _
      rw [← haLen, ← hclen]
      exact shiftRightPred_test a (project computed a) b p
    rw [hhits]
  rw [hfilter]
  apply List.map_congr_left
  intro a ha
  have haL : a ∈ l := (List.mem_filter.mp ha).1
  have haLen : a.length = wl := hl a haL
  have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
    rw [← haLen]
    exact project_identityExprs_append a computed
  rw [hproj]
  have hes' : es.all (exprColsBelow a.length) = true := by rw [haLen]; exact hall
  have hdict : splitComputed a.length es = (computed, restore) := by
    rw [haLen]; exact hsplit
  have hp := project_splitComputed es a [] hes'
  dsimp only at hp
  rw [hdict] at hp
  simpa using hp

/-- `calc` push-down below a LEFT join. -/
theorem calc_joinRows_left_pushLeft (w : Nat) (q p : Pred) (l r : Table) (wl : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    ((joinRows (.left w) (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).filter
        (test (shiftRightPred wl computed.length q))).map (project restore) =
      ((joinRows (.left w) p l r none).filter (test q)).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableComputed?_split hpush
  simp only [joinRows, limitRows, List.flatMap_map, List.filter_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  have haLen : a.length = wl := hl a ha
  have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
    rw [← haLen]
    exact project_identityExprs_append a computed
  rw [hproj]
  have hclen : (project computed a).length = computed.length := by simp [project]
  have hhits : (r.filter fun b => test (shiftRightPred wl computed.length p)
        ((a ++ project computed a) ++ b))
      = (r.filter fun b => test p (a ++ b)) := by
    apply List.filter_congr
    intro b _
    rw [← haLen, ← hclen]
    exact shiftRightPred_test a (project computed a) b p
  rw [hhits]
  have hes' : es.all (exprColsBelow a.length) = true := by rw [haLen]; exact hall
  have hdict : splitComputed a.length es = (computed, restore) := by
    rw [haLen]; exact hsplit
  have hper : ∀ b : Row,
      project restore ((a ++ project computed a) ++ b) = project es (a ++ b) := by
    intro b
    have hp := project_splitComputed es a b hes'
    dsimp only at hp
    rw [hdict] at hp
    exact hp
  have hqtest : ∀ b : Row,
      test (shiftRightPred wl computed.length q) ((a ++ project computed a) ++ b) =
        test q (a ++ b) := by
    intro b
    rw [← haLen, ← hclen]
    exact shiftRightPred_test a (project computed a) b q
  cases hH : (r.filter fun b => test p (a ++ b)) with
  | nil =>
    have hq := hqtest (List.replicate w Cell.null)
    cases hb : test q (a ++ List.replicate w Cell.null) with
    | false =>
      have hb' : test (shiftRightPred wl computed.length q)
            ((a ++ project computed a) ++ List.replicate w Cell.null) = false := by
        rw [hq]; exact hb
      simp [hH, extend_nil, ← List.append_assoc, hb, hb']
    | true =>
      have hb' : test (shiftRightPred wl computed.length q)
            ((a ++ project computed a) ++ List.replicate w Cell.null) = true := by
        rw [hq]; exact hb
      simp [hH, extend_nil, ← List.append_assoc, hb, hb']
      exact hper (List.replicate w Cell.null)
  | cons b bs =>
    simp only [hH, extend_cons, List.filter_map, List.map_map, Function.comp_def]
    have hfilter : (b :: bs).filter (fun b' =>
          test (shiftRightPred wl computed.length q) ((a ++ project computed a) ++ b')) =
        (b :: bs).filter (fun b' => test q (a ++ b')) := by
      apply List.filter_congr
      intro b' _
      exact hqtest b'
    rw [hfilter]
    apply List.map_congr_left
    intro b' _
    exact hper b'

/-- `calc` push-down below a SEMI join. -/
theorem calc_joinRows_semi_pushLeft (q p : Pred) (l r : Table) (wl : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    ((joinRows .semi (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).filter
        (test (shiftRightPred wl computed.length q))).map (project restore) =
      ((joinRows .semi p l r none).filter (test q)).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableComputed?_split hpush
  simp only [joinRows, limitRows, List.filter_filter, List.filter_map, List.map_map,
    Function.comp_def]
  have hfilter : (l.filter fun a =>
        test (shiftRightPred wl computed.length q)
          (project (DAG.identityExprs wl ++ computed) a) &&
        (!(r.filter fun b => test (shiftRightPred wl computed.length p)
          ((project (DAG.identityExprs wl ++ computed) a) ++ b)).isEmpty)) =
      (l.filter fun a =>
        test q a && (!(r.filter fun b => test p (a ++ b)).isEmpty)) := by
    apply List.filter_congr
    intro a ha
    have haLen : a.length = wl := hl a ha
    have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
      rw [← haLen]
      exact project_identityExprs_append a computed
    rw [hproj]
    have hclen : (project computed a).length = computed.length := by simp [project]
    have hhits : (r.filter fun b => test (shiftRightPred wl computed.length p)
          ((a ++ project computed a) ++ b)) = (r.filter fun b => test p (a ++ b)) := by
      apply List.filter_congr
      intro b _
      rw [← haLen, ← hclen]
      exact shiftRightPred_test a (project computed a) b p
    have hq : test (shiftRightPred wl computed.length q) (a ++ project computed a) =
        test q a := by
      have h0 := shiftRightPred_test a (project computed a) [] q
      rw [List.append_nil, List.append_nil] at h0
      rw [← haLen, ← hclen]
      exact h0
    rw [hhits, hq]
  rw [hfilter]
  apply List.map_congr_left
  intro a ha
  have haL : a ∈ l := (List.mem_filter.mp ha).1
  have haLen : a.length = wl := hl a haL
  have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
    rw [← haLen]
    exact project_identityExprs_append a computed
  rw [hproj]
  have hes' : es.all (exprColsBelow a.length) = true := by rw [haLen]; exact hall
  have hdict : splitComputed a.length es = (computed, restore) := by
    rw [haLen]; exact hsplit
  have hp := project_splitComputed es a [] hes'
  dsimp only at hp
  rw [hdict] at hp
  simpa using hp

/-- `calc` push-down below an ANTI join. -/
theorem calc_joinRows_anti_pushLeft (q p : Pred) (l r : Table) (wl : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    ((joinRows .anti (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).filter
        (test (shiftRightPred wl computed.length q))).map (project restore) =
      ((joinRows .anti p l r none).filter (test q)).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableComputed?_split hpush
  simp only [joinRows, limitRows, List.filter_filter, List.filter_map, List.map_map,
    Function.comp_def]
  have hfilter : (l.filter fun a =>
        test (shiftRightPred wl computed.length q)
          (project (DAG.identityExprs wl ++ computed) a) &&
        ((r.filter fun b => test (shiftRightPred wl computed.length p)
          ((project (DAG.identityExprs wl ++ computed) a) ++ b)).isEmpty)) =
      (l.filter fun a =>
        test q a && ((r.filter fun b => test p (a ++ b)).isEmpty)) := by
    apply List.filter_congr
    intro a ha
    have haLen : a.length = wl := hl a ha
    have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
      rw [← haLen]
      exact project_identityExprs_append a computed
    rw [hproj]
    have hclen : (project computed a).length = computed.length := by simp [project]
    have hhits : (r.filter fun b => test (shiftRightPred wl computed.length p)
          ((a ++ project computed a) ++ b)) = (r.filter fun b => test p (a ++ b)) := by
      apply List.filter_congr
      intro b _
      rw [← haLen, ← hclen]
      exact shiftRightPred_test a (project computed a) b p
    have hq : test (shiftRightPred wl computed.length q) (a ++ project computed a) =
        test q a := by
      have h0 := shiftRightPred_test a (project computed a) [] q
      rw [List.append_nil, List.append_nil] at h0
      rw [← haLen, ← hclen]
      exact h0
    rw [hhits, hq]
  rw [hfilter]
  apply List.map_congr_left
  intro a ha
  have haL : a ∈ l := (List.mem_filter.mp ha).1
  have haLen : a.length = wl := hl a haL
  have hproj : project (DAG.identityExprs wl ++ computed) a = a ++ project computed a := by
    rw [← haLen]
    exact project_identityExprs_append a computed
  rw [hproj]
  have hes' : es.all (exprColsBelow a.length) = true := by rw [haLen]; exact hall
  have hdict : splitComputed a.length es = (computed, restore) := by
    rw [haLen]; exact hsplit
  have hp := project_splitComputed es a [] hes'
  dsimp only at hp
  rw [hdict] at hp
  simpa using hp

/-- `calc` push-down over an INNER join pushing right-only expressions to the right input. -/
theorem calc_joinRows_inner_pushRight (q p : Pred) (l r : Table) (wl wr : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr)
    (hpush : pushableRight? wl wr es = some (computed, restore)) :
    ((joinRows .inner (capPred (wl + wr) p)
        l (r.map (project (DAG.identityExprs wr ++ computed))) none).filter
        (test (capPred (wl + wr) q))).map (project (restore.map (exprShiftCols wl))) =
      ((joinRows .inner p l r none).filter (test q)).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableRight?_facts hpush
  simp only [joinRows, List.filter_filter, List.flatMap_map, List.filter_flatMap,
    List.map_flatMap, Function.comp_def]
  apply List.flatMap_congr
  intro a ha
  have haLen : a.length = wl := hl a ha
  have hrow : ∀ b ∈ r,
      (test (capPred (wl + wr) p) (a ++ project (DAG.identityExprs wr ++ computed) b) &&
       test (capPred (wl + wr) q) (a ++ project (DAG.identityExprs wr ++ computed) b)) =
      (test p (a ++ b) && test q (a ++ b)) ∧
      project (restore.map (exprShiftCols wl))
        (a ++ project (DAG.identityExprs wr ++ computed) b) = project es (a ++ b) := by
    intro b hb
    have hbLen : b.length = wr := hr b hb
    have hproj : project (DAG.identityExprs wr ++ computed) b = b ++ project computed b := by
      rw [← hbLen]
      exact project_identityExprs_append b computed
    constructor
    · rw [hproj, ← List.append_assoc]
      rw [capPred_test_ab wl wr a b (project computed b) haLen hbLen p,
        capPred_test_ab wl wr a b (project computed b) haLen hbLen q]
    · rw [hproj]
      exact project_rightShift_restore wl wr a b haLen hbLen es computed restore hall hsplit
  simp only [List.map_map, Function.comp_def]
  rw [List.filter_map, List.filter_map]
  simp only [List.map_map, Function.comp_def]
  have hfilter : r.filter (fun b =>
        test (capPred (wl + wr) q) (a ++ project (DAG.identityExprs wr ++ computed) b) &&
        test (capPred (wl + wr) p) (a ++ project (DAG.identityExprs wr ++ computed) b)) =
      r.filter (fun b => test q (a ++ b) && test p (a ++ b)) := by
    apply List.filter_congr
    intro b hb
    have h1 := (hrow b hb).1
    simpa [Bool.and_comm] using h1
  rw [hfilter]
  apply List.map_congr_left
  intro b hb
  exact (hrow b (List.mem_filter.mp hb).1).2

/-- Per-row predicate fact for a right-pushed row. -/
private theorem rightRow_test (wl wr : Nat) (p : Pred) (a b d : Row)
    (ha : a.length = wl) (hb : b.length = wr) :
    test (capPred (wl + wr) p) (a ++ (b ++ d)) = test p (a ++ b) := by
  rw [← List.append_assoc]
  exact capPred_test_ab wl wr a b d ha hb p

private theorem list_any_congr_sub {α : Type} :
    ∀ (l : List α) (p q : α → Bool), (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _, _, _ => rfl
  | x :: xs, p, q, h => by
    have hx : p x = q x := h x (by simp)
    have hxs : ∀ y ∈ xs, p y = q y := fun y hy => h y (by simp [hy])
    simp [List.any_cons, hx, list_any_congr_sub xs p q hxs]

theorem joinRows_inner_eq_flatMap_hits (p : Pred) (l r : Table) :
    joinRows .inner p l r none =
      l.flatMap fun a => (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
  simp only [joinRows, List.filter_flatMap, List.filter_map, Function.comp_def]

theorem joinRows_right_eq_inner_append (w : Nat) (p : Pred) (l r : Table) :
    joinRows (.right w) p l r none =
      joinRows .inner p l r none ++
        (r.filter fun b => !(l.any fun a => test p (a ++ b))).map
          (List.replicate w Cell.null ++ ·) := by
  rw [joinRows_inner_eq_flatMap_hits]
  simp only [joinRows, limitRows, extend_none_any]

/-- Symmetric push-down for the right input of a RIGHT join (right rows are never extended). -/
theorem project_joinRows_right_pushRight (w : Nat) (p : Pred) (l r : Table) (wl wr : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr)
    (hw : w = wl)
    (hpush : pushableRight? wl wr es = some (computed, restore)) :
    (joinRows (.right w) (capPred (wl + wr) p)
        l (r.map (project (DAG.identityExprs wr ++ computed))) none).map
        (project (restore.map (exprShiftCols wl))) =
      (joinRows (.right w) p l r none).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableRight?_facts hpush
  have hmap : r.map (project (DAG.identityExprs wr ++ computed)) =
      r.map (fun b => b ++ project computed b) := by
    apply List.map_congr_left
    intro b hb
    have hbR : b.length = wr := hr b hb
    rw [← hbR]
    exact project_identityExprs_append b computed
  rw [joinRows_right_eq_inner_append, joinRows_right_eq_inner_append,
    List.map_append, List.map_append]
  rw [project_joinRows_inner_pushRight p l r wl wr es computed restore hl hr hpush]
  have hunm : (((r.map (project (DAG.identityExprs wr ++ computed))).filter
        fun b' => !(l.any fun a => test (capPred (wl + wr) p) (a ++ b'))).map
        (List.replicate w Cell.null ++ ·)).map (project (restore.map (exprShiftCols wl))) =
      (((r.filter fun b => !(l.any fun a => test p (a ++ b))).map
        (List.replicate w Cell.null ++ ·))).map (project es) := by
    rw [hmap]
    simp only [List.filter_map, List.map_map, Function.comp_def]
    have hfilter : r.filter (fun b =>
          !(l.any fun a => test (capPred (wl + wr) p) (a ++ (b ++ project computed b)))) =
        r.filter fun b => !(l.any fun a => test p (a ++ b)) := by
      apply List.filter_congr
      intro b hb
      have hbR : b.length = wr := hr b hb
      have hany : (l.any fun a => test (capPred (wl + wr) p) (a ++ (b ++ project computed b))) =
          (l.any fun a => test p (a ++ b)) :=
        list_any_congr_sub l _ _ fun a ha =>
          rightRow_test wl wr p a b (project computed b) (hl a ha) hbR
      rw [hany]
    rw [hfilter]
    apply List.map_congr_left
    intro b hb
    have hbR : b.length = wr := hr b (List.mem_filter.mp hb).1
    have hrep : List.replicate w Cell.null = List.replicate wl Cell.null := by rw [hw]
    rw [hrep]
    exact project_rightShift_restore wl wr (List.replicate wl Cell.null) b (by simp) hbR
      es computed restore hall hsplit
  rw [hunm]

/-- `calc` symmetric push-down for the right input of a RIGHT join. -/
theorem calc_joinRows_right_pushRight (w : Nat) (q p : Pred) (l r : Table) (wl wr : Nat)
    (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr)
    (hw : w = wl)
    (hpush : pushableRight? wl wr es = some (computed, restore)) :
    ((joinRows (.right w) (capPred (wl + wr) p)
        l (r.map (project (DAG.identityExprs wr ++ computed))) none).filter
        (test (capPred (wl + wr) q))).map
        (project (restore.map (exprShiftCols wl))) =
      ((joinRows (.right w) p l r none).filter (test q)).map (project es) := by
  obtain ⟨hall, hsplit⟩ := pushableRight?_facts hpush
  have hmap : r.map (project (DAG.identityExprs wr ++ computed)) =
      r.map (fun b => b ++ project computed b) := by
    apply List.map_congr_left
    intro b hb
    have hbR : b.length = wr := hr b hb
    rw [← hbR]
    exact project_identityExprs_append b computed
  rw [joinRows_right_eq_inner_append, joinRows_right_eq_inner_append,
    List.filter_append, List.filter_append, List.map_append, List.map_append]
  rw [calc_joinRows_inner_pushRight q p l r wl wr es computed restore hl hr hpush]
  have hunm : ((((r.map (project (DAG.identityExprs wr ++ computed))).filter
        fun b' => !(l.any fun a => test (capPred (wl + wr) p) (a ++ b'))).map
        (List.replicate w Cell.null ++ ·)).filter
        (test (capPred (wl + wr) q))).map (project (restore.map (exprShiftCols wl))) =
      ((((r.filter fun b => !(l.any fun a => test p (a ++ b))).map
        (List.replicate w Cell.null ++ ·))).filter (test q)).map (project es) := by
    rw [hmap]
    simp only [List.filter_map, List.filter_filter, List.map_map, Function.comp_def]
    have hfilter : r.filter (fun b =>
          test (capPred (wl + wr) q) (List.replicate w Cell.null ++ (b ++ project computed b)) &&
          !(l.any fun a => test (capPred (wl + wr) p) (a ++ (b ++ project computed b)))) =
        r.filter fun b =>
          test q (List.replicate w Cell.null ++ b) &&
          !(l.any fun a => test p (a ++ b)) := by
      apply List.filter_congr
      intro b hb
      have hbR : b.length = wr := hr b hb
      have hany : (l.any fun a => test (capPred (wl + wr) p) (a ++ (b ++ project computed b))) =
          (l.any fun a => test p (a ++ b)) :=
        list_any_congr_sub l _ _ fun a ha =>
          rightRow_test wl wr p a b (project computed b) (hl a ha) hbR
      have hrep : List.replicate w Cell.null = List.replicate wl Cell.null := by rw [hw]
      have hq : test (capPred (wl + wr) q)
            (List.replicate wl Cell.null ++ (b ++ project computed b)) =
          test q (List.replicate wl Cell.null ++ b) := by
        rw [← List.append_assoc]
        exact capPred_test_ab wl wr (List.replicate wl Cell.null) b (project computed b)
          (by simp) hbR q
      rw [hany, hrep, hq]
    rw [hfilter]
    apply List.map_congr_left
    intro b hb
    have hbR : b.length = wr := hr b (List.mem_filter.mp hb).1
    have hrep : List.replicate w Cell.null = List.replicate wl Cell.null := by rw [hw]
    rw [hrep]
    exact project_rightShift_restore wl wr (List.replicate wl Cell.null) b (by simp) hbR
      es computed restore hall hsplit
  rw [hunm]

/-- Join kinds whose left input is preserved (never NULL-extended) or whose output is
    exactly the left rows: inner, left, semi, anti. -/
def leftKind : JoinKind → Bool
  | .inner | .left _ | .semi | .anti => true
  | _ => false

/-- Join kinds where the right input rows are preserved: inner and right (with matching
    declared left width). -/
def rightKind (wl : Nat) : JoinKind → Bool
  | .inner => true
  | .right w => decide (w = wl)
  | _ => false

/-- Kind-dispatched left push-down for `.project`. -/
theorem project_joinRows_pushLeft (k : JoinKind) (hk : leftKind k = true)
    (p : Pred) (l r : Table) (wl : Nat) (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    (joinRows k (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).map (project restore) =
      (joinRows k p l r none).map (project es) := by
  cases k with
  | inner => exact project_joinRows_inner_pushLeft p l r wl es computed restore hl hpush
  | left w =>
    exact project_joinRows_left_pushLeft w p l r wl es computed restore hl hpush
  | semi => exact project_joinRows_semi_pushLeft p l r wl es computed restore hl hpush
  | anti => exact project_joinRows_anti_pushLeft p l r wl es computed restore hl hpush
  | right _ => simp only [leftKind] at hk; cases hk
  | full _ _ => simp only [leftKind] at hk; cases hk

/-- Kind-dispatched left push-down for `.calc`. -/
theorem calc_joinRows_pushLeft (k : JoinKind) (hk : leftKind k = true)
    (q p : Pred) (l r : Table) (wl : Nat) (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hpush : pushableComputed? wl es = some (computed, restore)) :
    ((joinRows k (shiftRightPred wl computed.length p)
        (l.map (project (DAG.identityExprs wl ++ computed))) r none).filter
        (test (shiftRightPred wl computed.length q))).map (project restore) =
      ((joinRows k p l r none).filter (test q)).map (project es) := by
  cases k with
  | inner =>
    exact calc_joinRows_inner_pushLeft q p l r wl es computed restore hl hpush
  | left w =>
    exact calc_joinRows_left_pushLeft w q p l r wl es computed restore hl hpush
  | semi => exact calc_joinRows_semi_pushLeft q p l r wl es computed restore hl hpush
  | anti => exact calc_joinRows_anti_pushLeft q p l r wl es computed restore hl hpush
  | right _ => simp only [leftKind] at hk; cases hk
  | full _ _ => simp only [leftKind] at hk; cases hk

/-- Kind-dispatched right push-down for `.project`. -/
theorem project_joinRows_pushRight (k : JoinKind)
    (p : Pred) (l r : Table) (wl wr : Nat) (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr)
    (hk : rightKind wl k = true)
    (hpush : pushableRight? wl wr es = some (computed, restore)) :
    (joinRows k (capPred (wl + wr) p)
        l (r.map (project (DAG.identityExprs wr ++ computed))) none).map
        (project (restore.map (exprShiftCols wl))) =
      (joinRows k p l r none).map (project es) := by
  cases k with
  | inner =>
    exact project_joinRows_inner_pushRight p l r wl wr es computed restore hl hr hpush
  | right w =>
    simp only [rightKind] at hk
    have hw : w = wl := of_decide_eq_true hk
    exact project_joinRows_right_pushRight w p l r wl wr es computed restore hl hr hw hpush
  | semi => simp only [rightKind] at hk; cases hk
  | anti => simp only [rightKind] at hk; cases hk
  | left _ => simp only [rightKind] at hk; cases hk
  | full _ _ => simp only [rightKind] at hk; cases hk

/-- Kind-dispatched right push-down for `.calc`. -/
theorem calc_joinRows_pushRight (k : JoinKind)
    (q p : Pred) (l r : Table) (wl wr : Nat) (es computed restore : List Expr)
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr)
    (hk : rightKind wl k = true)
    (hpush : pushableRight? wl wr es = some (computed, restore)) :
    ((joinRows k (capPred (wl + wr) p)
        l (r.map (project (DAG.identityExprs wr ++ computed))) none).filter
        (test (capPred (wl + wr) q))).map
        (project (restore.map (exprShiftCols wl))) =
      ((joinRows k p l r none).filter (test q)).map (project es) := by
  cases k with
  | inner =>
    exact calc_joinRows_inner_pushRight q p l r wl wr es computed restore hl hr hpush
  | right w =>
    simp only [rightKind] at hk
    have hw : w = wl := of_decide_eq_true hk
    exact calc_joinRows_right_pushRight w q p l r wl wr es computed restore hl hr hw hpush
  | semi => simp only [rightKind] at hk; cases hk
  | anti => simp only [rightKind] at hk; cases hk
  | left _ => simp only [rightKind] at hk; cases hk
  | full _ _ => simp only [rightKind] at hk; cases hk

/-- Option guard: left push only for left-preserving kinds. -/
def leftPush? (k : JoinKind) (es : List Expr) (wl : Nat) : Option (List Expr × List Expr) :=
  if leftKind k then pushableComputed? wl es else none

/-- Option guard: right push only for right-preserving kinds. -/
def rightPush? (k : JoinKind) (wl wr : Nat) (es : List Expr) : Option (List Expr × List Expr) :=
  if rightKind wl k then pushableRight? wl wr es else none
theorem leftPush?_spec {k : JoinKind} {es : List Expr} {wl : Nat} {pair : List Expr × List Expr}
    (h : leftPush? k es wl = some pair) :
    leftKind k = true ∧ pushableComputed? wl es = some pair := by
  unfold leftPush? at h
  by_cases hk : leftKind k = true
  · rw [if_pos hk] at h
    exact ⟨hk, h⟩
  · rw [if_neg hk] at h
    cases h
theorem rightPush?_spec {k : JoinKind} {wl wr : Nat} {es : List Expr} {pair : List Expr × List Expr}
    (h : rightPush? k wl wr es = some pair) :
    rightKind wl k = true ∧ pushableRight? wl wr es = some pair := by
  unfold rightPush? at h
  by_cases hk : rightKind wl k = true
  · rw [if_pos hk] at h
    exact ⟨hk, h⟩
  · rw [if_neg hk] at h
    cases h

end ProjectionPushExpr

namespace DAG

/-- Certified `Expansion` pushing nontrivial computed expressions below a join to the
    input where their arguments are available. Left-input push handles inner, left, semi and
    anti joins (left input is never NULL-extended / is the output); right-input push handles
    inner and right joins. Guarded by certified `rowWidthProperty`.

    Choosing a left-preserving kind for a left-only expression and a right-preserving kind for a
    right-only expression is exactly the NULL-extension safety condition: a row that is later
    discarded (or NULL-extended on the other side) computes the same value on its preserved
    input row. -/
def pushExprExpansion : Expansion where
  apply g n := match n with
    | .project es i =>
      match prior g i with
      | .join k p a b =>
        match read (tabulate rowWidthProperty.derive g) a with
        | some wl =>
          match ProjectionPushExpr.leftPush? k es wl with
          | some (computed, restore) =>
            let leftProj := identityExprs wl ++ computed
            let p' := ProjectionPushExpr.shiftRightPred wl computed.length p
            ⟨[.project restore 0, .join k p' 0 (b + 1), .project leftProj a], 0⟩
          | none =>
            match read (tabulate rowWidthProperty.derive g) b with
            | some wr =>
              match ProjectionPushExpr.rightPush? k wl wr es with
              | some (computed, restore) =>
                let rightProj := identityExprs wr ++ computed
                let p' := ProjectionPushExpr.capPred (wl + wr) p
                let restoreF := restore.map (exprShiftCols wl)
                ⟨[.project restoreF 0, .join k p' (a + 1) 0, .project rightProj b], 0⟩
              | none => .keep n
            | none => .keep n
        | none => .keep n
      | _ => .keep n
    | .calc q es i =>
      match prior g i with
      | .join k p a b =>
        match read (tabulate rowWidthProperty.derive g) a with
        | some wl =>
          match ProjectionPushExpr.leftPush? k es wl with
          | some (computed, restore) =>
            let leftProj := identityExprs wl ++ computed
            let p' := ProjectionPushExpr.shiftRightPred wl computed.length p
            let q' := ProjectionPushExpr.shiftRightPred wl computed.length q
            ⟨[.calc q' restore 0, .join k p' 0 (b + 1), .project leftProj a], 0⟩
          | none =>
            match read (tabulate rowWidthProperty.derive g) b with
            | some wr =>
              match ProjectionPushExpr.rightPush? k wl wr es with
              | some (computed, restore) =>
                let rightProj := identityExprs wr ++ computed
                let p' := ProjectionPushExpr.capPred (wl + wr) p
                let q' := ProjectionPushExpr.capPred (wl + wr) q
                let restoreF := restore.map (exprShiftCols wl)
                ⟨[.calc q' restoreF 0, .join k p' (a + 1) 0, .project rightProj b], 0⟩
              | none => .keep n
            | none => .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | project es i =>
      dsimp only
      have hchild : (prior g i).exec db (read (tables db g)) = read (tables db g) i :=
        prior_exec db g i
      cases hpr : prior g i with
      | join k p a b =>
        dsimp only
        cases hwa : read (tabulate rowWidthProperty.derive g) a with
        | none => rfl
        | some wl =>
          dsimp only
          cases hL : ProjectionPushExpr.leftPush? k es wl with
          | some pair =>
            rcases pair with ⟨computed, restore⟩
            obtain ⟨hk, hpush⟩ := ProjectionPushExpr.leftPush?_spec hL
            change (joinRows k
                (ProjectionPushExpr.shiftRightPred wl computed.length p)
                ((read (tables db g) a).map (project (identityExprs wl ++ computed)))
                (read (tables db g) b) none).map (project restore) =
              (read (tables db g) i).map (project es)
            rw [← hchild, hpr]
            exact ProjectionPushExpr.project_joinRows_pushLeft k hk p
              (read (tables db g) a) (read (tables db g) b) wl es computed restore
              (rowWidthProperty.correct db trivial g a wl hwa) hpush
          | none =>
            dsimp only
            cases hwb : read (tabulate rowWidthProperty.derive g) b with
            | none => rfl
            | some wr =>
              dsimp only
              cases hR : ProjectionPushExpr.rightPush? k wl wr es with
              | none => rfl
              | some pair =>
                rcases pair with ⟨computed, restore⟩
                obtain ⟨hk, hpush⟩ := ProjectionPushExpr.rightPush?_spec hR
                change (joinRows k (ProjectionPushExpr.capPred (wl + wr) p)
                    (read (tables db g) a)
                    ((read (tables db g) b).map
                      (project (identityExprs wr ++ computed))) none).map
                    (project (restore.map (exprShiftCols wl))) =
                  (read (tables db g) i).map (project es)
                rw [← hchild, hpr]
                exact ProjectionPushExpr.project_joinRows_pushRight k p
                  (read (tables db g) a) (read (tables db g) b) wl wr es computed restore
                  (rowWidthProperty.correct db trivial g a wl hwa)
                  (rowWidthProperty.correct db trivial g b wr hwb) hk hpush
      | _ => rfl
    | «calc» q es i =>
      dsimp only
      have hchild : (prior g i).exec db (read (tables db g)) = read (tables db g) i :=
        prior_exec db g i
      cases hpr : prior g i with
      | join k p a b =>
        dsimp only
        cases hwa : read (tabulate rowWidthProperty.derive g) a with
        | none => rfl
        | some wl =>
          dsimp only
          cases hL : ProjectionPushExpr.leftPush? k es wl with
          | some pair =>
            rcases pair with ⟨computed, restore⟩
            obtain ⟨hk, hpush⟩ := ProjectionPushExpr.leftPush?_spec hL
            change ((joinRows k
                (ProjectionPushExpr.shiftRightPred wl computed.length p)
                ((read (tables db g) a).map (project (identityExprs wl ++ computed)))
                (read (tables db g) b) none).filter
                (test (ProjectionPushExpr.shiftRightPred wl computed.length q))).map
                (project restore) =
              ((read (tables db g) i).filter (test q)).map (project es)
            rw [← hchild, hpr]
            exact ProjectionPushExpr.calc_joinRows_pushLeft k hk q p
              (read (tables db g) a) (read (tables db g) b) wl es computed restore
              (rowWidthProperty.correct db trivial g a wl hwa) hpush
          | none =>
            dsimp only
            cases hwb : read (tabulate rowWidthProperty.derive g) b with
            | none => rfl
            | some wr =>
              dsimp only
              cases hR : ProjectionPushExpr.rightPush? k wl wr es with
              | none => rfl
              | some pair =>
                rcases pair with ⟨computed, restore⟩
                obtain ⟨hk, hpush⟩ := ProjectionPushExpr.rightPush?_spec hR
                change ((joinRows k (ProjectionPushExpr.capPred (wl + wr) p)
                    (read (tables db g) a)
                    ((read (tables db g) b).map
                      (project (identityExprs wr ++ computed))) none).filter
                    (test (ProjectionPushExpr.capPred (wl + wr) q))).map
                    (project (restore.map (exprShiftCols wl))) =
                  ((read (tables db g) i).filter (test q)).map (project es)
                rw [← hchild, hpr]
                exact ProjectionPushExpr.calc_joinRows_pushRight k q p
                  (read (tables db g) a) (read (tables db g) b) wl wr es computed restore
                  (rowWidthProperty.correct db trivial g a wl hwa)
                  (rowWidthProperty.correct db trivial g b wr hwb) hk hpush
      | _ => rfl
    | _ => rfl

/-- Certified `Rule` for `proj.expr-pushdown`: pushes nontrivial computed expressions below
    a join to the input where their arguments are available (left for inner/left/semi/anti;
    right for inner/right), guarded by certified widths. -/
def PushExprTopicRule : Rule :=
  .ofExpansion
    ⟨"proj.expr-pushdown", "projection", [.explore], 45,
      fun
        | .project es _ | .calc _ es _ => es.any (fun e => e.size > 1)
        | _ => false⟩
    pushExprExpansion

end DAG
end SummonDB
