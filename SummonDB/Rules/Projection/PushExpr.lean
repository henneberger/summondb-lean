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

end ProjectionPushExpr

namespace DAG

/-- Certified `Expansion` pushing nontrivial left-only computed expressions (`e.size > 1`)
    below an inner join for left-only projections (`.project` and `.calc`), guarded by
    certified `rowWidthProperty` on the left join input. -/
def pushExprExpansion : Expansion where
  apply g n := match n with
    | .project es i =>
      match prior g i with
      | .join .inner p a b =>
        match read (tabulate rowWidthProperty.derive g) a with
        | some wl =>
          match ProjectionPushExpr.pushableComputed? wl es with
          | some (computed, restore) =>
            let leftProj := identityExprs wl ++ computed
            let p' := ProjectionPushExpr.shiftRightPred wl computed.length p
            ⟨[.project restore 0, .join .inner p' 0 (b + 1), .project leftProj a], 0⟩
          | none => .keep n
        | none => .keep n
      | _ => .keep n
    | .calc q es i =>
      match prior g i with
      | .join .inner p a b =>
        match read (tabulate rowWidthProperty.derive g) a with
        | some wl =>
          match ProjectionPushExpr.pushableComputed? wl es with
          | some (computed, restore) =>
            let leftProj := identityExprs wl ++ computed
            let p' := ProjectionPushExpr.shiftRightPred wl computed.length p
            let q' := ProjectionPushExpr.shiftRightPred wl computed.length q
            ⟨[.calc q' restore 0, .join .inner p' 0 (b + 1), .project leftProj a], 0⟩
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
        cases k with
        | inner =>
          dsimp only
          cases hwa : read (tabulate rowWidthProperty.derive g) a with
          | none => rfl
          | some wl =>
            dsimp only
            cases hpush : ProjectionPushExpr.pushableComputed? wl es with
            | none => rfl
            | some pair =>
              rcases pair with ⟨computed, restore⟩
              change (joinRows .inner (ProjectionPushExpr.shiftRightPred wl computed.length p)
                  ((read (tables db g) a).map (project (identityExprs wl ++ computed)))
                  (read (tables db g) b) none).map (project restore) =
                (read (tables db g) i).map (project es)
              rw [← hchild, hpr]
              exact ProjectionPushExpr.project_joinRows_inner_pushLeft p
                (read (tables db g) a) (read (tables db g) b) wl es computed restore
                (rowWidthProperty.correct db trivial g a wl hwa) hpush
        | _ => rfl
      | _ => rfl
    | «calc» q es i =>
      dsimp only
      have hchild : (prior g i).exec db (read (tables db g)) = read (tables db g) i :=
        prior_exec db g i
      cases hpr : prior g i with
      | join k p a b =>
        cases k with
        | inner =>
          dsimp only
          cases hwa : read (tabulate rowWidthProperty.derive g) a with
          | none => rfl
          | some wl =>
            dsimp only
            cases hpush : ProjectionPushExpr.pushableComputed? wl es with
            | none => rfl
            | some pair =>
              rcases pair with ⟨computed, restore⟩
              change ((joinRows .inner (ProjectionPushExpr.shiftRightPred wl computed.length p)
                  ((read (tables db g) a).map (project (identityExprs wl ++ computed)))
                  (read (tables db g) b) none).filter
                  (test (ProjectionPushExpr.shiftRightPred wl computed.length q))).map
                  (project restore) =
                ((read (tables db g) i).filter (test q)).map (project es)
              rw [← hchild, hpr]
              exact ProjectionPushExpr.calc_joinRows_inner_pushLeft q p
                (read (tables db g) a) (read (tables db g) b) wl es computed restore
                (rowWidthProperty.correct db trivial g a wl hwa) hpush
        | _ => rfl
      | _ => rfl
    | _ => rfl

/-- Certified `Rule` for `proj.expr-pushdown`: pushes nontrivial left-only computed
    expressions below an inner join for left-only projections using certified width guards. -/
def PushExprTopicRule : Rule :=
  .ofExpansion
    ⟨"proj.expr-pushdown", "projection", [.explore], 45,
      fun
        | .project es _ | .calc _ es _ => es.any (fun e => e.size > 1)
        | _ => false⟩
    pushExprExpansion

end DAG
end SummonDB
