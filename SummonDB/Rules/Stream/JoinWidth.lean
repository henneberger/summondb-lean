import SummonDB.Metadata.Width
import SummonDB.Rules.Predicate.Remap
import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

/-- Strict upper bound on column indices referenced by an expression (`0` if none). -/
def exprWidthBound : Expr → Nat
  | .abs x => exprWidthBound x
  | .lit _ => 0
  | .col i => i + 1
  | .add a b | .mul a b | .call _ a b => max (exprWidthBound a) (exprWidthBound b)

/-- Strict upper bound on column indices referenced by a predicate (`0` if none). -/
def predWidthBound : Pred → Nat
  | .const _ | .unknown => 0
  | .isNull a => exprWidthBound a
  | .notDistinct a b | .gt a b | .eq a b => max (exprWidthBound a) (exprWidthBound b)
  | .and a b | .or a b => max (predWidthBound a) (predWidthBound b)
  | .neg p => predWidthBound p

/-- Prefix column projection keeping columns `0 .. k - 1`. -/
def prefixCols (k : Nat) : List Expr :=
  (List.range k).map Expr.col

theorem exprColsBelow_of_widthBound_le (w : Nat) :
    ∀ e : Expr, exprWidthBound e ≤ w → exprColsBelow w e = true
  | .abs x, h => exprColsBelow_of_widthBound_le w x h
  | .lit _, _ => rfl
  | .col i, h => decide_eq_true (by simp [exprWidthBound] at h; omega)
  | .add a b, h => by
    simp only [exprWidthBound, Nat.max_le] at h
    simp [exprColsBelow, exprColsBelow_of_widthBound_le w a h.1,
      exprColsBelow_of_widthBound_le w b h.2]
  | .call builtin a b, h => by
    simp only [exprWidthBound, Nat.max_le] at h
    simp [exprColsBelow, exprColsBelow_of_widthBound_le w a h.1,
      exprColsBelow_of_widthBound_le w b h.2]
  | .mul a b, h => by
    simp only [exprWidthBound, Nat.max_le] at h
    simp [exprColsBelow, exprColsBelow_of_widthBound_le w a h.1,
      exprColsBelow_of_widthBound_le w b h.2]

theorem predColsBelow_of_widthBound_le (w : Nat) :
    ∀ p : Pred, predWidthBound p ≤ w → predColsBelow w p = true
  | .const _, _ | .unknown, _ => rfl
  | .isNull a, h => exprColsBelow_of_widthBound_le w a h
  | .notDistinct a b, h | .gt a b, h | .eq a b, h => by
    simp only [predWidthBound, Nat.max_le] at h
    simp [predColsBelow, exprColsBelow_of_widthBound_le w a h.1,
      exprColsBelow_of_widthBound_le w b h.2]
  | .and a b, h | .or a b, h => by
    simp only [predWidthBound, Nat.max_le] at h
    simp [predColsBelow, predColsBelow_of_widthBound_le w a h.1,
      predColsBelow_of_widthBound_le w b h.2]
  | .neg p, h => predColsBelow_of_widthBound_le w p h

theorem atCol_project_prefixCols (k : Nat) (b : Row) {idx : Nat} (h : idx < k) :
    Row.atCol (project (prefixCols k) b) idx = Row.atCol b idx := by
  unfold project prefixCols Row.atCol
  rw [List.map_map]
  have hlen : idx < ((List.range k).map (Expr.eval b ∘ Expr.col)).length := by
    simp [h]
  rw [List.getElem?_eq_getElem hlen]
  simp [List.getElem_map, List.getElem_range, Expr.eval, Row.atCol]

theorem atCol_append_prefixCols (a b : Row) (k c : Nat) (hc : c < a.length + k) :
    Row.atCol (a ++ project (prefixCols k) b) c = Row.atCol (a ++ b) c := by
  by_cases hca : c < a.length
  · simp [Row.atCol, List.getElem?_append_left hca]
  · have hge : a.length ≤ c := Nat.le_of_not_lt hca
    have hlt : c - a.length < k := by omega
    simp only [Row.atCol, List.getElem?_append_right hge]
    exact atCol_project_prefixCols k b hlt

theorem expr_eval_append_prefixCols (a b : Row) (k : Nat) :
    ∀ e : Expr, exprColsBelow (a.length + k) e = true →
      e.eval (a ++ project (prefixCols k) b) = e.eval (a ++ b)
  | .abs x, h => by simp [Expr.eval, expr_eval_append_prefixCols a b k x h]
  | .lit _, _ => rfl
  | .col c, h => atCol_append_prefixCols a b k c (of_decide_eq_true h)
  | .add x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [Expr.eval, expr_eval_append_prefixCols a b k x h.1,
      expr_eval_append_prefixCols a b k y h.2]
  | .call builtin x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [Expr.eval, expr_eval_append_prefixCols a b k x h.1,
      expr_eval_append_prefixCols a b k y h.2]
  | .mul x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [Expr.eval, expr_eval_append_prefixCols a b k x h.1,
      expr_eval_append_prefixCols a b k y h.2]

theorem pred_eval_append_prefixCols (a b : Row) (k : Nat) :
    ∀ p : Pred, predColsBelow (a.length + k) p = true →
      p.eval (a ++ project (prefixCols k) b) = p.eval (a ++ b)
  | .const _, _ | .unknown, _ => rfl
  | .isNull x, h => by simp [Pred.eval, expr_eval_append_prefixCols a b k x h]
  | .notDistinct x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_prefixCols a b k x h.1,
      expr_eval_append_prefixCols a b k y h.2]
  | .gt x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_prefixCols a b k x h.1,
      expr_eval_append_prefixCols a b k y h.2]
  | .eq x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_prefixCols a b k x h.1,
      expr_eval_append_prefixCols a b k y h.2]
  | .and p q, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, pred_eval_append_prefixCols a b k p h.1,
      pred_eval_append_prefixCols a b k q h.2]
  | .or p q, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, pred_eval_append_prefixCols a b k p h.1,
      pred_eval_append_prefixCols a b k q h.2]
  | .neg p, h => by simp [Pred.eval, pred_eval_append_prefixCols a b k p h]

theorem test_append_prefixCols (a b : Row) (k : Nat) (p : Pred)
    (h : predColsBelow (a.length + k) p = true) :
    test p (a ++ project (prefixCols k) b) = test p (a ++ b) :=
  congrArg Truth.accept (pred_eval_append_prefixCols a b k p h)

private theorem isEmpty_map {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).isEmpty = xs.isEmpty
  | [] => rfl
  | _ :: _ => rfl

/-- Pruning trailing unused right-input columns of a semi-join preserves exact output rows
(including bag multiplicity and order). -/
theorem joinRows_semi_pruneRight (p : Pred) (wl k : Nat) (l r : Table)
    (hl : ∀ a ∈ l, a.length = wl) (hp : predColsBelow (wl + k) p = true) :
    joinRows .semi p l (r.map (project (prefixCols k))) = joinRows .semi p l r := by
  simp only [joinRows, limitRows]
  apply List.filter_congr
  intro a ha
  have hlen : a.length = wl := hl a ha
  rw [List.filter_map, isEmpty_map]
  congr 2
  apply List.filter_congr
  intro b _
  exact test_append_prefixCols a b k p (hlen ▸ hp)

/-- Pruning trailing unused right-input columns of an anti-join preserves exact output rows
(including bag multiplicity and order). -/
theorem joinRows_anti_pruneRight (p : Pred) (wl k : Nat) (l r : Table)
    (hl : ∀ a ∈ l, a.length = wl) (hp : predColsBelow (wl + k) p = true) :
    joinRows .anti p l (r.map (project (prefixCols k))) = joinRows .anti p l r := by
  simp only [joinRows, limitRows]
  apply List.filter_congr
  intro a ha
  have hlen : a.length = wl := hl a ha
  rw [List.filter_map, isEmpty_map]
  congr 1
  apply List.filter_congr
  intro b _
  exact test_append_prefixCols a b k p (hlen ▸ hp)

/-- Compute the narrowed right-input prefix width `k` when both inputs have known row widths
from `rowWidthProperty` and `k < wr` (strict narrowing). -/
def semiAntiPrunedRightWidth (g : Graph) (p : Pred) (i j : Nat) : Option Nat :=
  let widths := tabulate rowWidthProperty.derive g
  match read widths i, read widths j with
  | some wl, some wr =>
    let k := predWidthBound p - wl
    if k < wr then some k else none
  | _, _ => none

private theorem semiAntiPrunedRightWidth_spec (db : DB) (g : Graph) (p : Pred) (i j k : Nat)
    (h : semiAntiPrunedRightWidth g p i j = some k) :
    ∃ wl, (∀ a ∈ read (tables db g) i, a.length = wl) ∧ predColsBelow (wl + k) p = true := by
  unfold semiAntiPrunedRightWidth at h
  cases hwl : read (tabulate rowWidthProperty.derive g) i with
  | none => simp [hwl] at h
  | some wl =>
    cases hwr : read (tabulate rowWidthProperty.derive g) j with
    | none => simp [hwl, hwr] at h
    | some wr =>
      simp only [hwl, hwr] at h
      split at h
      · simp only [Option.some.injEq] at h
        refine ⟨wl, rowWidthProperty.correct db trivial g i wl hwl, ?_⟩
        apply predColsBelow_of_widthBound_le
        omega
      · cases h

/-- Certified `Expansion` pruning trailing unused columns from the right input of a semi-join
or anti-join using `rowWidthProperty` width metadata, requiring strict narrowing. -/
def joinWidthPruneExpansion : Expansion where
  apply g n := match n with
    | .join .semi p i j =>
      match semiAntiPrunedRightWidth g p i j with
      | some k => ⟨[.join .semi p (i + 1) 0, .project (prefixCols k) j], 0⟩
      | none => .keep n
    | .join .anti p i j =>
      match semiAntiPrunedRightWidth g p i j with
      | some k => ⟨[.join .anti p (i + 1) 0, .project (prefixCols k) j], 0⟩
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | join kind p i j =>
      cases kind with
      | semi =>
        dsimp only
        cases hk : semiAntiPrunedRightWidth g p i j with
        | none => rfl
        | some k =>
          obtain ⟨wl, hl, hp⟩ := semiAntiPrunedRightWidth_spec db g p i j k hk
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          exact joinRows_semi_pruneRight p wl k _ _ hl hp
      | anti =>
        dsimp only
        cases hk : semiAntiPrunedRightWidth g p i j with
        | none => rfl
        | some k =>
          obtain ⟨wl, hl, hp⟩ := semiAntiPrunedRightWidth_spec db g p i j k hk
          simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          exact joinRows_anti_pruneRight p wl k _ _ hl hp
      | inner | left _ | right _ | full _ _ => rfl
    | _ => rfl

/-- Certified `Rule` for `stream.join-state-prune`: prunes trailing unused columns from the
right input of semi-joins and anti-joins using width metadata. -/
def JoinWidthTopicRule : Rule :=
  .ofExpansion
    ⟨"stream.join-state-prune", "stream", [.explore], 45,
      fun | .join .semi .. | .join .anti .. => true | _ => false⟩
    joinWidthPruneExpansion

end SummonDB.DAG
