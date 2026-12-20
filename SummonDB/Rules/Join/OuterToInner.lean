import SummonDB.Semantics.NullLaws
import SummonDB.Metadata.Width
import SummonDB.Rewrite.Pattern

namespace SummonDB.DAG

/-!
# Guarded Outer-Join Reduction (`join.outer-to-inner`, `join.full-to-left`)

Derives NULL-rejection directly from SummonDB's 3-valued predicate semantics (`Pred.eval` / `test`).
Preserves exact surviving row order and multiplicities:

- `RIGHT JOIN (.right lw)` under a filter rejecting NULLs in `[0, lw)` reduces unconditionally
  to `INNER JOIN` (no width precondition needed because `List.replicate lw .null` is prepended).
- `FULL OUTER JOIN (.full lw rw)` under a filter rejecting NULLs in `[0, lw)` reduces
  unconditionally to `LEFT JOIN (.left rw)`.
- `LEFT JOIN (.left rw)` and `FULL OUTER JOIN (.full lw rw)` under a filter rejecting NULLs
  in `[lw, lw + rw)` reduce to `INNER JOIN` / `RIGHT JOIN (.right lw)` whenever every left row
  has width `lw` (certified by `rowWidthProperty` in `Analysis`).
-/

/-- A row has SQL NULL at every column index in `[lo, hi)`. -/
def NullRange (lo hi : Nat) (r : Row) : Prop :=
  ∀ c, lo ≤ c → c < hi → Row.atCol r c = .null

theorem nullRange_prepend (lw : Nat) (b : Row) :
    NullRange 0 lw (List.replicate lw .null ++ b) := by
  intro c _ hlt
  simp only [Row.atCol]
  rw [List.getElem?_append_left (by simp [hlt])]
  simp [hlt]

theorem nullRange_append (a : Row) (rw : Nat) :
    NullRange a.length (a.length + rw) (a ++ List.replicate rw .null) := by
  intro c hlo hhi
  simp only [Row.atCol]
  rw [List.getElem?_append_right hlo]
  have hlt : c - a.length < rw := by omega
  simp [hlt]

/-- Syntactically detects expressions guaranteed to evaluate to `.null` whenever
every column in `[lo, hi)` is `.null`. -/
def exprIsNullInRange (lo hi : Nat) : Expr → Bool
  | .col c => decide (lo ≤ c ∧ c < hi)
  | .lit v => v == .null
  | .abs x => exprIsNullInRange lo hi x
  | .call .. => false
  | .add a b | .mul a b => exprIsNullInRange lo hi a || exprIsNullInRange lo hi b

theorem exprIsNullInRange_sound {lo hi : Nat} {r : Row} (hnull : NullRange lo hi r) :
    ∀ e : Expr, exprIsNullInRange lo hi e = true → e.eval r = .null
  | .col c, h => by
    simp only [exprIsNullInRange, decide_eq_true_eq] at h
    exact hnull c h.1 h.2
  | .lit v, h => by
    simp only [exprIsNullInRange, beq_iff_eq] at h
    exact h
  | .abs x, h => by
    simp only [Expr.eval, exprIsNullInRange_sound hnull x h, Cell.absolute_null]
  | .add a b, h => by
    simp only [exprIsNullInRange, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [Expr.eval, exprIsNullInRange_sound hnull a ha]
    · simp [Expr.eval, exprIsNullInRange_sound hnull b hb]
  | .call _ _ _, h => by cases h
  | .mul a b, h => by
    simp only [exprIsNullInRange, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [Expr.eval, exprIsNullInRange_sound hnull a ha]
    · simp [Expr.eval, exprIsNullInRange_sound hnull b hb]

/-- Syntactically detects predicates guaranteed to fail `test` (`false` or `unknown`)
whenever every column in `[lo, hi)` is `.null`.
Explicitly returns `false` on `isNull`, `notDistinct`, and `neg (notDistinct)` which
can accept NULL-padded rows. -/
def predRejectsNullInRange (lo hi : Nat) : Pred → Bool
  | .const false | .unknown => true
  | .const true | .isNull _ | .notDistinct _ _ => false
  | .eq a b | .gt a b => exprIsNullInRange lo hi a || exprIsNullInRange lo hi b
  | .and a b => predRejectsNullInRange lo hi a || predRejectsNullInRange lo hi b
  | .or a b => predRejectsNullInRange lo hi a && predRejectsNullInRange lo hi b
  | .neg p => match p with
    | .const true | .unknown => true
    | .isNull a => exprIsNullInRange lo hi a
    | .eq a b | .gt a b => exprIsNullInRange lo hi a || exprIsNullInRange lo hi b
    | .neg q => predRejectsNullInRange lo hi q
    | .or a b => predRejectsNullInRange lo hi (.neg a) || predRejectsNullInRange lo hi (.neg b)
    | .and a b => predRejectsNullInRange lo hi (.neg a) && predRejectsNullInRange lo hi (.neg b)
    | .const false | .notDistinct _ _ => false

theorem predRejectsNullInRange_sound {lo hi : Nat} {r : Row} (hnull : NullRange lo hi r) :
    ∀ p : Pred, predRejectsNullInRange lo hi p = true → test p r = false
  | .const false, _ => rfl
  | .unknown, _ => rfl
  | .const true, h | .isNull _, h | .notDistinct _ _, h => by simp [predRejectsNullInRange] at h
  | .eq a b, h => by
    simp only [predRejectsNullInRange, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [test, Pred.eval, exprIsNullInRange_sound hnull a ha]
    · simp [test, Pred.eval, exprIsNullInRange_sound hnull b hb]
  | .gt a b, h => by
    simp only [predRejectsNullInRange, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [test, Pred.eval, exprIsNullInRange_sound hnull a ha]
    · simp [test, Pred.eval, exprIsNullInRange_sound hnull b hb]
  | .and a b, h => by
    simp only [predRejectsNullInRange, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [test_and, predRejectsNullInRange_sound hnull a ha]
    · simp [test_and, predRejectsNullInRange_sound hnull b hb]
  | .or a b, h => by
    simp only [predRejectsNullInRange, Bool.and_eq_true] at h
    simp [Pred.test_or, predRejectsNullInRange_sound hnull a h.1,
      predRejectsNullInRange_sound hnull b h.2]
  | .neg p, h => by
    cases p with
    | const b =>
      cases b
      · simp [predRejectsNullInRange] at h
      · rfl
    | unknown => rfl
    | isNull a =>
      simp only [predRejectsNullInRange] at h
      simp [test, Pred.eval, exprIsNullInRange_sound hnull a h, Truth.neg, Truth.accept]
    | notDistinct _ _ => simp [predRejectsNullInRange] at h
    | eq a b =>
      simp only [predRejectsNullInRange, Bool.or_eq_true] at h
      rcases h with ha | hb
      · simp [test, Pred.eval, exprIsNullInRange_sound hnull a ha]
      · simp [test, Pred.eval, exprIsNullInRange_sound hnull b hb]
    | gt a b =>
      simp only [predRejectsNullInRange, Bool.or_eq_true] at h
      rcases h with ha | hb
      · simp [test, Pred.eval, exprIsNullInRange_sound hnull a ha]
      · simp [test, Pred.eval, exprIsNullInRange_sound hnull b hb]
    | neg q =>
      simp only [predRejectsNullInRange] at h
      simp only [test, Pred.eval_neg_neg]
      exact predRejectsNullInRange_sound hnull q h
    | or a b =>
      simp only [predRejectsNullInRange, Bool.or_eq_true] at h
      simp only [test, Pred.eval_neg_or]
      change test (.and (.neg a) (.neg b)) r = false
      rcases h with ha | hb
      · simp [test_and, predRejectsNullInRange_sound hnull (.neg a) ha]
      · simp [test_and, predRejectsNullInRange_sound hnull (.neg b) hb]
    | and a b =>
      simp only [predRejectsNullInRange, Bool.and_eq_true] at h
      simp only [test, Pred.eval_neg_and]
      change test (.or (.neg a) (.neg b)) r = false
      simp [Pred.test_or, predRejectsNullInRange_sound hnull (.neg a) h.1,
        predRejectsNullInRange_sound hnull (.neg b) h.2]

/-! ## Exact Order-Preserving Outer-Join Reduction Theorems -/

private theorem joinRows_inner_eq_flatMap (p : Pred) (l r : Table) :
    joinRows .inner p l r none =
      l.flatMap fun a => (r.filter fun b => test p (a ++ b)).map (a ++ ·) := by
  simp only [joinRows, List.filter_flatMap, List.filter_map]
  rfl

private theorem extend_some_filter_eq_none (a : Row) (rw : Nat) (hits : Table) (q : Pred)
    (hrej : test q (a ++ List.replicate rw .null) = false) :
    (extend a (some rw) hits).filter (test q) = (extend a none hits).filter (test q) := by
  cases hits with
  | nil => simp [extend, hrej]
  | cons _ _ => rfl

/-- Exact order-preserving `LEFT JOIN` to `INNER JOIN` under a filter rejecting right-padded rows. -/
theorem filter_joinRows_left_eq_inner (rw : Nat) (p q : Pred) (l r : Table)
    (hrej : ∀ a ∈ l, test q (a ++ List.replicate rw .null) = false) :
    (joinRows (.left rw) p l r none).filter (test q) =
      (joinRows .inner p l r none).filter (test q) := by
  rw [joinRows_inner_eq_flatMap]
  simp only [joinRows, limitRows, List.filter_flatMap]
  apply List.flatMap_congr
  intro a ha
  exact extend_some_filter_eq_none a rw _ q (hrej a ha)

/-- Exact order-preserving `RIGHT JOIN` to `INNER JOIN` under a filter rejecting left-padded rows. -/
theorem filter_joinRows_right_eq_inner (lw : Nat) (p q : Pred) (l r : Table)
    (hrej : ∀ b ∈ r, test q (List.replicate lw .null ++ b) = false) :
    (joinRows (.right lw) p l r none).filter (test q) =
      (joinRows .inner p l r none).filter (test q) := by
  rw [joinRows_inner_eq_flatMap]
  simp only [joinRows, limitRows, List.filter_append]
  have hunm : ((r.filter fun b => !(l.any fun a => test p (a ++ b))).map
      (List.replicate lw Cell.null ++ ·)).filter (test q) = [] := by
    rw [List.filter_eq_nil_iff]
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨b, hb, rfl⟩
    simp [hrej b (List.mem_filter.mp hb).1]
  rw [hunm, List.append_nil]
  rfl

/-- Exact order-preserving `FULL OUTER JOIN` to `LEFT JOIN` under a filter rejecting left-padded rows. -/
theorem filter_joinRows_full_eq_left (lw rw : Nat) (p q : Pred) (l r : Table)
    (hrej : ∀ b ∈ r, test q (List.replicate lw .null ++ b) = false) :
    (joinRows (.full lw rw) p l r none).filter (test q) =
      (joinRows (.left rw) p l r none).filter (test q) := by
  simp only [joinRows, limitRows, List.filter_append]
  have hunm : ((r.filter fun b => !(l.any fun a => test p (a ++ b))).map
      (List.replicate lw Cell.null ++ ·)).filter (test q) = [] := by
    rw [List.filter_eq_nil_iff]
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨b, hb, rfl⟩
    simp [hrej b (List.mem_filter.mp hb).1]
  rw [hunm, List.append_nil]

/-- Exact order-preserving `FULL OUTER JOIN` to `RIGHT JOIN` under a filter rejecting right-padded rows. -/
theorem filter_joinRows_full_eq_right (lw rw : Nat) (p q : Pred) (l r : Table)
    (hrej : ∀ a ∈ l, test q (a ++ List.replicate rw .null) = false) :
    (joinRows (.full lw rw) p l r none).filter (test q) =
      (joinRows (.right lw) p l r none).filter (test q) := by
  simp only [joinRows, limitRows, List.filter_append]
  congr 1
  simp only [List.filter_flatMap]
  apply List.flatMap_congr
  intro a ha
  exact extend_some_filter_eq_none a rw _ q (hrej a ha)

/-- Exact order-preserving `FULL OUTER JOIN` to `INNER JOIN` when both padded sides are rejected. -/
theorem filter_joinRows_full_eq_inner (lw rw : Nat) (p q : Pred) (l r : Table)
    (hrejL : ∀ b ∈ r, test q (List.replicate lw .null ++ b) = false)
    (hrejR : ∀ a ∈ l, test q (a ++ List.replicate rw .null) = false) :
    (joinRows (.full lw rw) p l r none).filter (test q) =
      (joinRows .inner p l r none).filter (test q) := by
  rw [filter_joinRows_full_eq_left lw rw p q l r hrejL,
    filter_joinRows_left_eq_inner rw p q l r hrejR]

/-! ## Unconditional FilterRule (`RIGHT → INNER`, `FULL → LEFT`) -/

/-- Unconditional guarded outer-join reduction rule for filters over `RIGHT` and `FULL` joins. -/
def outerToInnerUncondRule : FilterRule where
  match? q
    | .join (.right lw) p i j =>
      if predRejectsNullInRange 0 lw q then
        some [.filter q 0, .join .inner p i j]
      else none
    | .join (.full lw rw) p i j =>
      if predRejectsNullInRange 0 lw q then
        some [.filter q 0, .join (.left rw) p i j]
      else none
    | _ => none
  sound := by
    intro q n out h db g
    cases n with
    | join k p i j =>
      cases k with
      | right lw =>
        simp only at h
        split at h
        · next hrej =>
          simp only [Option.some.injEq] at h
          subst out
          simp only [List.cons_append, List.nil_append, eval, tables_cons, read_cons, Node.exec]
          exact (filter_joinRows_right_eq_inner lw p q _ _ fun b _ =>
            predRejectsNullInRange_sound (nullRange_prepend lw b) q hrej).symm
        · cases h
      | full lw rw =>
        simp only at h
        split at h
        · next hrej =>
          simp only [Option.some.injEq] at h
          subst out
          simp only [List.cons_append, List.nil_append, eval, tables_cons, read_cons, Node.exec]
          exact (filter_joinRows_full_eq_left lw rw p q _ _ fun b _ =>
            predRejectsNullInRange_sound (nullRange_prepend lw b) q hrej).symm
        · cases h
      | inner | semi | anti | left _ => cases h
    | _ => cases h

def outerToInnerUncond : Pass := outerToInnerUncondRule.expand.toPass "outerToInnerUncond"

/-! ## Analysis-Backed Guarded Outer-Join Reduction (`LEFT/RIGHT/FULL → INNER/LEFT/RIGHT`)

Uses certified `rowWidthProperty` from `Analysis` to also reduce `LEFT JOIN` and the right-padded
side of `FULL OUTER JOIN` whenever the left input has a statically certified uniform row width.
-/

private def widthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

private theorem filter_join_result (db : DB) (g : Graph) (q : Pred) (k : JoinKind) (p : Pred)
    (li ri : Nat) :
    Replacement.result ⟨[.filter q 0, .join k p li ri], 0⟩ db g =
      (joinRows k p (read (tables db g) li) (read (tables db g) ri)).filter (test q) := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, read, Node.exec]

/-- Expand `.filter q idx` over an outer join using certified `rowWidthProperty` on `g`. -/
def outerToInnerExpansion : Expansion where
  apply g n := match n with
    | .filter q idx =>
      match prior g idx with
      | .join (.left rw) p i j =>
        match widthAt g i with
        | some lw =>
          if predRejectsNullInRange lw (lw + rw) q then
            ⟨[.filter q 0, .join .inner p i j], 0⟩
          else .keep n
        | none => .keep n
      | .join (.right lw) p i j =>
        if predRejectsNullInRange 0 lw q then
          ⟨[.filter q 0, .join .inner p i j], 0⟩
        else .keep n
      | .join (.full lw rw) p i j =>
        let rejL := predRejectsNullInRange 0 lw q
        let rejR := match widthAt g i with
          | some w => w == lw && predRejectsNullInRange lw (lw + rw) q
          | none => false
        if rejL && rejR then
          ⟨[.filter q 0, .join .inner p i j], 0⟩
        else if rejL then
          ⟨[.filter q 0, .join (.left rw) p i j], 0⟩
        else if rejR then
          ⟨[.filter q 0, .join (.right lw) p i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter q idx =>
      dsimp only
      have hprior : read (tables db g) idx =
          (prior g idx).exec db (read (tables db g)) := (prior_exec db g idx).symm
      cases hp : prior g idx with
      | join k p i j =>
        rw [hp] at hprior
        have hwidth := rowWidthProperty.correct db trivial g i
        cases k with
        | left rw =>
          dsimp only
          cases hw : widthAt g i with
          | none => rfl
          | some lw =>
            dsimp only
            split
            · next hrej =>
              rw [filter_join_result]
              simp only [Node.exec, hprior]
              have hl : ∀ a ∈ read (tables db g) i, a.length = lw := hwidth lw hw
              exact (filter_joinRows_left_eq_inner rw p q _ _ fun a ha => by
                have hnr : NullRange lw (lw + rw) (a ++ List.replicate rw .null) := by
                  rw [← hl a ha]; exact nullRange_append a rw
                exact predRejectsNullInRange_sound hnr q hrej).symm
            · rfl
        | right lw =>
          dsimp only
          split
          · next hrej =>
            rw [filter_join_result]
            simp only [Node.exec, hprior]
            exact (filter_joinRows_right_eq_inner lw p q _ _ fun b _ =>
              predRejectsNullInRange_sound (nullRange_prepend lw b) q hrej).symm
          · rfl
        | full lw rw =>
          dsimp only
          by_cases hL : predRejectsNullInRange 0 lw q = true
          · cases hw : widthAt g i with
            | none =>
              simp only [hL, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
              rw [filter_join_result]
              simp only [Node.exec, hprior]
              exact (filter_joinRows_full_eq_left lw rw p q _ _ fun b _ =>
                predRejectsNullInRange_sound (nullRange_prepend lw b) q hL).symm
            | some w =>
              by_cases hR : (w == lw && predRejectsNullInRange lw (lw + rw) q) = true
              · simp only [Bool.and_eq_true, beq_iff_eq] at hR
                rcases hR with ⟨rfl, hrejR⟩
                simp only [hL, beq_self_eq_true, hrejR, Bool.and_self, ↓reduceIte]
                rw [filter_join_result]
                simp only [Node.exec, hprior]
                have hl : ∀ a ∈ read (tables db g) i, a.length = w := hwidth w hw
                exact (filter_joinRows_full_eq_inner w rw p q _ _
                  (fun b _ => predRejectsNullInRange_sound (nullRange_prepend w b) q hL)
                  (fun a ha => by
                    have hnr : NullRange w (w + rw) (a ++ List.replicate rw .null) := by
                      rw [← hl a ha]; exact nullRange_append a rw
                    exact predRejectsNullInRange_sound hnr q hrejR)).symm
              · simp only [hL, hR, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
                rw [filter_join_result]
                simp only [Node.exec, hprior]
                exact (filter_joinRows_full_eq_left lw rw p q _ _ fun b _ =>
                  predRejectsNullInRange_sound (nullRange_prepend lw b) q hL).symm
          · cases hw : widthAt g i with
            | none =>
              simp [hL]
              rfl
            | some w =>
              by_cases hR : (w == lw && predRejectsNullInRange lw (lw + rw) q) = true
              · simp only [Bool.and_eq_true, beq_iff_eq] at hR
                rcases hR with ⟨rfl, hrejR⟩
                simp only [hL, beq_self_eq_true, hrejR, Bool.and_self, Bool.false_and,
                  ↓reduceIte, Bool.false_eq_true]
                rw [filter_join_result]
                simp only [Node.exec, hprior]
                have hl : ∀ a ∈ read (tables db g) i, a.length = w := hwidth w hw
                exact (filter_joinRows_full_eq_right w rw p q _ _ fun a ha => by
                  have hnr : NullRange w (w + rw) (a ++ List.replicate rw .null) := by
                    rw [← hl a ha]; exact nullRange_append a rw
                  exact predRejectsNullInRange_sound hnr q hrejR).symm
              · simp [hL, hR]
                rfl
        | inner | semi | anti => rfl
      | _ => rfl
    | _ => rfl

def outerToInnerPass : Pass := outerToInnerExpansion.toPass "join.outer-to-inner"

theorem outerToInnerPass_sound (db : DB) (g : Graph) :
    eval db (outerToInnerPass.apply g) = eval db g :=
  outerToInnerPass.sound db g

end SummonDB.DAG
