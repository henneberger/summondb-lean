import SummonDB.Rules.Decorrelation.Eliminate
import SummonDB.Rules.Predicate.Remap

namespace SummonDB.Rules.Decorrelation
open DAG

/-- A sort with no fetch is always removable under an existence test (row order does not
matter); a positive constant fetch is removable when the join predicate is constantly true.
`LIMIT 0` and non-zero `OFFSET` are never removable. -/
def canDropExistsSort (p : Pred) : Option Nat → Bool
  | none => true
  | some 0 => false
  | some (_+1) => p == .const true

private theorem sorted_exists (p : Pred) (keys : List SortKey) (r : Table) (a : Row)
    (f : Option Nat) (hf : canDropExistsSort p f) :
    ((limitRows f (orderRows keys r)).filter (fun b => test p (a ++ b))).isEmpty =
      (r.filter (fun b => test p (a ++ b))).isEmpty := by
  have h : BagEq (orderRows keys r) r := orderRows_perm keys r
  cases f with
  | none => exact (BagEq.filter _ h).isEmpty_eq
  | some n =>
    cases n with
    | zero => contradiction
    | succ n =>
      have hp : p = .const true := eq_of_beq hf
      subst p
      simp only [test, Pred.eval, Truth.accept, Option.getD, List.filter_true, limitRows_succ_isEmpty]
      exact h.isEmpty_eq

theorem stripExistsSort (k : JoinKind) (hk : k = .semi ∨ k = .anti)
    (p : Pred) (keys : List SortKey) (l r : Table) (f : Option Nat)
    (hf : canDropExistsSort p f) (fetch : Option Nat) :
    joinRows k p l r fetch = joinRows k p l (limitRows f (orderRows keys r)) fetch := by
  have he (a : Row) :
      (limitRows fetch ((limitRows f (orderRows keys r)).filter (fun b => test p (a ++ b)))).isEmpty =
        (limitRows fetch (r.filter (fun b => test p (a ++ b)))).isEmpty := by
    cases fetch with
    | none => exact sorted_exists p keys r a f hf
    | some n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [limitRows_succ_isEmpty, limitRows_succ_isEmpty, sorted_exists p keys r a f hf]
  rcases hk with rfl | rfl <;> simp only [joinRows, he]

/-! ## Generalizations of the positive-fetch guard

Two further conditions make a positive `LIMIT n` (`n ≥ 1`) removable under an existence test
even when `p` is not the constant true predicate:

1. `p` can only inspect columns of the outer row (`predColsBelow w p` for the certified outer
   row width `w`). Then `test p (a ++ b)` is independent of the inner row, so trimming the
   inner table to its first `n ≥ 1` rows cannot change whether any row matches.
2. Certified upper bound: if the inner input to the sort has at most `n` rows (`fitsLimit`),
   the `LIMIT n` truncates nothing and the sort is removable by permutation for arbitrary `p`.
-/

private theorem isEmpty_filter_const (c : Bool) (xs : Table) :
    (xs.filter (fun _ => c)).isEmpty = (xs.isEmpty || !c) := by
  cases c <;> simp

/-- Emptiness of a filtered positive-fetch sort does not depend on the fetch when the test
does not depend on the inner row. -/
private theorem sorted_exists_const (p : Pred) (keys : List SortKey) (r : Table) (a : Row)
    (n : Nat) (hconst : ∀ b, test p (a ++ b) = test p a) :
    ((limitRows (some (n + 1)) (orderRows keys r)).filter (fun b => test p (a ++ b))).isEmpty =
      (r.filter (fun b => test p (a ++ b))).isEmpty := by
  have h : BagEq (orderRows keys r) r := orderRows_perm keys r
  have hq : ∀ xs : Table,
      (xs.filter (fun b => test p (a ++ b))).isEmpty = (xs.isEmpty || !(test p a)) := by
    intro xs
    have hc : xs.filter (fun b => test p (a ++ b)) = xs.filter (fun _ => test p a) :=
      List.filter_congr (fun b _ => hconst b)
    rw [hc]
    exact isEmpty_filter_const (test p a) xs
  rw [hq, hq, limitRows_succ_isEmpty, BagEq.isEmpty_eq h]

/-- Removal of a `LIMIT n` (`n ≥ 1`) over the inner side of an existence test when the
predicate is constant across inner rows (in particular when it only references outer columns). -/
theorem stripExistsSortConst (k : JoinKind) (hk : k = .semi ∨ k = .anti)
    (p : Pred) (keys : List SortKey) (l r : Table) (f : Option Nat)
    (hf : f = none ∨ ∃ n, f = some (n + 1) ∧ ∀ a ∈ l, ∀ b, test p (a ++ b) = test p a)
    (fetch : Option Nat) :
    joinRows k p l r fetch = joinRows k p l (limitRows f (orderRows keys r)) fetch := by
  have he (a : Row) (ha : a ∈ l) :
      (limitRows fetch ((limitRows f (orderRows keys r)).filter (fun b => test p (a ++ b)))).isEmpty =
        (limitRows fetch (r.filter (fun b => test p (a ++ b)))).isEmpty := by
    have h : ((limitRows f (orderRows keys r)).filter (fun b => test p (a ++ b))).isEmpty =
        (r.filter (fun b => test p (a ++ b))).isEmpty := by
      rcases hf with h | ⟨n, h, hc⟩
      · subst h
        exact (BagEq.filter (fun b => test p (a ++ b)) (orderRows_perm keys r)).isEmpty_eq
      · rw [h]
        exact sorted_exists_const p keys r a n (hc a ha)
    cases fetch with
    | none => exact h
    | some m =>
      cases m with
      | zero => rfl
      | succ m =>
        rw [limitRows_succ_isEmpty, limitRows_succ_isEmpty]
        exact h
  rcases hk with rfl | rfl <;> simp only [joinRows] <;>
    apply List.filter_congr <;> intro a ha <;> simp only [he a ha]

/-- A positive `LIMIT n` whose inner input has at most `n` rows truncates nothing. -/
theorem stripExistsSortNoTruncate (k : JoinKind) (hk : k = .semi ∨ k = .anti)
    (p : Pred) (keys : List SortKey) (l r : Table) (n : Nat) (h : r.length ≤ n)
    (fetch : Option Nat) :
    joinRows k p l r fetch = joinRows k p l (limitRows (some n) (orderRows keys r)) fetch := by
  have hle : (orderRows keys r).length ≤ n := by
    rw [(orderRows_perm keys r).length_eq]; exact h
  rw [limitRows_of_length_le hle]
  exact stripExistsSort k hk p keys l r none rfl fetch

/-- Width-aware predicate check for removing a limited sort from the inner side of an
existence test: an outer-only predicate is constant on inner rows. Falls back to the
constant-true predicate check when the outer width is unknown. -/
def canDropExistsSortWidth (p : Pred) (w : Option Nat) (f : Option Nat) : Bool :=
  match f with
  | none => true
  | some 0 => false
  | some (_ + 1) =>
    match w with
    | some w => predColsBelow w p
    | none => p == .const true

/-- The inner sort input is certified to contain at most `n` rows, so `LIMIT n` truncates
nothing and the sort can be removed for arbitrary predicates. -/
private def fitsLimit (g : Graph) (b : Nat) (f : Option Nat) : Bool :=
  match f with
  | none => true
  | some n =>
    match (DAG.read (tabulate (cardProperty TableBounds.none).derive g) b).upper with
    | some u => decide (u ≤ n)
    | none => false

private theorem fitsLimit_bound (db : DB) (g : Graph) (b n : Nat)
    (h : fitsLimit g b (some n) = true) :
    (DAG.read (tables db g) b).length ≤ n := by
  unfold fitsLimit at h
  dsimp only at h
  cases hu : (DAG.read (tabulate (cardProperty TableBounds.none).derive g) b).upper with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu] at h
    have hle : u ≤ n := of_decide_eq_true h
    have hcard := (cardProperty TableBounds.none).correct db (TableBounds.holds_none db) g b
    exact Nat.le_trans (hcard.2 u hu) hle

private def bypass? (g : Graph) (k : JoinKind) (p : Pred) (w : Option Nat) (j : Nat) :
    Option Nat :=
  match prior g j with
  | .sort _ 0 f b =>
    if (k = .semi ∨ k = .anti) ∧
        (canDropExistsSortWidth p w f || fitsLimit g b f) then some b else none
  | _ => none

private theorem bypass_sound (db : DB) (g : Graph) (k : JoinKind) (p : Pred) (i j b : Nat)
    (w : Option Nat) (hw : DAG.read (tabulate rowWidthProperty.derive g) i = w)
    (h : bypass? g k p w j = some b) (fetch : Option Nat) :
    joinRows k p (DAG.read (tables db g) i) (DAG.read (tables db g) b) fetch =
      joinRows k p (DAG.read (tables db g) i) (DAG.read (tables db g) j) fetch := by
  unfold bypass? at h
  split at h
  · next keys f child hj =>
    rw [← prior_exec db g j, hj]
    simp only [Node.exec, List.drop_zero]
    split at h
    · next hboth =>
      simp only [Option.some.injEq] at h
      subst h
      rcases hboth with ⟨hk, hboth⟩
      rcases (Bool.or_eq_true _ _).mp hboth with hf | hf
      · -- outer-only / constant-true predicate (or no fetch)
        have hl : ∀ a ∈ DAG.read (tables db g) i, ∀ w', w = some w' → a.length = w' := by
          intro a ha w' hw'
          rw [← hw] at hw'
          exact rowWidthProperty.correct db trivial g i w' hw' a ha
        have hspec : f = none ∨ ∃ n, f = some (n + 1) ∧
            ∀ a ∈ DAG.read (tables db g) i, ∀ b, test p (a ++ b) = test p a := by
          cases f with
          | none => exact .inl rfl
          | some n =>
            cases n with
            | zero => simp [canDropExistsSortWidth] at hf
            | succ n =>
              refine .inr ⟨n, rfl, fun a ha b => ?_⟩
              cases w with
              | none =>
                have hp : p = .const true := by
                  simpa [canDropExistsSortWidth] using hf
                subst hp
                simp [test, Pred.eval, Truth.accept]
              | some w' =>
                have hpc : predColsBelow w' p = true := by
                  simpa [canDropExistsSortWidth] using hf
                have hlen : a.length = w' := hl a ha w' rfl
                have hlp : predColsBelow a.length p = true := by rw [hlen]; exact hpc
                have := pred_eval_append_left a b p hlp
                simp only [test, this]
        exact stripExistsSortConst k hk p keys (DAG.read (tables db g) i)
          (DAG.read (tables db g) child) f hspec fetch
      · -- certified non-truncating positive fetch
        cases f with
        | none =>
          exact stripExistsSortConst k hk p keys (DAG.read (tables db g) i)
            (DAG.read (tables db g) child) none (.inl rfl) fetch
        | some n =>
          have hfix := fitsLimit_bound db g child n hf
          exact stripExistsSortNoTruncate k hk p keys (DAG.read (tables db g) i)
            (DAG.read (tables db g) child) n hfix fetch
    · cases h
  · cases h

def existsLimit : Expansion where
  apply g n := match n with
    | .join k p i j =>
      let w := DAG.read (tabulate rowWidthProperty.derive g) i
      .keep (.join k p i ((bypass? g k p w j).getD j))
    | .correlate k p f i j =>
      let w := DAG.read (tabulate rowWidthProperty.derive g) i
      .keep (.correlate k p f i ((bypass? g k p w j).getD j))
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      dsimp only
      cases h : bypass? g k p (DAG.read (tabulate rowWidthProperty.derive g) i) j with
      | none => rfl
      | some b => exact bypass_sound db g k p i j b _ rfl h none
    | correlate k p f i j =>
      dsimp only
      cases h : bypass? g k p (DAG.read (tabulate rowWidthProperty.derive g) i) j with
      | none => rfl
      | some b => exact bypass_sound db g k p i j b _ rfl h f
    | _ => rfl

end SummonDB.Rules.Decorrelation
