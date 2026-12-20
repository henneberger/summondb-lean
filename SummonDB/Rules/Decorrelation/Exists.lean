import SummonDB.Rules.Decorrelation.Eliminate

namespace SummonDB.Rules.Decorrelation
open DAG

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

private def bypass? (g : Graph) (k : JoinKind) (p : Pred) (j : Nat) : Option Nat :=
  match prior g j with
  | .sort _ 0 f b =>
    if (k = .semi ∨ k = .anti) ∧ canDropExistsSort p f then some b else none
  | _ => none

private theorem bypass_sound (db : DB) (g : Graph) (k : JoinKind) (p : Pred) (j b : Nat)
    (h : bypass? g k p j = some b) (l : Table) (fetch : Option Nat) :
    joinRows k p l (DAG.read (tables db g) b) fetch =
      joinRows k p l (DAG.read (tables db g) j) fetch := by
  unfold bypass? at h
  split at h
  · next keys f child hj =>
    rw [← prior_exec db g j, hj]
    simp at h
    obtain ⟨⟨hk, hf⟩, rfl⟩ := h
    exact stripExistsSort k hk p keys l (DAG.read (tables db g) child) f hf fetch
  · contradiction

def existsLimit : Expansion where
  apply g n := match n with
    | .join k p i j => .keep (.join k p i ((bypass? g k p j).getD j))
    | .correlate k p f i j => .keep (.correlate k p f i ((bypass? g k p j).getD j))
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      dsimp only
      cases h : bypass? g k p j with
      | none => rfl
      | some b => exact bypass_sound db g k p j b h (DAG.read (tables db g) i) none
    | correlate k p f i j =>
      dsimp only
      cases h : bypass? g k p j with
      | none => rfl
      | some b => exact bypass_sound db g k p j b h (DAG.read (tables db g) i) f
    | _ => rfl

end SummonDB.Rules.Decorrelation
