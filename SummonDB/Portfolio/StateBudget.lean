/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Materialize/StateBudget.lean. -/
import Init

/-! Arithmetic contract for collection allocators.
The specification counts live buffer requests in unbounded natural numbers.
It assumes the allocator pairs each free with one live allocation of that size. -/
namespace SummonDB.Portfolio.Materialize.StateBudget

/-- Test by subtraction so a wrapped sum can never pass the guard. -/
def fits (limit used bytes : UInt64) : Bool :=
  decide (used ≤ limit) && decide (bytes ≤ limit - used)

def reserve (limit used bytes : UInt64) : UInt64 :=
  if fits limit used bytes then used + bytes else used

def release (used bytes : UInt64) : UInt64 :=
  if bytes ≤ used then used - bytes else used

theorem fits_iff (limit used bytes : UInt64) :
    fits limit used bytes = true ↔ used.toNat + bytes.toNat ≤ limit.toNat := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hb⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h] at hb
    rw [UInt64.le_iff_toNat_le] at h
    omega
  · intro h
    have hu : used ≤ limit := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨hu, ?_⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hu]
    omega

theorem reserve_exact (limit used bytes : UInt64) (ok : fits limit used bytes) :
    (reserve limit used bytes).toNat = used.toNat + bytes.toNat := by
  simp only [reserve, if_pos ok, UInt64.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ((fits_iff ..).mp ok) limit.toNat_lt)

theorem reserve_rejected (limit used bytes : UInt64)
    (over : limit.toNat < used.toNat + bytes.toNat) : reserve limit used bytes = used := by
  simp [reserve, fits_iff, Nat.not_le_of_gt over]

theorem release_exact (used bytes : UInt64) (h : bytes.toNat ≤ used.toNat) :
    (release used bytes).toNat + bytes.toNat = used.toNat := by
  have le := UInt64.le_iff_toNat_le.mpr h
  rw [release, if_pos le, UInt64.toNat_sub_of_le _ _ le]
  omega

/-- The single session guard also suffices for the view's counter. A buffer
charged to one owner preserves the exact contribution of every other view. -/
theorem charge_owner (limit total owner bytes : UInt64) (others : Nat)
    (partition : total.toNat = owner.toNat + others) (ok : fits limit total bytes) :
    fits limit owner bytes ∧
    (reserve limit total bytes).toNat = (reserve limit owner bytes).toNat + others := by
  have h := (fits_iff ..).mp ok
  have localOk : fits limit owner bytes := (fits_iff ..).mpr (by omega)
  refine ⟨localOk, ?_⟩
  rw [reserve_exact _ _ _ ok, reserve_exact _ _ _ localOk]
  omega

theorem release_owner (total owner bytes : UInt64) (others : Nat)
    (partition : total.toNat = owner.toNat + others) (live : bytes.toNat ≤ owner.toNat) :
    (release total bytes).toNat = (release owner bytes).toNat + others := by
  have h := release_exact owner bytes live
  have t := release_exact total bytes (by omega)
  omega

/-- A multiset of live buffers represented by a list. Equal sizes retain
multiplicity. A free can remove any occurrence, including out of order. -/
inductive Reachable : UInt64 → UInt64 → List Nat → Prop
  | empty (limit) : Reachable limit 0 []
  | allocate {limit used live} (prev : Reachable limit used live)
      (bytes : UInt64) (ok : fits limit used bytes) :
      Reachable limit (reserve limit used bytes) (bytes.toNat :: live)
  | free {limit used} (bytes : UInt64) (left right : List Nat)
      (prev : Reachable limit used (left ++ bytes.toNat :: right)) :
      Reachable limit (release used bytes) (left ++ right)
  | resize {limit used live} (prev : Reachable limit used live)
      (next : UInt64) (ok : fits next used 0) : Reachable next used live

private theorem remove_buffer (left right : List Nat) (n : Nat) :
    (left ++ n :: right).sum = (left ++ right).sum + n := by
  induction left with
  | nil => simp [Nat.add_comm]
  | cons a xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

/-- Every prefix, including a partially built or abandoned view, has an exact
counter and satisfies the current byte budget. No machine-word wraparound. -/
theorem live_bytes {limit used live} (history : Reachable limit used live) :
    used.toNat = live.sum ∧ live.sum ≤ limit.toNat := by
  induction history with
  | empty => simp
  | allocate _ bytes ok ih =>
    rw [reserve_exact _ _ _ ok, List.sum_cons]
    have h := (fits_iff ..).mp ok
    omega
  | free bytes left right _ ih =>
    rw [remove_buffer] at ih
    have h := release_exact _ bytes (Nat.le.intro (k := (left ++ right).sum)
      (by rw [ih.1, Nat.add_comm]))
    omega
  | resize _ next ok ih =>
    have h := (fits_iff ..).mp ok
    omega

/-- In the absence of transient buffers, this is also the minimum possible
budget. A live set fitting the limit can be built one buffer at a time. -/
theorem capacity_iff (limit : UInt64) (live : List Nat) :
    (∃ used, Reachable limit used live) ↔ live.sum ≤ limit.toNat := by
  constructor
  · rintro ⟨_, h⟩
    exact (live_bytes h).2
  · induction live with
    | nil => exact fun _ => ⟨0, .empty limit⟩
    | cons n rest ih =>
      rw [List.sum_cons]
      intro h
      obtain ⟨used, prev⟩ := ih (by omega)
      have exactSize := (live_bytes prev).1
      have small : n < 2 ^ 64 := by have := limit.toNat_lt; omega
      have repr : (UInt64.ofNat n).toNat = n := by
        change (OfNat.ofNat n : UInt64).toNat = n
        rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt small]
      have ok : fits limit used (UInt64.ofNat n) := by
        rw [fits_iff, repr, exactSize, Nat.add_comm]
        exact h
      exact ⟨_, by simpa only [repr] using prev.allocate (UInt64.ofNat n) ok⟩

end SummonDB.Portfolio.Materialize.StateBudget

namespace SummonDB.Portfolio.Materialize.StateBudget

/-- Observer, staging and retained buffers share the same allocation history.
Classifying a staged allocation as retained does not free any budget. -/
theorem peak_working_set {limit used : UInt64} {live : List Nat}
    (history : Reachable limit used live) (scratch staging retained : List Nat)
    (accounted : live.Perm (scratch ++ staging ++ retained)) :
    scratch.sum + staging.sum + retained.sum = used.toNat ∧
    scratch.sum + staging.sum + retained.sum ≤ limit.toNat := by
  have h := live_bytes history
  have sums : ∀ {a b : List Nat}, a.Perm b → a.sum = b.sum := by
    intro a b p
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  have app (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
    induction a <;> simp_all [Nat.add_assoc]
  rw [sums accounted, app, app] at h
  exact ⟨h.1.symm,h.2⟩

end SummonDB.Portfolio.Materialize.StateBudget
