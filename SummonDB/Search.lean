import SummonDB.Cost

namespace SummonDB

/-- Each bit enables one scheduled pass, starting with the low bit. -/
def candidate : List Rule → Plan → Nat → Plan
  | [], t, _ => t
  | r :: rs, t, i => candidate rs (if i % 2 = 0 then t else r.apply t) (i / 2)

theorem candidate_sound (rs : List Rule) (t : Plan) (i : Nat) :
    Equivalent (candidate rs t i) t := by
  induction rs generalizing t i with
  | nil => exact fun _ => rfl
  | cons r rs ih =>
    intro db
    rw [candidate, ih _ _ db]
    split
    · rfl
    · exact r.sound t db

/-- Independent specification of all subsequences, including the empty one. -/
def Reachable : List Rule → Plan → Plan → Prop
  | [], t, u => u = t
  | r :: rs, t, u => Reachable rs t u ∨ Reachable rs (r.apply t) u

theorem covers (rs : List Rule) (t u : Plan) :
    Reachable rs t u ↔ ∃ i < 2 ^ rs.length, candidate rs t i = u := by
  induction rs generalizing t with
  | nil => simp [Reachable, candidate, eq_comm]
  | cons r rs ih =>
    rw [Reachable, ih, ih, List.length_cons, Nat.pow_succ]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨2*i, by omega, by simp [candidate, h]⟩
      · refine ⟨2*i+1, by omega, ?_⟩
        rw [candidate, if_neg (by omega), show (2*i+1)/2 = i by omega, h]
    · rintro ⟨i, hi, h⟩
      rw [candidate] at h
      split at h
      · exact Or.inl ⟨i/2, by omega, h⟩
      · exact Or.inr ⟨i/2, by omega, h⟩

def cheaper (c : Cost) (a b : Plan) := if c b < c a then b else a

/-- Index zero is the unchanged input. Budget counts additional schedules. -/
def best (c : Cost) (f : Nat → Plan) : Nat → Plan
  | 0 => f 0
  | n+1 => cheaper c (best c f n) (f (n+1))

/-- Execute the same comparisons in constant stack space. -/
private def searchLoop (c : Cost) (f : Nat → Plan) (i : Nat) (acc : Plan) : Nat → Plan
  | 0 => acc
  | k+1 => searchLoop c f (i+1) (cheaper c acc (f (i+1))) k

private theorem searchLoop_eq (c : Cost) (f : Nat → Plan) (i k : Nat) :
    searchLoop c f i (best c f i) k = best c f (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [searchLoop, ← best, ih, show i + 1 + k = i + (k + 1) by omega]

private def bestImpl (c : Cost) (f : Nat → Plan) (n : Nat) :=
  searchLoop c f 0 (f 0) n

@[csimp] private theorem best_eq : @best = @bestImpl := by
  funext c f n
  simpa [bestImpl, best] using (searchLoop_eq c f 0 n).symm

theorem best_mem (c : Cost) (f : Nat → Plan) (n : Nat) :
    ∃ i ≤ n, best c f n = f i := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨i, hi, h⟩ := ih
    rw [best, cheaper]
    split
    · exact ⟨_, le_rfl, rfl⟩
    · exact ⟨i, by omega, h⟩

theorem best_le (c : Cost) (f : Nat → Plan) (n i : Nat) (hi : i ≤ n) :
    c (best c f n) ≤ c (f i) := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i
            exact le_rfl
  | succ n ih =>
    rw [best, cheaper]
    by_cases h : i = n+1
    · subst i
      split <;> omega
    · have := ih (by omega)
      split <;> omega

def bounded (c : Cost) (rs : List Rule) (t : Plan) (budget : Nat) :=
  best c (candidate rs t) (min budget (2 ^ rs.length - 1))

def perfect (c : Cost) (rs : List Rule) (t : Plan) :=
  bounded c rs t (2 ^ rs.length - 1)

theorem bounded_sound (c : Cost) (rs : List Rule) (t : Plan) (b : Nat) :
    Equivalent (bounded c rs t b) t := by
  unfold bounded
  obtain ⟨i, _, h⟩ := best_mem c (candidate rs t) (min b (2 ^ rs.length - 1))
  rw [h]
  exact candidate_sound rs t i

theorem bounded_reachable (c : Cost) (rs : List Rule) (t : Plan) (b : Nat) :
    Reachable rs t (bounded c rs t b) := by
  rw [covers]
  obtain ⟨i, hi, h⟩ := best_mem c (candidate rs t) (min b (2 ^ rs.length - 1))
  have : 0 < 2 ^ rs.length := Nat.pow_pos (by decide)
  exact ⟨i, by omega, h.symm⟩

theorem bounded_optimal (c : Cost) (rs : List Rule) (t : Plan) (b i : Nat)
    (hb : i ≤ b) (hi : i < 2 ^ rs.length) :
    c (bounded c rs t b) ≤ c (candidate rs t i) := by
  unfold bounded
  apply best_le
  omega

theorem bounded_le (c : Cost) (rs : List Rule) (t : Plan) (b : Nat) :
    c (bounded c rs t b) ≤ c t := by
  have hz : candidate rs t 0 = t := by
    induction rs with
    | nil => rfl
    | cons _ _ ih => simp [candidate, ih]
  unfold bounded
  exact (best_le c (candidate rs t) _ 0 (Nat.zero_le _)).trans_eq (congrArg c hz)

theorem bounded_mono (c : Cost) (rs : List Rule) (t : Plan) {a b : Nat} (h : a ≤ b) :
    c (bounded c rs t b) ≤ c (bounded c rs t a) := by
  unfold bounded
  obtain ⟨i, hi, he⟩ := best_mem c (candidate rs t) (min a (2 ^ rs.length - 1))
  rw [he]
  apply best_le
  omega

theorem perfect_sound (c : Cost) (rs : List Rule) (t : Plan) :
    Equivalent (perfect c rs t) t := bounded_sound _ _ _ _

theorem perfect_optimal (c : Cost) (rs : List Rule) (t u : Plan)
    (h : Reachable rs t u) : c (perfect c rs t) ≤ c u := by
  obtain ⟨i, hi, rfl⟩ := (covers rs t u).mp h
  unfold perfect bounded
  apply best_le
  omega

end SummonDB
