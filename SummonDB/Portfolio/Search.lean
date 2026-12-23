/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Search.lean. -/
import SummonDB.Portfolio.Cost


namespace SummonDB.Portfolio.Compiler.IndexPortfolio
open IndexLoad

abbrev Set := List Nat

structure Config where
  maxBytes : Option Nat := none
  maxWrites : Option Nat := none
  nodes : Nat := 4096
  flink : Bool := false
  robust : Bool := false

structure Result where
  selected : Set
  score : Int
  upper : Int
  visited : Nat
  exhaustive : Bool

def subsets : Set → List Set
  | [] => [[]]
  | i :: xs =>
    let tail := subsets xs
    tail ++ tail.map (i :: ·)

theorem covers {xs ys : Set} (h : ys.Sublist xs) : ys ∈ subsets xs := by
  induction h with
  | slnil => simp [subsets]
  | cons a h ih => exact List.mem_append_left _ ih
  | cons₂ a h ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

def exactChoice (score : Set → Int) (fits : Set → Bool) (xs : Set) :=
  best score [] ((subsets xs).filter fits)

theorem optimal (score : Set → Int) (fits : Set → Bool) (xs ys : Set)
    (sub : ys.Sublist xs) (ok : fits ys = true) :
    score ys ≤ score (exactChoice score fits xs) :=
  (best_step score [] _).2 ys (List.mem_filter.mpr ⟨covers sub,ok⟩)

theorem feasible (score : Set → Int) (fits : Set → Bool) (xs : Set)
    (empty : fits [] = true) : fits (exactChoice score fits xs) = true := by
  have aux (ys : List Set) (a : Set) (ha : fits a = true) (h : ∀ y ∈ ys, fits y = true) :
      fits (best score a ys) = true := by
    induction ys generalizing a with
    | nil => exact ha
    | cons y ys ih =>
      rw [best]
      apply ih
      · split
        · exact h y (by simp)
        · exact ha
      · exact fun z hz => h z (List.mem_cons_of_mem _ hz)
  exact aux _ [] empty fun _ h => (List.mem_filter.mp h).2

/-- Relax count and resource budgets and grant all remaining read paths
for free. The bound requires monotone read benefits and nonnegative costs. -/
theorem relaxation (actual relaxed paid mandatory : Int)
    (reads : actual ≤ relaxed) (writes : mandatory ≤ paid) :
    actual - paid ≤ relaxed - mandatory := by omega

structure Incumbent where
  selected : Set
  value : Int

structure Outcome where
  winner : Incumbent
  upper : Int
  remaining : Nat

def improve (score : Set → Int) (old : Incumbent) (xs : Set) : Incumbent :=
  let v := score xs
  if v > old.value then ⟨xs,v⟩ else old

def close (best : Incumbent) (fuel : Nat) : Outcome := ⟨best,best.value,fuel⟩

/-- Include first. Carry unused work and the best feasible solution from
the first subtree into the second. A cutoff retains its relaxed bound. -/
def branch (fits : Set → Bool) (score : Set → Int) (relax : Set → Set → Int)
    (old : Incumbent) (fuel : Nat) (fixed : Set) : Set → Outcome
  | [] =>
    if fuel == 0 then ⟨old,max old.value (relax fixed []),0⟩
    else close (if fits fixed then improve score old fixed else old) (fuel-1)
  | i :: rest =>
    if !fits fixed then close old (fuel-1)
    else
      let bound := relax fixed (i :: rest)
      if fuel == 0 then ⟨old,max old.value bound,0⟩
      else if bound ≤ old.value then close old (fuel-1)
      else
        let left := branch fits score relax (improve score old fixed) (fuel-1) (fixed ++ [i]) rest
        let right := branch fits score relax left.winner left.remaining fixed rest
        ⟨right.winner,max left.upper right.upper,right.remaining⟩

private theorem leRight {x y z : Int} (h : x ≤ z) : x ≤ max y z := by omega
private theorem leLeft {x y z : Int} (h : x ≤ y) : x ≤ max y z := by omega

/-- The executable search's reported ceiling covers every feasible completion,
including at a budget cutoff, given admissible pruning and relaxation. -/
theorem branch_bound (fits : Set → Bool) (score : Set → Int) (relax : Set → Set → Int)
    (old : Incumbent) (fuel : Nat) (fixed rest ys : Set) (sub : ys.Sublist rest)
    (ok : fits (fixed ++ ys) = true)
    (prune : ∀ a b r, a ++ b = fixed ++ ys → b.Sublist (r : Set) → fits a = true)
    (bound : ∀ a b r, a ++ b = fixed ++ ys → b.Sublist (r : Set) → score (a ++ b) ≤ relax a r) :
    score (fixed ++ ys) ≤ (branch fits score relax old fuel fixed rest).upper := by
  induction sub generalizing fixed fuel old with
  | slnil =>
    rw [branch]
    split
    · exact leRight (bound fixed [] [] rfl (List.Sublist.refl _))
    · simp only [List.append_nil] at ok ⊢
      simp only [ok, if_true, close, improve]
      split <;> (try dsimp) <;> omega
  | @cons l r i h ih =>
    have good := prune fixed l (i::r) rfl (h.cons i)
    have ub := bound fixed l (i::r) rfl (h.cons i)
    rw [branch]
    simp only [good, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact leRight ub
    · split
      · exact Int.le_trans ub (by assumption)
      · exact leRight (ih _ _ _ ok prune bound)
  | @cons₂ l r i h ih =>
    have good := prune fixed (i::l) (i::r) rfl (h.cons₂ i)
    have ub := bound fixed (i::l) (i::r) rfl (h.cons₂ i)
    rw [branch]
    simp only [good, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact leRight ub
    · split
      · exact Int.le_trans ub (by assumption)
      · apply leLeft
        have eq : (fixed ++ [i]) ++ l = fixed ++ i::l := by simp
        rw [← eq] at ok prune bound ⊢
        exact ih _ _ _ ok prune bound

def Valid (fits : Set → Bool) (score : Set → Int) (x : Incumbent) : Prop :=
  fits x.selected = true ∧ score x.selected = x.value

private theorem improved_valid (fits : Set → Bool) (score : Set → Int) (old : Incumbent)
    (xs : Set) (h : Valid fits score old) (ok : fits xs = true) :
    Valid fits score (improve score old xs) := by
  simp only [improve]
  split
  · exact ⟨ok,rfl⟩
  · exact h

theorem branch_valid (fits : Set → Bool) (score : Set → Int) (relax : Set → Set → Int)
    (old : Incumbent) (fuel : Nat) (fixed rest : Set) (h : Valid fits score old) :
    Valid fits score (branch fits score relax old fuel fixed rest).winner := by
  induction rest generalizing fixed fuel old with
  | nil =>
    rw [branch]
    split
    · exact h
    · unfold close
      split
      · exact improved_valid _ _ _ _ h (by assumption)
      · exact h
  | cons i rest ih =>
    rw [branch]
    by_cases ok : fits fixed = true
    · simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact h
      · split
        · exact h
        · exact ih _ _ _ (ih _ _ _ (improved_valid _ _ _ _ h ok))
    · simp [ok, close, h]

def trim (fits : Set → Bool) (score : Set → Int) (xs : Set) : Set :=
  xs.reverse.foldl (fun kept i =>
    let smaller := kept.erase i
    if fits smaller && score smaller == score kept then smaller else kept) xs

/-- All prefixes must satisfy resource and prerequisite checks. The
materialization, if present, is always first in the canonical order. -/
def allowed (fits : Set → Bool) (xs : Set) :=
  (List.range (xs.length+1)).all fun n => fits (xs.take n)

theorem allowed_prefix {fits : Set → Bool} {a b : Set}
    (h : allowed fits (a ++ b) = true) : allowed fits a = true := by
  apply List.all_eq_true.mpr
  intro n hn
  have hn' := List.mem_range.mp hn
  have ht := List.all_eq_true.mp h n (List.mem_range.mpr (by simp; omega))
  rw [List.take_append_of_le_length (by omega : n ≤ a.length)] at ht
  exact ht

def safeBound (limit : Nat) (score : Set → Int) (ceiling : Set → Set → Int) (a rest : Set) :=
  if a.length ≥ limit || rest.isEmpty then score a else ceiling a rest

structure Certificate (order : Set) (fits : Set → Bool) (score : Set → Int) where
  result : Result
  member : result.selected.Sublist order
  feasible : fits result.selected = true
  attained : score result.selected = result.score
  bound : ∀ ys, ys.Sublist order → fits ys = true → score ys ≤ result.upper

private def finish (order : Set) (fits : Set → Bool) (score : Set → Int)
    (empty : fits [] = true) (raw : Set) (upper : Int) (visited : Nat) (exact : Bool)
    (ub : ∀ ys, ys.Sublist order → fits ys = true → score ys ≤ upper) :
    Certificate order fits score :=
  let xs := trim fits score raw
  if h : xs.isSublist order && fits xs && score xs == score raw then
    have ok : xs.isSublist order = true ∧ fits xs = true := by simp only [Bool.and_eq_true] at h; exact h.1
    ⟨⟨xs,score xs,upper,visited,exact⟩,List.isSublist_iff_sublist.mp ok.1,ok.2,rfl,ub⟩
  else if h : raw.isSublist order && fits raw then
    have ok : raw.isSublist order = true ∧ fits raw = true := by simpa only [Bool.and_eq_true] using h
    ⟨⟨raw,score raw,upper,visited,exact⟩,List.isSublist_iff_sublist.mp ok.1,ok.2,rfl,ub⟩
  else
    ⟨⟨[],score [],upper,visited,false⟩,List.nil_sublist _,empty,rfl,ub⟩

/-- Enumerate every subset. Callers with a resource limit should check
the powerset size before entering this path. -/
def exhaustive (xs : Set) (budget : Set → Bool) (score : Set → Int)
    (empty : budget [] = true) : Certificate xs (allowed budget) score :=
  let fits := allowed budget
  let winner := exactChoice score fits xs
  finish xs fits score (by simp [fits,allowed,List.range_succ,empty])
    winner (score winner) (2^xs.length) true (optimal score fits xs)

/-- The relaxation may use exactly the still-available alternatives. Its
proof must cover every feasible subsequence of that remaining search space. -/
def solveWith (xs : Set) (nodes limit : Nat) (budget : Set → Bool) (score : Set → Int) (ceiling : Set → Set → Int)
    (empty : budget [] = true)
    (size : ∀ ys, budget ys = true → ys.length ≤ limit)
    (cap : ∀ a b r, b.Sublist r → budget (a ++ b) = true → score (a ++ b) ≤ ceiling a r) (smallExact := true) :
    Certificate xs (allowed budget) score :=
  let fits := allowed budget
  have nil : fits [] = true := by simp [fits,allowed,List.range_succ,empty]
  if smallExact && xs.length ≤ 12 && 2^xs.length ≤ nodes then
    exhaustive xs budget score empty
  else
    let warm := min (nodes / 4) xs.length
    let seed := (xs.take warm).foldl (fun old i =>
      let next := old.selected ++ [i]
      if fits next then improve score old next else old) (Incumbent.mk [] (score []))
    let relax := safeBound limit score ceiling
    let out := branch fits score relax seed (nodes-warm) [] xs
    finish xs fits score nil out.winner.selected out.upper (nodes-out.remaining) false (by
      intro ys sub ok
      have valid : budget ys = true := by
        simpa using List.all_eq_true.mp ok ys.length (List.mem_range.mpr (by omega))
      apply branch_bound fits score relax seed (nodes-warm) [] xs ys sub ok
      · intro a b _ eq _
        apply allowed_prefix (b := b)
        rw [eq]
        exact ok
      · intro a b r eq sb
        change a ++ b = ys at eq
        rw [← eq] at valid
        have len := size _ valid
        simp only [relax,safeBound]
        split
        · have lr := sb.length_le
          have hb : b = [] := by
            rename_i h
            simp at h
            simp only [List.length_append] at len
            rcases h with h | h
            · exact List.length_eq_zero_iff.mp (by omega)
            · subst r; simpa using lr
          simp [hb]
        · exact cap a b r sb valid)

def solve (xs : Set) (nodes limit : Nat) (budget : Set → Bool) (score ceiling : Set → Int)
    (empty : budget [] = true)
    (size : ∀ ys, budget ys = true → ys.length ≤ limit)
    (cap : ∀ a b, budget (a ++ b) = true → score (a ++ b) ≤ ceiling a) :
    Certificate xs (allowed budget) score :=
  solveWith xs nodes limit budget score (fun a _ => ceiling a) empty size
    (fun a b _ _ => cap a b)

theorem Certificate.optimal {order : Set} {fits : Set → Bool} {score : Set → Int}
    (c : Certificate order fits score) (closed : c.result.upper = c.result.score)
    (ys : Set) (sub : ys.Sublist order) (ok : fits ys = true) :
    score ys ≤ score c.result.selected := by
  rw [c.attained, ← closed]
  exact c.bound ys sub ok

end SummonDB.Portfolio.Compiler.IndexPortfolio

namespace SummonDB.Portfolio.Factorization.Search
export Compiler.IndexPortfolio (subsets covers exactChoice optimal feasible solveWith solve Certificate Result branch branch_bound branch_valid allowed)
end SummonDB.Portfolio.Factorization.Search
