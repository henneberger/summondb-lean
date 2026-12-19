import SummonDB.Catalog.Types

namespace SummonDB.Standard

def absolute : Unary where
  eval x := x.natAbs
  idempotent := some ⟨by intro x; simp⟩

def addition : Binary where
  eval p := p.1 + p.2
  commutative := some ⟨Int.add_comm⟩
  associative := some ⟨Int.add_assoc⟩
  identity := some ⟨0, by intro x; simp⟩

def multiply : Binary where
  eval p := p.1 * p.2
  commutative := some ⟨Int.mul_comm⟩
  associative := some ⟨Int.mul_assoc⟩
  identity := some ⟨1, by intro x; simp⟩
  absorbing := some ⟨0, by intro x; simp⟩

def update (acc : Nat × Int) (x : Int) := (acc.1+1, acc.2+x)

theorem summary (xs : List Int) (n : Nat) (s : Int) :
    xs.foldl update (n,s) = (n+xs.length, s+xs.sum) := by
  induction xs generalizing n s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, update, ih]
    simp [Int.add_assoc]
    omega

def summaryMerge : Merge (Nat × Int) (0,0) update where
  combine a b := (a.1 + b.1, a.2 + b.2)
  sound := by
    intro xs ys
    rw [List.foldl_append, summary xs, summary ys, summary ys]
    simp

def numeric (finish : Nat × Int → Option ℚ) : AggregateDef where
  State := Nat × Int
  init := (0,0)
  update := update
  finish := finish
  spec xs := finish (xs.length, xs.sum)
  sound := by intro xs; simp [summary]
  merge := some summaryMerge

def count := numeric fun a => some a.1
def sum := numeric fun a => some a.2
def avg := numeric fun a => if a.1 = 0 then none else some ((a.2 : ℚ) / a.1)

def catalog : Catalog where
  unary := [⟨"abs", absolute⟩]
  binary := [⟨"add", addition⟩, ⟨"mul", multiply⟩]
  comparisons := [⟨"gt", {eval := fun p => decide (p.1 > p.2)}⟩,
                  ⟨"eq", {eval := fun p => decide (p.1 = p.2)}⟩]
  logic := [⟨"and", {eval := fun p => p.1 && p.2}⟩, ⟨"or", {eval := fun p => p.1 || p.2}⟩]
  boolean := [⟨"not", {eval := fun x => !x}⟩]
  aggregates := [⟨"count", count⟩, ⟨"sum", sum⟩, ⟨"avg", avg⟩]
  windows := [⟨"row_number", {eval := fun p => (p.2.1 : Int) + 1}⟩]

end SummonDB.Standard
