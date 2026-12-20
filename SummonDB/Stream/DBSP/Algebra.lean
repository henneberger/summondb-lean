import SummonDB.Stream.Updates.Delta
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Pi.Basic

namespace SummonDB.Stream.DBSP

/-- The image of executable deltas, inheriting the pointwise additive group laws. -/
def bags : AddSubgroup (Row → Int) where
  carrier := Set.range Delta.weight
  zero_mem' := ⟨[], rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨Delta.add a b, funext (Delta.weight_add a b)⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨Delta.neg a, funext (Delta.weight_neg a)⟩

abbrev Bag := ↥bags

def net (d : Delta) : Bag := ⟨Delta.weight d, d, rfl⟩

theorem net_eq {a b : Delta} : net a = net b ↔ Delta.Equiv a b :=
  ⟨fun h => congrFun (congrArg Subtype.val h), fun h => Subtype.ext (funext h)⟩

@[simp] theorem net_empty : net [] = 0 := Subtype.ext rfl
@[simp] theorem net_add (a b : Delta) : net (a ++ b) = net a + net b :=
  Subtype.ext (funext (Delta.weight_append a b))
@[simp] theorem net_neg (a : Delta) : net (Delta.neg a) = -net a :=
  Subtype.ext (funext (Delta.weight_neg a))
@[simp] theorem net_sub (a b : Delta) : net (Delta.sub a b) = net a - net b :=
  Subtype.ext (funext (Delta.weight_sub a b))

abbrev Signal (A : Type) := Nat → A

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def delay (initial : A) (x : Signal A) : Signal A
  | 0 => initial
  | n+1 => x n

def diff (initial : A) (x : Signal A) : Signal A :=
  fun n => x n - delay initial x n

def integrate (initial : A) (d : Signal A) : Signal A
  | 0 => initial + d 0
  | n+1 => integrate initial d n + d (n+1)

@[simp] theorem integrate_diff (a : A) (x : Signal A) : integrate a (diff a x) = x := by
  funext n
  induction n with
  | zero => simp [integrate, diff, delay]
  | succ n ih => rw [integrate, ih]; simp [diff, delay]

@[simp] theorem diff_integrate (a : A) (d : Signal A) : diff a (integrate a d) = d := by
  funext n
  cases n <;> simp [diff, delay, integrate]

def incremental (f : Signal A → Signal B) (a : A) (b : B) (d : Signal A) : Signal B :=
  diff b (f (integrate a d))

theorem chain (f : Signal A → Signal B) (g : Signal B → Signal C) (a : A) (b : B) (c : C) :
    incremental (g ∘ f) a c = incremental g b c ∘ incremental f a b := by
  funext d
  simp [incremental]

end SummonDB.Stream.DBSP
