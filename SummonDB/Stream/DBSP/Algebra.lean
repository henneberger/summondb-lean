import SummonDB.Stream.Updates.Delta

namespace SummonDB.Stream.DBSP

/-- Lightweight additive commutative group class (zero-Mathlib). -/
class AddCommGroup (A : Type) extends Zero A, Add A, Neg A, Sub A where
  add_assoc : ∀ a b c : A, a + b + c = a + (b + c)
  zero_add : ∀ a : A, 0 + a = a
  add_zero : ∀ a : A, a + 0 = a
  add_comm : ∀ a b : A, a + b = b + a
  neg_add_cancel : ∀ a : A, -a + a = 0
  sub_eq_add_neg : ∀ a b : A, a - b = a + -b

private theorem add_sub_cancel_left' {A : Type} [AddCommGroup A] (a b : A) :
    a + (b - a) = b := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.add_comm b (-a), ← AddCommGroup.add_assoc,
    AddCommGroup.add_comm a (-a), AddCommGroup.neg_add_cancel, AddCommGroup.zero_add]

private theorem add_sub_cancel_right' {A : Type} [AddCommGroup A] (a b : A) :
    a + b - a = b := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.add_comm a b, AddCommGroup.add_assoc,
    AddCommGroup.add_comm a (-a), AddCommGroup.neg_add_cancel, AddCommGroup.add_zero]

/-- The image of executable deltas, inheriting the pointwise additive group laws. -/
abbrev Bag := { f : Row → Int // ∃ d : Delta, Delta.weight d = f }

instance : Zero Bag := ⟨⟨fun _ => 0, [], rfl⟩⟩
instance : Add Bag := ⟨fun a b => ⟨fun r => a.val r + b.val r, by
  rcases a with ⟨fa, da, rfl⟩
  rcases b with ⟨fb, db, rfl⟩
  exact ⟨Delta.add da db, funext (Delta.weight_add da db)⟩⟩⟩
instance : Neg Bag := ⟨fun a => ⟨fun r => -a.val r, by
  rcases a with ⟨fa, da, rfl⟩
  exact ⟨Delta.neg da, funext (Delta.weight_neg da)⟩⟩⟩
instance : Sub Bag := ⟨fun a b => ⟨fun r => a.val r - b.val r, by
  rcases a with ⟨fa, da, rfl⟩
  rcases b with ⟨fb, db, rfl⟩
  exact ⟨Delta.sub da db, funext (Delta.weight_sub da db)⟩⟩⟩

instance : AddCommGroup Bag where
  add_assoc _ _ _ := Subtype.ext (funext fun _ => Int.add_assoc _ _ _)
  zero_add _ := Subtype.ext (funext fun _ => Int.zero_add _)
  add_zero _ := Subtype.ext (funext fun _ => Int.add_zero _)
  add_comm _ _ := Subtype.ext (funext fun _ => Int.add_comm _ _)
  neg_add_cancel _ := Subtype.ext (funext fun _ => Int.add_left_neg _)
  sub_eq_add_neg _ _ := Subtype.ext (funext fun _ => Int.sub_eq_add_neg)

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
  | zero => exact add_sub_cancel_left' a (x 0)
  | succ n ih =>
    rw [integrate, ih]
    exact add_sub_cancel_left' (x n) (x (n + 1))

@[simp] theorem diff_integrate (a : A) (d : Signal A) : diff a (integrate a d) = d := by
  funext n
  cases n with
  | zero => exact add_sub_cancel_right' a (d 0)
  | succ n => exact add_sub_cancel_right' (integrate a d n) (d (n + 1))

def incremental (f : Signal A → Signal B) (a : A) (b : B) (d : Signal A) : Signal B :=
  diff b (f (integrate a d))

theorem chain (f : Signal A → Signal B) (g : Signal B → Signal C) (a : A) (b : B) (c : C) :
    incremental (g ∘ f) a c = incremental g b c ∘ incremental f a b := by
  funext d
  simp [incremental]

end SummonDB.Stream.DBSP
