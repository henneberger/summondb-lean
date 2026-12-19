import Mathlib.Data.Rat.Defs

namespace SummonDB

abbrev Row := List Int
abbrev Table := List Row
abbrev DB := String → Table

structure ColumnStats where
  distinct : Option Nat := none
  lower : Option Int := none
  upper : Option Int := none

structure FunctionEstimates where
  cpu : List ColumnStats → Nat := fun _ => 1
  memory : List ColumnStats → Nat := fun _ => 0
  output : List ColumnStats → ColumnStats := fun _ => {}
  selectivity : List ColumnStats → Option Nat := fun _ => none

structure Named (α : Type u) where
  name : String
  fn : α

/-- A key belongs to a particular overload set, including its semantics. -/
structure Key {α : Type u} (xs : List (Named α)) where
  slot : Fin xs.length

instance {α : Type u} {xs : List (Named α)} : DecidableEq (Key xs) :=
  fun ⟨i⟩ ⟨j⟩ => if h : i = j then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)

instance {α : Type u} {xs : List (Named α)} : Hashable (Key xs) := ⟨fun k => hash k.slot.val⟩

instance {α : Type u} {xs : List (Named α)} : Repr (Key xs) where
  reprPrec k _ := repr (xs.get k.slot).name

def Key.get {α : Type u} {xs : List (Named α)} (k : Key xs) : α := (xs.get k.slot).fn

def resolve {α : Type u} (xs : List (Named α)) (name : String) : Except String (Key xs) :=
  match (List.finRange xs.length).filter (fun i => (xs.get i).name == name) with
  | [i] => .ok ⟨i⟩
  | [] => .error s!"unknown function for this signature: {name}"
  | _ => .error s!"ambiguous function for this signature: {name}"

structure FunctionDef (α β : Type) where
  eval : α → β
  estimates : FunctionEstimates := {}

structure Unary extends FunctionDef Int Int where
  idempotent : Option (PLift (∀ x, eval (eval x) = eval x)) := none
  injective : Option (PLift (Function.Injective eval)) := none
  monotone : Option (PLift (∀ x y, x ≤ y → eval x ≤ eval y)) := none

structure Binary extends FunctionDef (Int × Int) Int where
  commutative : Option (PLift (∀ x y, eval (x,y) = eval (y,x))) := none
  associative : Option (PLift (∀ x y z, eval (eval (x,y),z) = eval (x,eval (y,z)))) := none
  identity : Option {e : Int // ∀ x, eval (x,e) = x ∧ eval (e,x) = x} := none
  absorbing : Option {e : Int // ∀ x, eval (x,e) = e ∧ eval (e,x) = e} := none

/-- A merge is available only with a proof for ordered partitions. -/
structure Merge (σ : Type) (init : σ) (update : σ → Int → σ) where
  combine : σ → σ → σ
  sound : ∀ xs ys : List Int, combine (xs.foldl update init) (ys.foldl update init) =
    (xs ++ ys).foldl update init

structure AggregateDef where
  State : Type
  init : State
  update : State → Int → State
  finish : State → Option ℚ
  spec : List Int → Option ℚ
  sound : ∀ xs, finish (xs.foldl update init) = spec xs
  merge : Option (Merge State init update) := none
  estimates : FunctionEstimates := {}

def AggregateDef.run (a : AggregateDef) (xs : List Int) := a.finish (xs.foldl a.update a.init)

def AggregateDef.partition (a : AggregateDef) (xs ys : List Int) :=
  match a.merge with
  | none => a.run (xs ++ ys)
  | some m => a.finish (m.combine (xs.foldl a.update a.init) (ys.foldl a.update a.init))

theorem AggregateDef.partition_sound (a : AggregateDef) (xs ys : List Int) :
    a.partition xs ys = a.spec (xs ++ ys) := by
  unfold partition
  split
  · exact a.sound _
  · next m _ => rw [m.sound, a.sound]

structure TableFunction extends FunctionDef Row Table where
  rows : Nat → Nat := id

abbrev Window := FunctionDef (Table × Nat × Row) Int

class Catalog where
  unary : List (Named Unary) := []
  binary : List (Named Binary) := []
  predicates : List (Named (FunctionDef Int Bool)) := []
  comparisons : List (Named (FunctionDef (Int × Int) Bool)) := []
  logic : List (Named (FunctionDef (Bool × Bool) Bool)) := []
  boolean : List (Named (FunctionDef Bool Bool)) := []
  aggregates : List (Named AggregateDef) := []
  windows : List (Named Window) := []
  tables : List (Named TableFunction) := []

def Catalog.empty : Catalog := {}

def Catalog.combine (a b : Catalog) : Catalog where
  unary := a.unary ++ b.unary
  binary := a.binary ++ b.binary
  predicates := a.predicates ++ b.predicates
  comparisons := a.comparisons ++ b.comparisons
  logic := a.logic ++ b.logic
  boolean := a.boolean ++ b.boolean
  aggregates := a.aggregates ++ b.aggregates
  windows := a.windows ++ b.windows
  tables := a.tables ++ b.tables

def applyWindow {xs : List (Named Window)} (f : Key xs) (t : Table) : Table :=
  t.zipIdx.map fun (r, i) => r ++ [f.get.eval (t,i,r)]

end SummonDB
