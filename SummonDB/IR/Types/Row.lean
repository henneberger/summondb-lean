import Batteries.Data.Rat.Basic

namespace SummonDB

abbrev ℚ := Rat

instance : Hashable ℚ where
  hash x := hash (x.num, x.den)

inductive Atom where
  | null
  | num (v : ℚ)
  | bool (b : Bool)
  | text (s : String)
  | binary (bs : List UInt8)
  | date (days : Int)
  | timestamp (micros : Int)
  | interval (micros : Int)
  deriving Repr, DecidableEq, Hashable

inductive Cell where
  | scalar (x : Atom)
  | array (xs : List Atom)
  | record (fields : List (String × Atom))
  | map (entries : List (Atom × Atom))
  deriving Repr, DecidableEq, Hashable

def Cell.null := scalar .null
def Cell.num (q : ℚ) := scalar (.num q)
def Cell.text (s : String) := scalar (.text s)
def Cell.number? : Cell → Option ℚ
  | .scalar (.num q) => some q
  | _ => none

instance : Inhabited Cell := ⟨.null⟩
instance (n : Nat) : OfNat Cell n := ⟨.num n⟩
instance : Neg Cell := ⟨fun x => (x.number?.map fun q => Cell.num (-q)).getD .null⟩

abbrev Row := List Cell
abbrev Table := List Row
abbrev DB := String → Table

def Row.atCol (r : Row) (i : Nat) := r[i]?.getD Cell.null

end SummonDB
