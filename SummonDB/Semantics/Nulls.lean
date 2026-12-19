import SummonDB.IR.Types.Row

namespace SummonDB

abbrev Truth := Option Bool

def Truth.and : Truth → Truth → Truth
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def Truth.or : Truth → Truth → Truth
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def Truth.neg (p : Truth) := p.map (!·)
def Truth.accept (p : Truth) := p.getD false

@[simp] theorem Truth.accept_and (p q : Truth) :
    accept (Truth.and p q) = (accept p && accept q) := by
  cases p with
  | none => rcases q with _ | (_ | _) <;> rfl
  | some b => cases b <;> rcases q with _ | (_ | _) <;> rfl

def Cell.sqlEq (x y : Cell) : Truth :=
  if x = .null ∨ y = .null then none else some (decide (x = y))

def Cell.compare? : Cell → Cell → Option Ordering
  | .scalar (.num a), .scalar (.num b) => some (if a < b then .lt else if a = b then .eq else .gt)
  | .scalar (.text a), .scalar (.text b) => some (compare a b)
  | .scalar (.bool a), .scalar (.bool b) => some (compare a b)
  | .scalar (.date a), .scalar (.date b)
  | .scalar (.timestamp a), .scalar (.timestamp b)
  | .scalar (.interval a), .scalar (.interval b) => some (compare a b)
  | .scalar (.binary a), .scalar (.binary b) => some (compare a b)
  | _, _ => none

def Cell.sqlGt (x y : Cell) : Truth := (x.compare? y).map (· == .gt)

def Cell.arith (f : ℚ → ℚ → ℚ) (x y : Cell) : Cell :=
  match x.number?, y.number? with
  | some a, some b => .num (f a b)
  | _, _ => .null

def Cell.absolute (x : Cell) : Cell :=
  match x.number? with
  | some a => .num (if a < 0 then -a else a)
  | none => .null

end SummonDB
