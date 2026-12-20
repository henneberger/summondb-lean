import SummonDB.Semantics.Values

namespace SummonDB

def Pred.literal : Truth → Pred
  | none => .unknown
  | some b => .const b

@[simp] theorem Pred.literal_eval (r : Row) (x : Truth) : (literal x).eval r = x := by
  cases x <;> rfl

def Pred.reduce : Pred → Pred
  | .gt a b =>
    match a, b with
    | .lit x, .lit y => literal (x.sqlGt y)
    | a, b => .gt a b
  | .eq a b =>
    match a, b with
    | .lit x, .lit y => literal (x.sqlEq y)
    | a, b => .eq a b
  | .isNull e =>
    match e with
    | .lit x => .const (decide (x = .null))
    | e => .isNull e
  | .notDistinct a b =>
    match a, b with
    | .lit x, .lit y => .const (decide (x = y))
    | a, b => .notDistinct a b
  | .and a b =>
    match a with
    | .const x => if x then b else .const false
    | a =>
      match b with
      | .const x => if x then a else .const false
      | b => .and a b
  | .or a b =>
    match a with
    | .const x => if x then .const true else b
    | a =>
      match b with
      | .const x => if x then .const true else a
      | b => .or a b
  | .neg a =>
    match a with
    | .const x => .const (!x)
    | .unknown => .unknown
    | .neg p => p
    | a => .neg a
  | .const b => .const b
  | .unknown => .unknown

@[simp] theorem Pred.reduce_eval (r : Row) (p : Pred) :
    p.reduce.eval r = p.eval r := by
  have andLeft (b : Bool) (x : Truth) : (if b then x else some false) = Truth.and (some b) x := by
    cases b <;> rcases x with _ | (_ | _) <;> rfl
  have andRight (b : Bool) (x : Truth) : (if b then x else some false) = Truth.and x (some b) := by
    cases b <;> rcases x with _ | (_ | _) <;> rfl
  have orLeft (b : Bool) (x : Truth) : (if b then some true else x) = Truth.or (some b) x := by
    cases b <;> rcases x with _ | (_ | _) <;> rfl
  have orRight (b : Bool) (x : Truth) : (if b then some true else x) = Truth.or x (some b) := by
    cases b <;> rcases x with _ | (_ | _) <;> rfl
  cases p with
  | const b => rfl
  | unknown => rfl
  | gt a b =>
    cases a with
    | lit x => cases b with | lit y => exact literal_eval r _ | _ => rfl
    | _ => rfl
  | eq a b =>
    cases a with
    | lit x => cases b with | lit y => exact literal_eval r _ | _ => rfl
    | _ => rfl
  | isNull e =>
    cases e <;> rfl
  | notDistinct a b =>
    cases a with
    | lit x => cases b with | lit y => rfl | _ => rfl
    | _ => rfl
  | and a b =>
    cases a with
    | const x =>
      cases x
      · exact andLeft false (b.eval r)
      · exact andLeft true (b.eval r)
    | _ =>
      cases b with
      | const x =>
        cases x
        · exact andRight false _
        · exact andRight true _
      | _ => rfl
  | or a b =>
    cases a with
    | const x =>
      cases x
      · exact orLeft false (b.eval r)
      · exact orLeft true (b.eval r)
    | _ =>
      cases b with
      | const x =>
        cases x
        · exact orRight false _
        · exact orRight true _
      | _ => rfl
  | neg a =>
    cases a with
    | const x => rfl
    | unknown => rfl
    | neg p =>
      change p.eval r = Truth.neg (Truth.neg (p.eval r))
      rcases p.eval r with _ | (_ | _) <;> rfl
    | _ => rfl

end SummonDB
