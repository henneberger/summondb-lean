import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Semantics.Values

namespace SummonDB

theorem DataType.checked_accepts (t : DataType) (v : Cell) : t.accepts (t.checked v) := by
  unfold checked
  split
  · assumption
  · simp [accepts]

theorem Builtin.accepts_eval (op : Builtin) (a b : Cell) : op.result.accepts (op.eval a b) :=
  DataType.checked_accepts ..

def Expr.castTo (t : DataType) (x : Expr) : Expr := .call (.cast t) x (.lit .null)

theorem Expr.castTo_eval (r : Row) (t : DataType) (x : Expr) :
    (castTo t x).eval r = t.checked (x.eval r) := rfl

theorem Builtin.decimal_eq (scale : Nat) (x y : Cell) :
    (Builtin.decimalAdd scale).eval x y = Cell.arith (· + ·) x y := by
  have h : (10 : ℚ) ^ scale ≠ 0 := pow_ne_zero _ (by decide)
  unfold Builtin.eval Builtin.raw
  cases hx : x.number? <;> cases hy : y.number? <;>
    simp [Cell.arith, hx, hy, ← add_mul, mul_div_cancel_right₀ _ h, Builtin.result,
      DataType.checked, DataType.accepts, DataType.number, ScalarType.accepts, Atom.kind, Cell.num]

def Expr.optimizeCall (op : Builtin) (a b : Expr) : Expr :=
  match op with
  | .parameter t value => .lit (t.checked value)
  | .affine m c => .add (.mul a (.lit (.num m))) (.lit (.num c))
  | .decimalAdd _ => .add a b
  | .cast t =>
    match a with
    | .call f _ _ => if f.result = t then a else .call op a b
    | _ => .call op a b
  | .coalesce t =>
    match a with
    | .lit x => if x = .null then castTo t b else .lit (t.checked x)
    | .call (.choose u yes) cond fallback =>
      if u = t then
        let value := t.checked yes
        if value = .null then
          .call (.coalesce t) (.call (.choose t .null) cond fallback) b
        else .call (.choose t value) cond (.call (.coalesce t) (castTo t fallback) b)
      else .call op a b
    | _ => .call op a b
  | .choose t yes =>
    match a with
    | .lit x => if x = .scalar (.bool true) then .lit (t.checked yes) else castTo t b
    | _ => .call op a b
  | .lookup t branches =>
    match a with
    | .lit x =>
      match if x = .null then none else branches.find? (fun kv => kv.1 == x) with
      | some kv => .lit (t.checked kv.2)
      | none => castTo t b
    | _ => .call op a b
  | .isTrue =>
    match a with
    | .call .isTrue _ _ => a
    | _ => .call op a b
  | .negate =>
    match a with
    | .call .negate x _ => castTo .number x
    | _ => .call op a b
  | .floor =>
    match a with
    | .call .floor _ _ => a
    | _ => .call op a b
  | .ceil =>
    match a with
    | .call .ceil _ _ => a
    | _ => .call op a b
  | .modulo =>
    if a = .lit .null || b = .lit .null || b = .lit (.scalar (.num 0)) then .lit .null
    else .call op a b
  | .nullif t =>
    if a = .lit .null || a = b then .lit .null
    else if b = .lit .null then castTo t a
    else .call op a b
  | .least t =>
    if a = .lit .null then castTo t b
    else if b = .lit .null then castTo t a
    else .call op a b
  | .greatest t =>
    if a = .lit .null then castTo t b
    else if b = .lit .null then castTo t a
    else .call op a b
  | .concat =>
    if a = .lit .null || b = .lit .null then .lit .null
    else if a = .lit (.scalar (.text "")) then castTo (.scalar .text) b
    else if b = .lit (.scalar (.text "")) then castTo (.scalar .text) a
    else .call op a b
  | .boolNot =>
    match a with
    | .call .boolNot x _ => castTo (.scalar .boolean) x
    | _ => .call op a b
  | .boolAnd =>
    if a = .lit (.scalar (.bool false)) || b = .lit (.scalar (.bool false)) then
      .lit (.scalar (.bool false))
    else if a = .lit (.scalar (.bool true)) then castTo (.scalar .boolean) b
    else if b = .lit (.scalar (.bool true)) then castTo (.scalar .boolean) a
    else .call op a b
  | .boolOr =>
    if a = .lit (.scalar (.bool true)) || b = .lit (.scalar (.bool true)) then
      .lit (.scalar (.bool true))
    else if a = .lit (.scalar (.bool false)) then castTo (.scalar .boolean) b
    else if b = .lit (.scalar (.bool false)) then castTo (.scalar .boolean) a
    else .call op a b
  | .equals =>
    if a = .lit .null || b = .lit .null then .lit .null
    else .call op a b
  | .lessThan | .lessEq | .greaterThan | .greaterEq =>
    if a = .lit .null || b = .lit .null then .lit .null
    else .call op a b
  | .subtract =>
    if a = .lit .null || b = .lit .null then .lit .null
    else if b = .lit (.scalar (.num 0)) then castTo .number a
    else .call op a b
  | .divide =>
    if a = .lit .null || b = .lit .null || b = .lit (.scalar (.num 0)) then .lit .null
    else if b = .lit (.scalar (.num 1)) then castTo .number a
    else .call op a b
  | _ => .call op a b

private theorem checked_idem (t : DataType) (v : Cell) :
    t.checked (t.checked v) = t.checked v := if_pos (t.checked_accepts v)

theorem Expr.optimizeCall_eval (r : Row) (op : Builtin) (a b : Expr) :
    (optimizeCall op a b).eval r = op.eval (a.eval r) (b.eval r) := by
  cases op with
  | affine m c =>
    cases h : (a.eval r).number? <;>
      simp only [optimizeCall, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.arith, h] <;>
      simp [Cell.arith, Cell.number?, Cell.null, Cell.num, DataType.checked, DataType.accepts,
        DataType.number, ScalarType.accepts, Atom.kind]
  | decimalAdd n => exact (Builtin.decimal_eq n _ _).symm
  | cast t =>
    cases a with
    | call f x y =>
      simp only [optimizeCall]
      split
      · next h =>
        subst t
        exact (if_pos (f.accepts_eval (x.eval r) (y.eval r))).symm
      · rfl
    | _ => rfl
  | choose t yes =>
    cases a with
    | lit v =>
      by_cases hv : v = .scalar (.bool true) <;>
        simp [optimizeCall, hv, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result]
    | _ => rfl
  | coalesce t =>
    cases a with
    | lit v =>
      by_cases hv : v = .null <;>
        simp [optimizeCall, hv, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result]
    | call f cond fallback =>
      cases f with
      | choose u yes =>
        by_cases he : u = t
        · subst u
          by_cases hy : t.checked yes = .null <;>
            by_cases hc : cond.eval r = .scalar (.bool true) <;>
            simp [optimizeCall, hy, hc, eval, castTo_eval, Builtin.eval, Builtin.raw,
              Builtin.result, checked_idem, show t.checked .null = .null by simp [DataType.checked]]
        · simp [optimizeCall, he, eval]
      | _ => rfl
    | _ => rfl
  | lookup t branches =>
    cases a with
    | lit x =>
      by_cases hx : x = .null
      · simp [optimizeCall, hx, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result]
      · cases hb : branches.find? (fun kv => kv.1 == x) <;>
          simp [optimizeCall, hx, hb, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result]
    | _ => rfl
  | isTrue =>
    cases a with
    | call f x y =>
      cases f with
      | isTrue =>
        cases h : (x.eval r == .scalar (.bool true)) <;>
          simp [optimizeCall, eval, Builtin.eval, Builtin.raw, Builtin.result, h,
            DataType.checked, DataType.accepts, ScalarType.accepts, Atom.kind]
      | _ => rfl
    | _ => rfl
  | negate =>
    cases a with
    | call f x y =>
      cases f with
      | negate =>
        cases hx : x.eval r with
        | scalar a =>
          cases a <;>
            simp [optimizeCall, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result,
              hx, Cell.number?, Cell.num, Cell.null, DataType.checked, DataType.accepts,
              DataType.number, ScalarType.accepts, Atom.kind]
        | array _ | record _ | map _ =>
          simp [optimizeCall, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result,
            hx, Cell.number?, Cell.null, DataType.checked, DataType.accepts, DataType.number]
      | _ => rfl
    | _ => rfl
  | floor =>
    cases a with
    | call f x y =>
      cases f with
      | floor => exact (Builtin.floor_idem (x.eval r) (y.eval r) (b.eval r)).symm
      | _ => rfl
    | _ => rfl
  | ceil =>
    cases a with
    | call f x y =>
      cases f with
      | ceil => exact (Builtin.ceil_idem (x.eval r) (y.eval r) (b.eval r)).symm
      | _ => rfl
    | _ => rfl
  | modulo =>
    by_cases ha : a = .lit .null
    · subst ha
      simp [optimizeCall, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.number?, Cell.null,
        DataType.checked, DataType.accepts, DataType.number]
    · by_cases hb : b = .lit .null
      · subst hb
        cases (a.eval r).number? <;>
          simp [optimizeCall, ha, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.number?,
            Cell.null, DataType.checked, DataType.accepts, DataType.number]
      · by_cases hb0 : b = .lit (.scalar (.num 0))
        · subst hb0
          simp only [optimizeCall, ha, hb, eval, Builtin.eval, Builtin.raw, Builtin.result,
            decide_true, Bool.or_true, ↓reduceIte]
          cases (a.eval r).number? <;> rfl
        · simp [optimizeCall, ha, hb, hb0, eval]
  | nullif t =>
    by_cases ha : a = .lit .null
    · subst ha
      simp [optimizeCall, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.sqlEq,
        DataType.checked, DataType.accepts, Cell.null]
    · by_cases hab : a = b
      · subst hab
        simp only [optimizeCall, ha, decide_true, Bool.or_true, ↓reduceIte, eval, Builtin.eval,
          Builtin.raw, Builtin.result, Cell.sqlEq]
        by_cases hna : a.eval r = .null
        · simp [hna, DataType.checked, DataType.accepts, Cell.null]
        · simp only [hna, or_self, ↓reduceIte, decide_true, beq_self_eq_true]
          simp [DataType.checked, DataType.accepts, Cell.null]
      · by_cases hb : b = .lit .null
        · subst hb
          simp [optimizeCall, ha, hab, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result,
            Cell.sqlEq]
        · simp [optimizeCall, ha, hab, hb, eval]
  | least t =>
    by_cases ha : a = .lit .null
    · subst ha
      simp [optimizeCall, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result]
    · by_cases hb : b = .lit .null
      · subst hb
        by_cases hna : a.eval r = .null <;>
          simp [optimizeCall, ha, hna, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result]
      · simp [optimizeCall, ha, hb, eval]
  | greatest t =>
    by_cases ha : a = .lit .null
    · subst ha
      simp [optimizeCall, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result]
    · by_cases hb : b = .lit .null
      · subst hb
        by_cases hna : a.eval r = .null <;>
          simp [optimizeCall, ha, hna, eval, castTo_eval, Builtin.eval, Builtin.raw, Builtin.result]
      · simp [optimizeCall, ha, hb, eval]
  | concat =>
    by_cases han : a = .lit .null
    · subst han
      simp [optimizeCall, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.null,
        DataType.checked, DataType.accepts]
    · by_cases hbn : b = .lit .null
      · subst hbn
        cases a.eval r with
        | scalar s =>
          cases s <;>
            simp [optimizeCall, han, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.null,
              DataType.checked, DataType.accepts]
        | array _ | record _ | map _ =>
          simp [optimizeCall, han, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.null,
            DataType.checked, DataType.accepts]
      · by_cases ha : a = .lit (.scalar (.text ""))
        · subst ha
          simp only [optimizeCall, han, hbn, decide_false, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, eval, castTo_eval]
          cases hb : b.eval r with
          | scalar s =>
            cases s <;>
              simp [Builtin.eval, Builtin.raw, Builtin.result, hb, Cell.text, Cell.null,
                DataType.checked, DataType.accepts, ScalarType.accepts, Atom.kind]
          | array _ | record _ | map _ =>
            simp [Builtin.eval, Builtin.raw, Builtin.result, hb, Cell.null, DataType.checked,
              DataType.accepts]
        · by_cases hb : b = .lit (.scalar (.text ""))
          · subst hb
            simp only [optimizeCall, han, hbn, ha, decide_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, eval, castTo_eval]
            cases ha' : a.eval r with
            | scalar s =>
              cases s <;>
                simp [Builtin.eval, Builtin.raw, Builtin.result, ha', Cell.text, Cell.null,
                  DataType.checked, DataType.accepts, ScalarType.accepts, Atom.kind]
            | array _ | record _ | map _ =>
              simp [Builtin.eval, Builtin.raw, Builtin.result, ha', Cell.null, DataType.checked,
                DataType.accepts]
          · simp [optimizeCall, han, hbn, ha, hb, eval]
  | boolNot =>
    cases a with
    | call f x y =>
      cases f with
      | boolNot =>
        simp only [optimizeCall, eval, castTo_eval]
        cases hx : x.eval r with
        | scalar s =>
          cases s with
          | bool v => cases v <;> rfl
          | _ => rfl
        | array _ | record _ | map _ => rfl
      | _ => rfl
    | _ => rfl
  | boolAnd =>
    by_cases haf : a = .lit (.scalar (.bool false))
    · subst haf
      cases hb : b.eval r with
      | scalar s =>
        cases s with
        | bool v => cases v <;> rfl
        | _ => rfl
      | array _ | record _ | map _ => rfl
    · by_cases hbf : b = .lit (.scalar (.bool false))
      · subst hbf
        simp only [optimizeCall, haf, beq_self_eq_true, Bool.or_true, ↓reduceIte, eval]
        cases ha : a.eval r with
        | scalar s =>
          cases s with
          | bool v => cases v <;> rfl
          | _ => rfl
        | array _ | record _ | map _ => rfl
      · by_cases hat : a = .lit (.scalar (.bool true))
        · subst hat
          simp only [optimizeCall, haf, hbf, decide_eq_true_eq, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, eval, castTo_eval]
          cases hb : b.eval r with
          | scalar s =>
            cases s with
            | bool v => cases v <;> rfl
            | _ => rfl
          | array _ | record _ | map _ => rfl
        · by_cases hbt : b = .lit (.scalar (.bool true))
          · subst hbt
            simp only [optimizeCall, haf, hbf, hat, decide_eq_true_eq, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, eval, castTo_eval]
            cases ha : a.eval r with
            | scalar s =>
              cases s with
              | bool v => cases v <;> rfl
              | _ => rfl
            | array _ | record _ | map _ => rfl
          · simp [optimizeCall, haf, hbf, hat, hbt, eval]
  | boolOr =>
    by_cases hat : a = .lit (.scalar (.bool true))
    · subst hat
      cases hb : b.eval r with
      | scalar s =>
        cases s with
        | bool v => cases v <;> rfl
        | _ => rfl
      | array _ | record _ | map _ => rfl
    · by_cases hbt : b = .lit (.scalar (.bool true))
      · subst hbt
        simp only [optimizeCall, hat, beq_self_eq_true, Bool.or_true, ↓reduceIte, eval]
        cases ha : a.eval r with
        | scalar s =>
          cases s with
          | bool v => cases v <;> rfl
          | _ => rfl
        | array _ | record _ | map _ => rfl
      · by_cases haf : a = .lit (.scalar (.bool false))
        · subst haf
          simp only [optimizeCall, hat, hbt, decide_eq_true_eq, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, eval, castTo_eval]
          cases hb : b.eval r with
          | scalar s =>
            cases s with
            | bool v => cases v <;> rfl
            | _ => rfl
          | array _ | record _ | map _ => rfl
        · by_cases hbf : b = .lit (.scalar (.bool false))
          · subst hbf
            simp only [optimizeCall, hat, hbt, haf, decide_eq_true_eq, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, eval, castTo_eval]
            cases ha : a.eval r with
            | scalar s =>
              cases s with
              | bool v => cases v <;> rfl
              | _ => rfl
            | array _ | record _ | map _ => rfl
          · simp [optimizeCall, hat, hbt, haf, hbf, eval]
  | equals =>
    by_cases ha : a = .lit .null
    · subst ha
      simp only [optimizeCall, decide_true, Bool.true_or, ↓reduceIte, eval, Builtin.eval,
        Builtin.raw, Builtin.result, Cell.sqlEq, true_or]
      rfl
    · by_cases hb : b = .lit .null
      · subst hb
        simp only [optimizeCall, ha, decide_true, Bool.or_true, ↓reduceIte, eval, Builtin.eval,
          Builtin.raw, Builtin.result, Cell.sqlEq, or_true]
        rfl
      · simp [optimizeCall, ha, hb, eval]
  | lessThan =>
    by_cases ha : a = .lit .null
    · subst ha; rfl
    · by_cases hb : b = .lit .null
      · subst hb
        simp only [optimizeCall, ha, decide_eq_true_eq, Bool.or_true, ↓reduceIte, eval]
        cases a.eval r with
        | scalar s => cases s <;> rfl
        | array _ | record _ | map _ => rfl
      · simp [optimizeCall, ha, hb, eval]
  | lessEq =>
    by_cases ha : a = .lit .null
    · subst ha; rfl
    · by_cases hb : b = .lit .null
      · subst hb
        simp only [optimizeCall, ha, decide_eq_true_eq, Bool.or_true, ↓reduceIte, eval]
        cases a.eval r with
        | scalar s => cases s <;> rfl
        | array _ | record _ | map _ => rfl
      · simp [optimizeCall, ha, hb, eval]
  | greaterThan =>
    by_cases ha : a = .lit .null
    · subst ha; rfl
    · by_cases hb : b = .lit .null
      · subst hb
        simp only [optimizeCall, ha, decide_eq_true_eq, Bool.or_true, ↓reduceIte, eval]
        cases a.eval r with
        | scalar s => cases s <;> rfl
        | array _ | record _ | map _ => rfl
      · simp [optimizeCall, ha, hb, eval]
  | greaterEq =>
    by_cases ha : a = .lit .null
    · subst ha; rfl
    · by_cases hb : b = .lit .null
      · subst hb
        simp only [optimizeCall, ha, decide_eq_true_eq, Bool.or_true, ↓reduceIte, eval]
        cases a.eval r with
        | scalar s => cases s <;> rfl
        | array _ | record _ | map _ => rfl
      · simp [optimizeCall, ha, hb, eval]
  | subtract =>
    by_cases han : a = .lit .null
    · subst han
      simp [optimizeCall, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.arith, Cell.number?,
        Cell.null, DataType.checked, DataType.accepts, DataType.number]
    · by_cases hbn : b = .lit .null
      · subst hbn
        cases (a.eval r).number? <;>
          simp [optimizeCall, han, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.arith,
            Cell.number?, Cell.null, DataType.checked, DataType.accepts, DataType.number]
      · by_cases hb : b = .lit (.scalar (.num 0))
        · subst hb
          simp only [optimizeCall, han, hbn, decide_false, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, eval, castTo_eval]
          cases ha : a.eval r with
          | scalar s =>
            cases s <;>
              simp [Builtin.eval, Builtin.raw, Builtin.result, ha, Cell.arith, Cell.number?,
                Cell.num, Cell.null, DataType.checked, DataType.accepts, DataType.number,
                ScalarType.accepts, Atom.kind]
          | array _ | record _ | map _ =>
            simp [Builtin.eval, Builtin.raw, Builtin.result, ha, Cell.arith, Cell.number?,
              Cell.null, DataType.checked, DataType.accepts, DataType.number]
        · simp [optimizeCall, han, hbn, hb, eval]
  | divide =>
    by_cases han : a = .lit .null
    · subst han
      cases (b.eval r).number? <;>
        simp [optimizeCall, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.arith,
          Cell.number?, Cell.null, DataType.checked, DataType.accepts, DataType.number]
    · by_cases hbn : b = .lit .null
      · subst hbn
        cases (a.eval r).number? <;>
          simp [optimizeCall, han, eval, Builtin.eval, Builtin.raw, Builtin.result, Cell.arith,
            Cell.number?, Cell.null, DataType.checked, DataType.accepts, DataType.number]
      · by_cases hb0 : b = .lit (.scalar (.num 0))
        · subst hb0
          simp [optimizeCall, han, hbn, eval, Builtin.eval, Builtin.raw, Builtin.result,
            Cell.number?, Cell.null, DataType.checked, DataType.accepts, DataType.number]
        · by_cases hb1 : b = .lit (.scalar (.num 1))
          · subst hb1
            simp only [optimizeCall, han, hbn, hb0, decide_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, eval, castTo_eval]
            cases ha : a.eval r with
            | scalar s =>
              cases s <;>
                simp [Builtin.eval, Builtin.raw, Builtin.result, ha, Cell.arith, Cell.number?,
                  Cell.num, Cell.null, DataType.checked, DataType.accepts, DataType.number,
                  ScalarType.accepts, Atom.kind]
            | array _ | record _ | map _ =>
              simp [Builtin.eval, Builtin.raw, Builtin.result, ha, Cell.arith, Cell.number?,
                Cell.null, DataType.checked, DataType.accepts, DataType.number]
          · simp [optimizeCall, han, hbn, hb0, hb1, eval]
  | _ => rfl

end SummonDB
