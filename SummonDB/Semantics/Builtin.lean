import SummonDB.IR.Expressions.Builtin
import SummonDB.Semantics.Nulls

namespace SummonDB

def DataType.checked (t : DataType) (x : Cell) := if t.accepts x then x else Cell.null

private def truthCell : Truth → Cell
  | none => .null
  | some b => .scalar (.bool b)

private def cellTruth : Cell → Truth
  | .scalar (.bool b) => some b
  | _ => none

-- LIKE without ESCAPE. Track the matching prefixes after each pattern character.
private def likePattern (s pat : String) : Bool := Id.run do
  let mut state := #[true] ++ Array.replicate s.length false
  for p in pat.toList do
    let mut next := #[p == '%' && state[0]!]
    for (c,i) in s.toList.zipIdx do
      next := next.push (if p == '%' then next[i]! || state[i+1]!
        else (p == '_' || p == c) && state[i]!)
    state := next
  return state[s.length]!

-- Howard Hinnant's civil-from-days / days-from-civil Gregorian calendar algorithms (1970-01-01 = 0).
private def ymdOfDay (days : Int) : Int × Nat × Nat :=
  let z := days + 719468
  let era := (if z ≥ 0 then z else z - 146096) / 146097
  let doe : Nat := (z - era * 146097).toNat
  let yoe : Nat := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y : Int := (yoe : Int) + era * 400
  let doy : Nat := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp : Nat := (5 * doy + 2) / 153
  let d : Nat := doy - (153 * mp + 2) / 5 + 1
  let m : Nat := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m, d)

private def daysOfYmd (y : Int) (m d : Nat) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := (if y' ≥ 0 then y' else y' - 399) / 400
  let yoe : Int := y' - era * 400
  let m' : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * m' + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

private def yearOfDay (days : Int) : Int :=
  (ymdOfDay days).1

private def ratFloor (q : ℚ) : Int :=
  q.num / (q.den : Int) - if q.num < 0 && q.num % (q.den : Int) ≠ 0 then 1 else 0

private def ratCeil (q : ℚ) : Int :=
  -ratFloor (-q)

private def ratRound (places : Int) (q : ℚ) : ℚ :=
  if places ≥ 0 then
    let scale : ℚ := ((10 ^ places.toNat : Nat) : ℚ)
    let scaled := q * scale
    let half := scaled + (1 : ℚ) / 2
    ((ratFloor half : Int) : ℚ) / scale
  else
    let scale : ℚ := ((10 ^ (-places).toNat : Nat) : ℚ)
    let scaled := q / scale
    let half := scaled + (1 : ℚ) / 2
    ((ratFloor half : Int) : ℚ) * scale

private def stringContains (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def stringInstr (s sub : String) : Nat :=
  if sub.isEmpty then 1
  else match s.splitOn sub with
    | [] | [_] => 0
    | pre :: _ => pre.length + 1

def Builtin.raw (op : Builtin) (a b : Cell) : Cell :=
  match op with
  | .coalesce _ => if a = .null then b else a
  | .choose _ yes => if a = .scalar (.bool true) then yes else b
  | .lookup _ cases =>
    if a = .null then b else
      ((cases.find? fun kv => kv.1 == a).map Prod.snd).getD b
  | .cast _ => a
  | .field name _ =>
    match a with
    | .record fields => ((fields.find? fun kv => kv.1 == name).map (Cell.scalar ∘ Prod.snd)).getD .null
    | _ => .null
  | .parameter _ value => value
  | .affine m c => Cell.arith (· + ·) (Cell.arith (· * ·) a (.num m)) (.num c)
  | .decimalAdd scale =>
    let unit : ℚ := ((10 ^ scale : Nat) : ℚ)
    Cell.arith (fun x y => (x * unit + y * unit) / unit) a b
  | .isTrue => .scalar (.bool (a == .scalar (.bool true)))
  | .like =>
    match a,b with
    | .scalar (.text s), .scalar (.text pat) => truthCell (some (likePattern s pat))
    | _,_ => .null
  | .year =>
    match a with
    | .scalar (.date d) => .num (yearOfDay d)
    | _ => .null
  | .slice start len =>
    match a with
    | .scalar (.text s) => .text (String.mk ((s.toList.drop (start-1)).take len))
    | _ => .null
  | .equals => truthCell (a.sqlEq b)
  | .boolOr => truthCell (Truth.or (cellTruth a) (cellTruth b))
  | .boolAnd => truthCell (Truth.and (cellTruth a) (cellTruth b))
  | .boolNot => truthCell (Truth.neg (cellTruth a))
  | .guardNum onTrue => if (cellTruth a).accept == onTrue then b else .null
  | .divide => if b.number? == some 0 then .null else Cell.arith (· / ·) a b
  | .subtract => Cell.arith (· - ·) a b
  | .mapChars pairs =>
    match a with
    | .scalar (.text s) => .text (s.map fun c => ((pairs.find? (·.1 == c)).map Prod.snd).getD c)
    | _ => .null
  | .charLength =>
    match a with
    | .scalar (.text s) => .num s.length
    | _ => .null
  | .startsWith =>
    match a, b with
    | .scalar (.text s), .scalar (.text pat) => .scalar (.bool (s.startsWith pat))
    | _, _ => .null
  | .inArray =>
    match a, b with
    | .scalar v, .array vs =>
      if vs.isEmpty then .scalar (.bool false)
      else if v = .null then .null
      else if vs.contains v then .scalar (.bool true)
      else if vs.contains .null then .null else .scalar (.bool false)
    | _, _ => .null
  | .dateBucket span =>
    match a with
    | .scalar (.date d) | .scalar (.timestamp d) =>
      if span = 0 then .null else .num ((d / (span : Int) : Int) : ℚ)
    | _ => .null
  | .squaredDistance =>
    match a, b with
    | .array xs, .array ys =>
      if xs.length = ys.length then
        (xs.zip ys).foldl (fun total pair =>
          Cell.arith (· + ·) total (Cell.arith (fun x y => (x-y)*(x-y))
            (.scalar pair.1) (.scalar pair.2))) (Cell.num 0)
      else .null
    | _, _ => .null
  -- Numeric & conditional builtins
  | .modulo =>
    match a.number?, b.number? with
    | some x, some y =>
      if y == 0 then .null
      else
        let q := x / y
        let truncQ : Int := q.num / (q.den : Int)
        .num (x - (truncQ : ℚ) * y)
    | _, _ => .null
  | .negate =>
    match a.number? with
    | some x => .num (-x)
    | none => .null
  | .floor =>
    match a.number? with
    | some x => .num ((ratFloor x : Int) : ℚ)
    | none => .null
  | .ceil =>
    match a.number? with
    | some x => .num ((ratCeil x : Int) : ℚ)
    | none => .null
  | .round places =>
    match a.number? with
    | some x => .num (ratRound places x)
    | none => .null
  | .least _ =>
    if a = .null then b
    else if b = .null then a
    else match a.compare? b with
      | some .gt => b
      | some _ => a
      | none => .null
  | .greatest _ =>
    if a = .null then b
    else if b = .null then a
    else match a.compare? b with
      | some .lt => b
      | some _ => a
      | none => .null
  | .nullif _ =>
    if a.sqlEq b == some true then .null else a
  -- String builtins
  | .lower =>
    match a with
    | .scalar (.text s) => .text s.toLower
    | _ => .null
  | .upper =>
    match a with
    | .scalar (.text s) => .text s.toUpper
    | _ => .null
  | .concat =>
    match a, b with
    | .scalar (.text s1), .scalar (.text s2) => .text (s1 ++ s2)
    | _, _ => .null
  | .contains =>
    match a, b with
    | .scalar (.text s), .scalar (.text sub) => .scalar (.bool (stringContains s sub))
    | _, _ => .null
  | .endsWith =>
    match a, b with
    | .scalar (.text s), .scalar (.text suf) => .scalar (.bool (s.endsWith suf))
    | _, _ => .null
  | .trim =>
    match a with
    | .scalar (.text s) => .text s.trim
    | _ => .null
  | .instr =>
    match a, b with
    | .scalar (.text s), .scalar (.text sub) => .num (stringInstr s sub)
    | _, _ => .null
  | .replace oldStr =>
    match a, b with
    | .scalar (.text s), .scalar (.text newStr) => .text (s.replace oldStr newStr)
    | _, _ => .null
  -- Temporal builtins
  | .datePart part =>
    match a with
    | .scalar (.date d) =>
      let (y, m, day) := ymdOfDay d
      match part with
      | .year => .num y
      | .quarter => .num (((m - 1) / 3 + 1 : Nat) : ℚ)
      | .month => .num (m : ℚ)
      | .day => .num (day : ℚ)
      | .dayOfWeek => .num ((((d + 4) % 7 + 7) % 7 : Int) : ℚ)
      | .dayOfYear => .num ((d - daysOfYmd y 1 1 + 1 : Int) : ℚ)
      | .week => .num ((((d - daysOfYmd y 1 1) / 7 + 1) : Int) : ℚ)
      | .hour | .minute | .second => .num 0
    | .scalar (.timestamp us) =>
      let secs := us / 1000000
      let days := (if secs ≥ 0 then secs else secs - 86399) / 86400
      let rem := secs - days * 86400
      let (y, m, day) := ymdOfDay days
      match part with
      | .year => .num y
      | .quarter => .num (((m - 1) / 3 + 1 : Nat) : ℚ)
      | .month => .num (m : ℚ)
      | .day => .num (day : ℚ)
      | .dayOfWeek => .num ((((days + 4) % 7 + 7) % 7 : Int) : ℚ)
      | .dayOfYear => .num ((days - daysOfYmd y 1 1 + 1 : Int) : ℚ)
      | .week => .num ((((days - daysOfYmd y 1 1) / 7 + 1) : Int) : ℚ)
      | .hour => .num ((rem / 3600 : Int) : ℚ)
      | .minute => .num (((rem % 3600) / 60 : Int) : ℚ)
      | .second => .num ((rem % 60 : Int) : ℚ)
    | _ => .null
  | .dateTrunc part =>
    match a with
    | .scalar (.date d) =>
      let (y, m, _) := ymdOfDay d
      match part with
      | .year => .scalar (.date (daysOfYmd y 1 1))
      | .quarter => .scalar (.date (daysOfYmd y (((m - 1) / 3) * 3 + 1) 1))
      | .month => .scalar (.date (daysOfYmd y m 1))
      | .week =>
        let dow := ((d + 3) % 7 + 7) % 7
        .scalar (.date (d - dow))
      | _ => .scalar (.date d)
    | _ => .null
  | .dateAdd part =>
    match a, b.number? with
    | .scalar (.date d), some n =>
      let k := ratFloor n
      match part with
      | .day => .scalar (.date (d + k))
      | .week => .scalar (.date (d + k * 7))
      | .month =>
        let (y, m, day) := ymdOfDay d
        let totalM := (y * 12 + ((m : Int) - 1)) + k
        let y' := (if totalM ≥ 0 then totalM else totalM - 11) / 12
        let m' := (totalM - y' * 12).toNat + 1
        .scalar (.date (daysOfYmd y' m' day))
      | .quarter =>
        let (y, m, day) := ymdOfDay d
        let totalM := (y * 12 + ((m : Int) - 1)) + k * 3
        let y' := (if totalM ≥ 0 then totalM else totalM - 11) / 12
        let m' := (totalM - y' * 12).toNat + 1
        .scalar (.date (daysOfYmd y' m' day))
      | .year =>
        let (y, m, day) := ymdOfDay d
        .scalar (.date (daysOfYmd (y + k) m day))
      | _ => .scalar (.date d)
    | _, _ => .null
  | .dateDiff part =>
    match a, b with
    | .scalar (.date d1), .scalar (.date d2) =>
      let (y1, m1, _) := ymdOfDay d1
      let (y2, m2, _) := ymdOfDay d2
      match part with
      | .day => .num ((d2 - d1 : Int) : ℚ)
      | .week => .num (((d2 - d1) / 7 : Int) : ℚ)
      | .month => .num (((y2 - y1) * 12 + ((m2 : Int) - (m1 : Int)) : Int) : ℚ)
      | .quarter => .num ((((y2 - y1) * 4 + (((m2 - 1) / 3 : Nat) : Int) - (((m1 - 1) / 3 : Nat) : Int)) : Int) : ℚ)
      | .year => .num ((y2 - y1 : Int) : ℚ)
      | _ => .num 0
    | _, _ => .null
  -- Comparison builtins
  | .lessThan => truthCell ((a.compare? b).map (· == .lt))
  | .lessEq => truthCell ((a.compare? b).map (· != .gt))
  | .greaterThan => truthCell (a.sqlGt b)
  | .greaterEq => truthCell ((a.compare? b).map (· != .lt))

def Builtin.eval (op : Builtin) (a b : Cell) := op.result.checked (op.raw a b)

private theorem ratFloor_intCast (k : Int) : ratFloor (k : ℚ) = k := by
  have hnum : (k : ℚ).num = k := rfl
  have hden : (k : ℚ).den = 1 := rfl
  unfold ratFloor
  rw [hnum, hden]
  simp

private theorem ratCeil_intCast (k : Int) : ratCeil (k : ℚ) = k := by
  have h : -((k : ℚ)) = ((-k : Int) : ℚ) := rfl
  unfold ratCeil
  rw [h, ratFloor_intCast, Int.neg_neg]

theorem Builtin.floor_idem (a b c : Cell) :
    Builtin.eval .floor (Builtin.eval .floor a b) c = Builtin.eval .floor a b := by
  unfold Builtin.eval Builtin.raw
  cases ha : a.number? with
  | none => rfl
  | some q =>
    simp [Builtin.result, DataType.checked, DataType.accepts, DataType.number,
      ScalarType.accepts, Atom.kind, Cell.num, Cell.number?, ratFloor_intCast]

theorem Builtin.ceil_idem (a b c : Cell) :
    Builtin.eval .ceil (Builtin.eval .ceil a b) c = Builtin.eval .ceil a b := by
  unfold Builtin.eval Builtin.raw
  cases ha : a.number? with
  | none => rfl
  | some q =>
    simp [Builtin.result, DataType.checked, DataType.accepts, DataType.number,
      ScalarType.accepts, Atom.kind, Cell.num, Cell.number?, ratCeil_intCast]

end SummonDB
