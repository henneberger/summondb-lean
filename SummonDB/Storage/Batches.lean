import SummonDB.Semantics.Evaluation

namespace SummonDB.Storage

structure BatchSizing where
  target : Nat := 1024
  workers : Nat := 4
  ramp : Bool := true

namespace BatchSizing

def pack (target : Nat) : List Table → List Table
  | [] => []
  | [a] => [a]
  | a :: b :: bs =>
    if a.length + b.length ≤ target then (a ++ b) :: pack target bs
    else a :: pack target (b :: bs)

theorem pack_eq (target : Nat) : ∀ bs, (pack target bs).flatten = bs.flatten
  | [] => rfl
  | [_] => rfl
  | a :: b :: bs => by
    rw [pack]
    split
    · simp [pack_eq target bs]
    · rw [List.flatten_cons, pack_eq target (b :: bs), List.flatten_cons]

def pieces (cap : Nat) (grow : Bool) : Nat → Nat → Table → List Table
  | 0, _, rows => [rows]
  | _+1, _, [] => []
  | fuel+1, width, rows =>
    if rows.length ≤ width then [rows] else
    rows.take width :: pieces cap grow fuel (if grow then min cap (2 * width) else width)
      (rows.drop width)

theorem pieces_eq (cap : Nat) (grow : Bool) (fuel width : Nat) (rows : Table) :
    (pieces cap grow fuel width rows).flatten = rows := by
  induction fuel generalizing width rows with
  | zero => simp [pieces]
  | succ n ih =>
    cases rows with
    | nil => rfl
    | cons a as =>
      rw [pieces]
      split
      · simp
      · rw [List.flatten_cons, ih, List.take_append_drop]

def layout (c : BatchSizing) (bs : List Table) : List Table :=
  let cap := max 1 c.target
  let first := if c.ramp then min 32 cap else cap
  pack cap (bs.flatMap (pieces cap c.ramp c.workers first))

theorem layout_eq (c : BatchSizing) (bs : List Table) : (c.layout bs).flatten = bs.flatten := by
  simp only [layout, pack_eq]
  induction bs <;> simp_all [pieces_eq]

end BatchSizing
end SummonDB.Storage
