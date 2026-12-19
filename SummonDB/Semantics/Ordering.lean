import SummonDB.IR.Aggregates.Core
import SummonDB.Semantics.Values

namespace SummonDB

def SortKey.compareRows (key : SortKey) (a b : Row) : Ordering :=
  let x := Row.atCol a key.col
  let y := Row.atCol b key.col
  if x = y then .eq
  else if x = .null then if key.nullsFirst then .lt else .gt
  else if y = .null then if key.nullsFirst then .gt else .lt
  else
    let ord := if key.descending then y.compare? x else x.compare? y
    ord.getD .eq

def compareRows (a b : Row) : List SortKey → Ordering
  | [] => .eq
  | key :: keys =>
    match key.compareRows a b with
    | .eq => compareRows a b keys
    | ord => ord

def orderRows (keys : List SortKey) (t : Table) : Table :=
  if keys.isEmpty then t else t.mergeSort (fun a b => compareRows a b keys != .gt)

def limitRows (fetch : Option Nat) (t : Table) : Table :=
  match fetch with
  | none => t
  | some n => t.take n

theorem orderRows_perm (keys : List SortKey) (t : Table) : (orderRows keys t).Perm t := by
  unfold orderRows
  split
  · exact .refl _
  · exact List.mergeSort_perm _ _

end SummonDB
