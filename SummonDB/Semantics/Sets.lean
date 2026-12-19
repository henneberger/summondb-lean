import SummonDB.IR.Relational.Operators
import SummonDB.Semantics.Values

namespace SummonDB

def setRows (all : Bool) (t : Table) := if all then t else t.eraseDups

def matchBag (keep : Bool) : Table → Table → Table
  | [], _ => []
  | x :: xs, ys =>
    let found := ys.contains x
    let rest := matchBag keep xs (ys.erase x)
    if found == keep then x :: rest else rest

def TableFunction.size : TableFunction → Nat
  | .series a b d =>
    if d = 0 ∨ (d > 0 ∧ a > b) ∨ (d < 0 ∧ a < b) then 0 else
    (b-a).natAbs / d.natAbs + 1

def TableFunction.run (fn : TableFunction) : Table :=
  match fn with
  | .series a _ d => (List.range fn.size).map fun (i : Nat) => [.num ((a + d * i : Int) : ℚ)]

def unnest (col : Nat) (ordinality : Bool) (r : Row) : Table :=
  let items := match Row.atCol r col with
    | .array xs => xs.map fun a => [Cell.scalar a]
    | .map entries => entries.map fun (k,v) => [Cell.scalar k, Cell.scalar v]
    | _ => []
  items.zipIdx.map fun (row,i) => if ordinality then row ++ [.num (i+1)] else row

private def matchTests (ps : List (Row → Bool)) (rows : Table) : Table :=
  (List.range rows.length).filterMap fun i =>
    let group := (rows.drop i).take ps.length
    if !ps.isEmpty && group.length == ps.length && (ps.zip group).all (fun (p,r) => p r)
    then some group.flatten else none

def matchSequence (ps : List Pred) (rows : Table) := matchTests (ps.map test) rows

theorem matchSequence_length_le (ps : List Pred) (rows : Table) :
    (matchSequence ps rows).length ≤ rows.length := by
  unfold matchSequence matchTests
  exact (List.length_filterMap_le _ _).trans_eq List.length_range

theorem matchSequence_nil (rows : Table) : matchSequence [] rows = [] := by
  simp [matchSequence, matchTests]

def updateRows (p : Row → Bool) (f : Row → Row) : Table → Table → Table
  | [], _ => []
  | r :: rs, input =>
    if input.contains r then
      (if p r then f r else r) :: updateRows p f rs (input.erase r)
    else r :: updateRows p f rs input

def Modification.run (old input : Table) : Modification → Table
  | .insert => old ++ input
  | .delete => matchBag false old input
  | .update p es => updateRows (test p) (project es) old input

end SummonDB
