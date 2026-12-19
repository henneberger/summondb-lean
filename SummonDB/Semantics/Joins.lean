import SummonDB.IR.Relational.Operators
import SummonDB.Semantics.Ordering

namespace SummonDB

def extend (a : Row) (width : Option Nat) (hits : Table) : Table :=
  match width, hits with
  | some n, [] => [a ++ List.replicate n .null]
  | _, xs => xs.map (a ++ ·)

def joinRows (kind : JoinKind) (p : Pred) (l r : Table) (fetch : Option Nat := none) : Table :=
  let hits := fun a => limitRows fetch (r.filter fun b => test p (a ++ b))
  let unmatched := fun w => (r.filter fun b => !(l.any fun a => test p (a ++ b))).map
    (List.replicate w Cell.null ++ ·)
  match kind with
  | .inner => match fetch with
    | none => (l.flatMap fun a => r.map (a ++ ·)).filter (test p)
    | some _ => l.flatMap fun a => extend a none (hits a)
  | .semi => l.filter fun a => !(hits a).isEmpty
  | .anti => l.filter fun a => (hits a).isEmpty
  | .left w => l.flatMap fun a => extend a (some w) (hits a)
  | .right w => (l.flatMap fun a => extend a none (hits a)) ++ unmatched w
  | .full u v => (l.flatMap fun a => extend a (some v) (hits a)) ++ unmatched u

def AsOf.run (spec : AsOf) (left right : Table) : Table :=
  let sorted := orderRows [{col := spec.rightTime, descending := true}] right
  left.flatMap fun a =>
    let hit := sorted.find? fun b =>
      let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
      ord.any (· != .gt) && test spec.condition (a ++ b)
    extend a spec.rightWidth hit.toList

def iterateRows (all : Bool) (limit : Nat) (seed : Table) (advance : Table → Table) : Table :=
  let rec go (acc delta : Table) : Nat → Table
    | 0 => acc
    | n+1 =>
      if delta.isEmpty then acc else
      let next := advance delta
      let fresh := if all then next else next.eraseDups.filter (!acc.contains ·)
      go (acc ++ fresh) fresh n
  let init := if all then seed else seed.eraseDups
  go init init limit

def Iteration.run (spec : Iteration) (seed links : Table) : Table :=
  iterateRows spec.all spec.limit seed fun delta =>
    (joinRows .inner spec.condition delta links).map (SummonDB.project spec.project)

end SummonDB
