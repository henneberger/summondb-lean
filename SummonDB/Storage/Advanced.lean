import SummonDB.Storage.Factors
import SummonDB.Storage.CompactParts
import SummonDB.Storage.Spatial
import SummonDB.Storage.AdvancedJoin

namespace SummonDB.Storage
open DAG AdvancedIndex AdvancedJoin

structure Advanced where
  rollup : Option BatchRollup := none
  fused : Option MultiInput := none
  latest : Option FinalSource := none
  compact : Bool := false
  write : Option WriteSelection := none
  posting : Option Posting := none
  extension : Option Extension := none
  projected : Option Projection := none
  groups : Option GroupOrder := none
  transientIndex : Bool := false
  derived : Option Derived := none
  prepared : Option Lookup := none
  links : Option Links := none

namespace Advanced

private def inner (a : Advanced) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .inner p l r} := do
  if let some hit := a.links.bind (fun s => s.serve p l r) then return hit
  match r with
  | [b] => return ⟨constant p l b, constant_eq p l b⟩
  | other =>
    let first ← l.head?
    let spec := Physical.extractEquiSpec first.length p
    if let some s := a.derived then
      s.inner first.length p l other
    else
      guard (a.transientIndex && spec.eligible && l.length > 1)
      (Derived.build spec.rightCols other).inner first.length p l other

private def semi (a : Advanced) (p : Pred) (l r : Table) :
    Option {out : Table // out = joinRows .semi p l r} := do
  let s ← a.derived
  let first ← l.head?
  s.existsRows first.length p l r

def offer (a : Advanced) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .scan name => a.latest.bind (fun s => s.offer name (db name))
  | .tableSpool i =>
    if a.compact then
      some ⟨(CompactSpool.materialize (get i)).restore, CompactSpool.restore_materialize (get i)⟩
    else none
  | .tableModify table op i => do
    let s ← a.write
    s.apply table (db table) (get i) op
  | .filter p i =>
    a.posting.bind (fun s => s.scan p (get i)) <|>
    a.extension.bind (fun x => x.probe (get i) p) <|>
      (if a.transientIndex then transient p (get i) else none)
  | .calc p es i =>
    a.fused.bind (fun s => s.calc p es (get i)) <|>
      a.posting.bind (fun s => s.cover p es (get i))
  | .project es i => a.projected.bind (fun s => s.offer (get i) es)
  | .sort keys offset fetch i => a.groups.bind (fun s => s.slice keys offset fetch (get i))
  | .join .inner p i j =>
    a.rollup.bind (fun s => s.offer .inner p (get i) (get j)) <|>
    a.prepared.bind (fun s => s.serve .inner p none (get i) (get j)) <|>
      a.inner p (get i) (get j)
  | .join .semi p i j =>
    a.rollup.bind (fun s => s.offer .semi p (get i) (get j)) <|>
    a.prepared.bind (fun s => s.serve .semi p none (get i) (get j)) <|>
      a.semi p (get i) (get j)
  | .correlate .inner p (some n) i j =>
    a.prepared.bind (fun s => s.serve .inner p (some n) (get i) (get j)) <|>
      some ⟨limited p n (get i) (get j), limited_eq p n (get i) (get j)⟩
  | .correlate .inner p none i j => a.inner p (get i) (get j)
  | .correlate .semi p (some 1) i j => some ⟨weed p (get i) (get j), weed_eq p (get i) (get j)⟩
  | .correlate .semi p none i j => a.semi p (get i) (get j)
  | _ => none

end Advanced
end SummonDB.Storage
