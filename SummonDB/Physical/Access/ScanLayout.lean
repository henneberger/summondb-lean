import SummonDB.Physical.Access.ScanFilter
import SummonDB.Semantics.Refinement

namespace SummonDB.Physical

/-- A layout can change row order. For a slice, the sort must either
    distinguish all rows by a strict key or compare every column. -/
def scanLayoutOrderSafe (g : DAG.Graph) (keys : Nat → List (List Nat))
    (width : Nat → Option Nat) : Bool :=
  g.zipIdx.all fun (n,i) =>
    match n with
    | .aggregate grp _ => grp.calls.all (·.order.isEmpty)
    | .sort order off fetch child =>
      if off == 0 && fetch.isNone then true else
      let cols := order.map (·.col)
      let idx := i + 1 + child
      !cols.isEmpty && ((keys idx).any (fun k => k.all cols.contains) ||
        (width idx).any (fun w => (List.range w).all cols.contains))
    | _ => n.preservesBag

structure ScanChunk where
  bytes : Nat
  lower : Nat
  upper : Nat

structure ScanLayout where
  id : Nat
  groups : Array (Array ScanChunk)

-- Profile bounds reserve zero for unknown. Integers and dates use zigzag + 1.
private def scanBound : Nat → Option Int
  | 0 => none
  | n+1 => some (if n % 2 == 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2))

private def textBound (s : String) : Nat :=
  let bytes := s.toUTF8.data
  1 + (List.range 7).foldl (fun n i => 256 * n + (bytes[i]?.getD 0).toNat) 0

/-- Missing or contradictory bounds cannot rule out a group. The seven-byte
    string prefix is lossy, so use it only to reject impossible equalities. -/
private def ScanChunk.overlaps (chunk : ScanChunk) (sf : ScanFilterSpec) : Bool :=
  if let some (.scalar (.text s)) := sf.val then
    sf.op != .eq || chunk.lower == 0 || chunk.upper < chunk.lower ||
      (chunk.lower ≤ textBound s && textBound s ≤ chunk.upper)
  else
  let literal := match sf.val with
    | some (.scalar (.num q)) => if q.den == 1 then some q.num else none
    | some (.scalar (.date d)) => some d
    | _ => none
  match literal, scanBound chunk.lower, scanBound chunk.upper with
  | some v, some lo, some hi =>
    if hi < lo then true else
    match sf.op with
    | .eq => lo ≤ v && v ≤ hi
    | .gt => hi > v
    | .ge => hi ≥ v
    | .lt => lo < v
    | .le => lo ≤ v
    | _ => true
  | _, _, _ => true

/-- Price only retained columns in groups that can match every pushed
    predicate. No rows or groups are removed by this estimate. -/
private def ScanLayout.cost (layout : ScanLayout) (cols : List Nat)
    (filters : List ScanFilterSpec) : Option (Nat × Bool) := do
  guard (!layout.groups.isEmpty)
  let mut bytes := 0
  let mut pruned := false
  for group in layout.groups do
    if filters.all (fun sf => (group[sf.col]?).all (·.overlaps sf)) then
      for col in cols do
        let chunk ← group[col]?
        bytes := bytes + chunk.bytes
    else pruned := true
  return (bytes, pruned)

/-- Prefer the base layout unless actual group skipping saves at least
    one fifth of the bytes. A compression difference alone is insufficient. -/
def chooseScanLayout (layouts : List ScanLayout) (cols : List Nat)
    (filters : List ScanFilterSpec) : Nat := Id.run do
  if filters.isEmpty || cols.isEmpty then return 0
  let some base := layouts.find? (·.id == 0) | return 0
  let some (budget,_) := base.cost cols filters | return 0
  let mut best := 0
  let mut cost := budget
  for layout in layouts do
    if layout.id != 0 then
      if let some (bytes,true) := layout.cost cols filters then
        if bytes < cost && 5 * bytes ≤ 4 * budget then
          best := layout.id
          cost := bytes
  return best

end SummonDB.Physical
