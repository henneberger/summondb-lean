import SummonDB.Storage.AdvancedJoin

namespace SummonDB.Storage.AdvancedJoin

structure Region where
  minX : ℚ
  maxX : ℚ
  minY : ℚ
  maxY : ℚ
  points : List (ℚ × ℚ × Nat)

namespace Region

abbrev Point := ℚ × ℚ × Nat

def enclose (a : Point) (rest : List Point) : Region :=
  rest.foldl (fun b p => ⟨min b.minX p.1, max b.maxX p.1, min b.minY p.2.1,
    max b.maxY p.2.1, p :: b.points⟩) ⟨a.1,a.1,a.2.1,a.2.1,[a]⟩

def partition (target : Nat) : Nat → Bool → List Point → List Region
  | _, _, [] => []
  | 0, _, p :: ps => [enclose p ps]
  | fuel+1, byX, p :: ps =>
    if ps.length < target then [enclose p ps] else
      let axis := fun q : Point => if byX then q.1 else q.2.1
      let ordered := (p :: ps).mergeSort fun x y => decide (axis x ≤ axis y)
      let mid := ordered.length / 2
      partition target fuel (!byX) (ordered.take mid) ++
        partition target fuel (!byX) (ordered.drop mid)

def gap (x lo hi : ℚ) := max 0 (max (lo-x) (x-hi))

def candidates (tree : List Region) (x y radiusSq : ℚ) :=
  tree.flatMap fun b =>
    let dx := gap x b.minX b.maxX
    let dy := gap y b.minY b.maxY
    if dx*dx + dy*dy ≤ radiusSq then b.points.map (fun p => p.2.2) else []

def point (r : Row) (c : Nat) : Option (ℚ × ℚ) := do
  let .array [.num x,.num y] := r.atCol c | none
  return (x,y)

end Region

private def admit (p : Pred) (l r out : Table) : Option Lookup :=
  if h : out = joinRows .inner p l r then some ⟨l,r,.inner,p,none,out,h⟩ else none

private def emitIds (p : Pred) (a : Row) (payload : Array Row) (ids : List Nat) :=
  (ids.mergeSort (fun i j => decide (i ≤ j))).filterMap fun i => do
    let b ← payload[i]?
    guard (test p (a ++ b))
    return a ++ b

def Lookup.spatial (w c d target depth : Nat) (radiusSq : ℚ) (l r : Table) : Option Lookup :=
  let p := Pred.gt (.lit (.num radiusSq)) (.call .squaredDistance (.col c) (.col (w+d)))
  let pts := r.zipIdx.filterMap fun (b,i) => (Region.point b d).map fun xy => (xy.1, xy.2, i)
  let tree := Region.partition (max 1 target) depth true pts
  let payload := r.toArray
  let out := l.flatMap fun a =>
    match Region.point a c with
    | none => []
    | some (x,y) => emitIds p a payload (Region.candidates tree x y radiusSq)
  admit p l r out

def Lookup.inequality (w c d target depth : Nat) (l r : Table) : Option Lookup :=
  let p := Pred.gt (.col c) (.col (w+d))
  let pts := r.zipIdx.filterMap fun (b,i) => (b.atCol d).number?.map fun x => (x,x,i)
  let tree := Region.partition (max 1 target) depth true pts
  let payload := r.toArray
  let out := l.flatMap fun a =>
    match (a.atCol c).number? with
    | none => []
    | some x =>
      let ids := tree.flatMap fun b =>
        if b.minX < x then b.points.map (·.2.2) else []
      emitIds p a payload ids
  admit p l r out

end SummonDB.Storage.AdvancedJoin
