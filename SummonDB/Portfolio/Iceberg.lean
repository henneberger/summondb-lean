import SummonDB.Portfolio.JoinFactors
import SummonDB.Portfolio.MeasureFactors
import SummonDB.Portfolio.Advisor
import SummonDB.Adapters.Iceberg.Generation

namespace SummonDB.Portfolio.Iceberg
open Lean SummonDB.Adapters.Iceberg.Generation Fold

structure Pin where
  name : String
  uuid : String
  snapshot : String
  mapping : String
  files : Array (String × String)
  records : Nat
  ndv : List (String × Nat)
  deriving FromJson, ToJson

structure Published where
  id : String
  program : String
  uuid : String
  files : Array (String × String)
  deriving FromJson, ToJson, Inhabited

structure Input where
  pins : List Pin
  queries : List Query
  budget : Nat
  repeats : Nat
  updatesBp : Nat
  joint : Bool
  previous : List Published
  excluded : List String
  measured : List (String × Nat)
  deriving FromJson

structure Action where
  target : Published
  fact : String
  keep : List String
  sources : Array (Option Nat)
  rebuild : List String
  withdrawn : Nat
  build : Option String
  readers : List (Nat × String)
  estimate : Nat
  delta : Option String
  deriving ToJson

def keys (p : Published) : Array FileKey :=
  p.files.map fun (file,v) => ⟨p.uuid,file,p.program,some v⟩

private def membership (files : List String) :=
  if files.isEmpty then "false" else
  "filename IN (" ++ csv (files.map fun f => "'" ++ f.replace "'" "''" ++ "'") ++ ")"

/-- Empty units are recorded in the inventory even when their aggregate
produces zero rows. On removal alone, project the surviving contributions.
The executor binds @old to a leased immutable relation. -/
def refreshSql (c : Candidate) (keep rebuild : List String) (stable : Bool) : Option String :=
  if stable then none
  else
    let source := "units_" ++ c.fact
    let unit := if keep.isEmpty && !rebuild.isEmpty then source
                else "(FROM " ++ source ++ " WHERE " ++ membership rebuild ++ ")"
    let fresh := c.build.replace "@unit" unit
    let carried := "FROM @old WHERE " ++ membership keep
    if keep.isEmpty then some fresh
    else if rebuild.isEmpty then some carried
    else some ("(" ++ fresh ++ ") UNION ALL " ++ carried)

def makeTarget (pins : List Pin) (id version : String) (c : Candidate) : Except String Published := do
  let some p := pins.find? (·.name == c.fact) | throw "unknown fact"
  let deps ← c.deps.mapM fun name => do
    let some d := pins.find? (·.name == name) | throw ("missing dependency " ++ name)
    pure (frame [name,d.uuid,d.snapshot,d.mapping])
  let program := frame ([version,c.build,p.mapping] ++ deps)
  let files := if c.whole then #[("whole",p.snapshot)] else p.files
  return ⟨id,program,p.uuid,files⟩

-- Price a high-fanout spanning tree. DuckDB can choose a low-NDV
-- bridge first even when there is a selective path around a cycle.
-- Use the smallest distinct domains first for conservative scratch
-- even when the retained boundary histogram has just a few groups. These
-- statistics never establish uniqueness or authorize a semantic rewrite.
def joinVolume (pins : List Pin) (c : Candidate) : Nat := Id.run do
  if c.edges.isEmpty then return 0
  let names := c.fact :: c.deps
  let stats := names.map (fun name => pins.find? (·.name == name))
  let count := fun i => ((stats[i]?.join).map Pin.records).getD 0
  let domain := fun (k : Nat × String) =>
    min (count k.1) (((stats[k.1]?.join).bind (fun p => p.ndv.lookup k.2)).getD 1)
  let mut seen := [0]
  let mut volume := count 0
  let mut peak := volume
  for _ in c.deps do
    let mut best := none
    let mut divisor := 0
    for (a,b) in c.edges do
      if seen.contains a.1 == seen.contains b.1 then continue
      let width := max 1 (max (domain a) (domain b))
      if divisor == 0 || width < divisor then
        best := some (if seen.contains a.1 then b.1 else a.1)
        divisor := width
    let some next := best | break
    seen := next :: seen
    volume := (volume * count next + divisor - 1) / divisor
    peak := max volume peak
  return peak

-- Bound only the largest simultaneously live join. Missing cardinalities
-- charge the entire table. SQL branches are executed serially by the adapter.
def workingRows (pins : List Pin) (c : Candidate) (rows : String → Nat) : Nat := Id.run do
  if !c.grains.isEmpty then return rows c.fact
  return (c.deps.map rows).sum + joinVolume pins c

def buildSql (c : Candidate) (keep rebuild : List String)
    (stable : Bool) (deltaOnly := false) : Option String := do
  if deltaOnly then
    guard (!stable && !rebuild.isEmpty && !keep.isEmpty && !c.whole)
    let src := "(FROM units_" ++ c.fact ++ " WHERE " ++ membership rebuild ++ ")"
    return c.build.replace "@unit" src
  refreshSql c keep rebuild stable

def multiplicity (c : Candidate) : Bool := (c.build.splitOn " AS __factor_count").length > 1

def factorHint (pins : List Pin) (c : Candidate) : Option (Nat × Nat × Nat) := do
  let m := (c.build.splitOn " AS __measure").length - 1
  guard (m > 0 || multiplicity c)
  let fact ← pins.find? (·.name == c.fact)
  let stats := (pins.filter fun p => (c.fact :: c.deps).contains p.name).flatMap Pin.ndv
  let cardinality := fun (keys : List String) => keys.foldl (fun acc k =>
    let d := (stats.lookup k).getD fact.records
    acc * (1+d)) (max 1 fact.files.size)
  if !c.grains.isEmpty then
    let costs := c.grains.map fun (keys,count) =>
      (min fact.records (cardinality keys), 7 + 3 * keys.length + 6 * count)
    let groups := (costs.map Prod.fst).sum
    let bytes := (costs.map fun (n,width) => n * width).sum
    return (groups,(bytes + groups - 1) / max 1 groups,groups)
  let n := cardinality c.keys
  let rows := if c.deps.isEmpty then min fact.records n else n
  return (rows, 6 + 3 * c.keys.length + 6*m, rows)

def remainingRows (q : Query) (c : Candidate) (rows : String → Nat) : Nat :=
  let residual := (c.fact :: c.deps).foldl List.erase (tables q.ast)
  (residual.map rows).sum

structure FactorOffer where
  id : String
  c : Candidate
  groups : Nat
  deriving Inhabited

structure Combined where
  a : String
  b : String
  i : Nat
  reader : String
  groups : Nat

def Combined.id (x : Combined) := x.a ++ "+" ++ x.b

def combinations (qs : List Query) (rows : String → Nat) (xs : List FactorOffer) : List Combined := Id.run do
  let mut out := #[]
  for (x,j) in xs.zipIdx do
    for y in xs.drop (j+1) do
      for (i,_) in x.c.readers do
        if !y.c.readers.any (·.1 == i) then continue
        let some sql := JoinFactors.combine qs[i]! x.c y.c i | continue
        let rest := ((tables qs[i]!.ast).erase x.c.fact).erase y.c.fact
        out := out.push ⟨x.id,y.id,i,sql,x.groups+y.groups+(rest.map rows).sum⟩
  return out.toList

-- Each dependency is staged once. A composite reader is bound after both
-- segments have been validated, even if the reader also has a direct route.
def assignReaders (actions : List Action) (decision : Decision) (pairs : List Combined) : List Action :=
  actions.filterMap fun a => do
    guard (decision.states.contains a.target.id)
    let individual := a.readers.filter fun (i,_) => decision.routes[i]? == some a.target.id
    let combined := pairs.filterMap fun p => do
      guard (p.a == a.target.id && decision.routes[p.i]? == some p.id)
      return (p.i,p.reader)
    return {a with readers := individual ++ combined}

end SummonDB.Portfolio.Iceberg
