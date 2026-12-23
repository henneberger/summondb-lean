import SummonDB.Portfolio.JoinFactors
import SummonDB.Portfolio.MeasureFactors
import SummonDB.Portfolio.Geography
import SummonDB.Portfolio.PartitionRanks
import SummonDB.Portfolio.OrderUnits
import SummonDB.Portfolio.Guarded
import SummonDB.Portfolio.FinalGroups
import SummonDB.Portfolio.Advisor
import SummonDB.Portfolio.JoinIndex
import SummonDB.Portfolio.Rollup
import SummonDB.Portfolio.Rank
import SummonDB.Portfolio.Bitmap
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
  orderBounds : Option (List (String × Int × Int × Nat)) := none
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
  varying : Bool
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

def estimateGroups (pins : List Pin) (c : Candidate) : Nat :=
  let stats := pins.flatMap Pin.ndv
  c.keys.foldl (fun n k =>
    let col := match k with
      | "bucket_year" => 8
      | "bucket_month" => 96
      | "l_year" | "o_year" => 8
      | "nation" | "supp_nation" | "cust_nation" => (stats.lookup "n_name").getD 25
      | "supplier_no" => (stats.lookup "l_suppkey").getD 100000
      | _ => (stats.lookup k).getD 1000000
    n * (col + 1)) 1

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

-- For each orders file the identity includes exactly the potentially
-- intersecting lineitem inputs. Non-overlap is the only safe pruning proof.
private abbrev FileEntry := String × String
private abbrev Bounds := Std.HashMap String (Int × Int × Nat)

-- Index nonoverlapping runs by upper endpoint. This is the common sorted
-- layout. For overlapping runs retain all intersecting files. Unknown bounds
-- always participate, including a file with no visible output rows.
private def related (p q : Pin) : String → List FileEntry := Id.run do
  let left : Bounds := Std.HashMap.ofList (p.orderBounds.getD [])
  let right : Bounds := Std.HashMap.ofList (q.orderBounds.getD [])
  let mut known : Array (Int × Int × FileEntry) := #[]
  let mut unknown := []
  for f in q.files do
    match right[f.1]? with
    | some (lo,hi,_) =>
      if lo ≤ hi then known := known.push (lo,hi,f) else unknown := f :: unknown
    | none => unknown := f :: unknown
  let runs := known.qsort (fun x y => x.1 < y.1)
  let disjoint := (List.range (runs.size-1)).all fun i => decide (runs[i]!.2.1 < runs[i+1]!.1)
  return fun a => Id.run do
    let some (lo,hi,_) := left[a]? | return q.files.toList
    if lo > hi then return q.files.toList
    let mut start := 0
    if disjoint then
      let mut stop := runs.size
      for _ in [:runs.size] do
        if start >= stop then break
        let i := (start+stop)/2
        if runs[i]!.2.1 < lo then start := i+1 else stop := i
    let mut overlaps := unknown
    for i in [start:runs.size] do
      let (l,h,f) := runs[i]!
      if l > hi then break
      if h ≥ lo then overlaps := f :: overlaps
    return overlaps.reverse

def makeTarget (pins : List Pin) (id version : String) (c : Candidate) : Except String Published := do
  let some p := pins.find? (·.name == c.fact) | throw "unknown fact"
  if OrderUnits.enabled c then
    let some lines := pins.find? (·.name == "lineitem") | throw "missing lines"
    let dims ← (c.deps.erase "lineitem").mapM fun name => do
      let some d := pins.find? (·.name == name) | throw ("missing dependency " ++ name)
      pure (frame [name,d.uuid,d.snapshot,d.mapping])
    let program := frame ([version,c.build,p.mapping,lines.uuid,lines.mapping] ++ dims)
    let neighbors := related p lines
    let files := p.files.map fun (a,v) =>
      (a,frame (v :: (neighbors a).map fun (b,w) => frame [b,w]))
    return ⟨id,program,p.uuid,files⟩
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
  if !OrderUnits.enabled c then return (c.deps.map rows).sum + joinVolume pins c
  let some p := pins.find? (·.name == "orders") | return rows "orders" + rows "lineitem"
  let some q := pins.find? (·.name == "lineitem") | return rows "orders" + rows "lineitem"
  let neighbors := related p q
  let leftCounts : Bounds := Std.HashMap.ofList (p.orderBounds.getD [])
  let rightCounts : Bounds := Std.HashMap.ofList (q.orderBounds.getD [])
  let mut peak := 0
  for (a,_) in p.files do
    let left := (leftCounts[a]?.map (·.2.2)).getD p.records
    let right := min q.records ((neighbors a).map fun (b,_) =>
      (rightCounts[b]?.map (·.2.2)).getD q.records).sum
    peak := max peak (left + right)
  return peak + ((c.deps.erase "lineitem").map rows).sum

private def literal (s : String) := "'" ++ s.replace "'" "''" ++ "'"

def buildSql (pins : List Pin) (c : Candidate) (keep rebuild : List String)
    (stable : Bool) (deltaOnly := false) : Except String (Option String) := do
  if deltaOnly && (stable || rebuild.isEmpty || keep.isEmpty || c.whole) then return none
  if !OrderUnits.enabled c then
    if deltaOnly then
      let src := "(FROM units_" ++ c.fact ++ " WHERE " ++ membership rebuild ++ ")"
      return some (c.build.replace "@unit" src)
    return refreshSql c keep rebuild stable
  if stable then return none
  let some p := pins.find? (·.name == "orders") | throw "missing orders"
  let some q := pins.find? (·.name == "lineitem") | throw "missing lines"
  let neighbors := related p q
  let mut units := #[]
  if !deltaOnly && !keep.isEmpty then units := units.push ("FROM @old WHERE " ++ membership keep)
  -- Preserve a typed empty relation when the last order file is removed.
  let names := if keep.isEmpty && rebuild.isEmpty then [""] else rebuild
  for a in names do
    let bs := if a.isEmpty then [] else (neighbors a).map Prod.fst
    let src := "(FROM units_orders WHERE " ++ membership [a] ++ ")"
    let dep := "(FROM units_lineitem WHERE " ++ membership bs ++ ")"
    let sql := (c.build.replace "@unit" src).replace "@lines" dep
    units := units.push ("SELECT " ++ literal a ++ " AS filename,* FROM (" ++ sql ++ ")")
  -- Bound simultaneous branches by the same scratch allowance as admission.
  -- Batching amortizes cursor setup when foreground requests are continuous.
  let rows := fun n => ((pins.find? (·.name == n)).map Pin.records).getD 0
  let peak := max 1 (workingRows pins c rows * 48)
  let batch := max 1 (min 4 (4000000000 / peak))
  let mut batches := #[]
  for j in [:(units.size + batch - 1) / batch] do
    let i := j * batch
    batches := batches.push (String.intercalate " UNION ALL " (units.extract i (i+batch)).toList)
  return some (String.intercalate "\nUNION ALL /* serial unit */\n" batches.toList)

-- Relative build work against a full direct scan. Different from state
-- width: distinct grouping and ranking can emit tiny but costly outputs.
def setupFactor (c : Candidate) : Nat :=
  if (finalGroupCost c (fun _ => 1)).isSome then 6
  else if (partitionRankCost c (fun _ => 1)).isSome then
    if c.fact == "partsupp" then 40 else if c.keys.contains "bucket" then 24 else 4
  else if isRankedInventory c then 16
  else if isDictionary c then 6
  else if OrderUnits.enabled c then 2
  else joinBuildFactor c

def reusablePlans (qs : List Query) (joint : Bool) (rolling : Bool := false) :=
  let units := OrderUnits.candidates qs joint ++ Geography.candidates qs joint
  -- Prefer bounded joins over duplicate unbounded folds for the same roots.
  let covered := units.flatMap fun c => c.readers.map Prod.fst
  let general := (rollups qs rolling ++ markets qs rolling).filter (fun c => !c.readers.all (fun r => covered.contains r.1))
  partitionRanks qs ++ units ++ finalGroups qs ++ guardedPlans qs ++
  general ++ ranks qs ++ bitmaps qs joint ++ joinIndexes qs joint

def indexCost (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) :=
  partitionRankCost c rows <|> OrderUnits.cost c rows <|> finalGroupCost c rows <|> guardedCost c rows <|>
  rankGroups c rows <|> cubeCost c rows <|> bitmapGroups c rows <|> joinGroups c rows

-- Generic factors enter the same byte-constrained search as specialized
-- rollups. Per-file key cardinality is an estimate only. Publication uses
-- measured compressed bytes. Column statistics are scoped to source pins.
def multiplicity (c : Candidate) : Bool := (c.build.splitOn " AS __factor_count").length > 1

def factorHint (pins : List Pin) (c : Candidate) : Option (Nat × Nat × Nat) := do
  let m := (c.build.splitOn " AS __measure").length - 1
  guard (m > 0 || multiplicity c)
  let fact ← pins.find? (·.name == c.fact)
  let stats := (pins.filter fun p => (c.fact :: c.deps).contains p.name).flatMap Pin.ndv
  let cardinality := fun (keys : List String) => keys.foldl (fun acc k =>
    let d := match k with
      | "bucket_month" => 96
      | "bucket_year" => 8
      | _ => (stats.lookup k).getD fact.records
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
