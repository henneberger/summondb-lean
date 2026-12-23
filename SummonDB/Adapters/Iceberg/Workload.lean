import SummonDB.Optimizer.Workload
import SummonDB.Portfolio.CustomerRevenue
import SummonDB.Portfolio.Iceberg
import SummonDB.Portfolio.Temporal

/-! Physical workload planning for pinned Iceberg relations. Batch demand
and completed events normalize to one request before candidate generation.
Profile keys estimate demand and never authorize a reader. -/
namespace SummonDB.Portfolio.Fold.Temporal
open Lean
-- Only a conjunct implies coverage. Never descend through OR or NOT.
private def textKeys := ["l_linestatus","l_returnflag","l_shipmode","o_orderstatus","o_orderpriority"]

private partial def equalities (j : Json) : List Pred := Id.run do
  if txt j "type" == "CONJUNCTION_AND" then
    return (items j "children").flatMap equalities
  if txt j "type" != "COMPARE_EQUAL" then return []
  let some k := col (field j "left") | return []
  let some i := textKeys.idxOf? k | return []
  let rhs := field j "right"
  let lit := field rhs "literal"
  if txt rhs "class" != "CONSTANT" || txt lit "kind" != "STRING" then return []
  let v := txt lit "text"
  if !v.toList.all (fun c => c.isAlphanum || c == ' ' || c == '-') then return []
  return [.eq (.col i) (.lit (.text v))]

def predicates (q : Query) : List Pred :=
  ((root q).map fun n => equalities (field n "where_clause")).getD []

private def domainSql : Pred → Option String
  | .eq (.col i) (.lit (.text v)) => do
    let k ← textKeys[i]?
    return k ++ " = '" ++ v.replace "'" "''" ++ "'"
  | .and a b => do return (← domainSql a) ++ " AND " ++ (← domainSql b)
  | _ => none

-- Lower just the stable conjuncts over the projected text columns. All
-- residuals (including dates) stay in the original aggregate readers.
-- Reuse the optimizer's partial-domain rule for discovery and coverage.
def filtered (common : List (List Pred)) (c : Candidate) : List Candidate := Id.run do
  if c.readers.length < 2 then return []
  let mut roots := #[]
  for (i,_) in c.readers do
    let p :: ps := common[i]?.getD [] | return []
    roots := roots.push ([.filter (ps.foldl Pred.and p) 0, .scan c.fact] : DAG.Graph)
  let sources : Schemas := fun t =>
    if t == c.fact then some (textKeys.map fun _ => .scalar .text) else none
  let some q := OptimizationRequest.ofRoots sources roots.toList | return []
  return (Optimizer.sharedDomains q.plan c.fact).filterMap fun domain => do
    guard (q.plan.roots.all fun r =>
      (Rules.Storage.matchPartialDomain c.fact domain q.plan.graph r).isSome)
    let sql ← domainSql domain
    return {c with build := c.build.replace " FROM @unit" (" FROM @unit WHERE " ++ sql)}

end SummonDB.Portfolio.Fold.Temporal

namespace SummonDB.Adapters.Iceberg.Workload
open Lean Portfolio Portfolio.Iceberg Portfolio.Fold Generation

structure Event where
  query : Query
  micros : Nat
  producer : Option String := none
  busy : Bool := false
  deriving FromJson, Inhabited

structure Request where
  pins : List Pin
  history : List Event
  previous : List Published
  budget : Nat
  sizes : List (String × Nat)
  cached : List String
  excluded : List String
  recent : Nat
  priors : List (String × Nat) := []
  -- Explicit offline provisioning. The caller supplies independent templates
  -- and pays setup before serving. Keep memory and publication gates intact.
  prebuild : Option Bool := none
  sharedInputsOnly : Option Bool := none
  genericOnly : Option Bool := none
  deriving FromJson

-- Normalize literal values and source offsets but retain identifier,
-- operator, result types and tree topology. Use full equality for grouping.
private partial def normalize (j : Json) : Json :=
  match j with
  | .arr xs => .arr (xs.map normalize)
  | .obj m =>
    if (j.getObjValAs? String "class").toOption == some "CONSTANT" then .str "?"
    else Json.mkObj <| m.fold (fun acc k v =>
      if k == "query_location" || k == "query_location_length" then acc
      else (k,normalize v) :: acc) []
  | x => x

def shape (q : Query) := frame [(normalize q.ast).compress, (toJson q.types).compress]

structure Sample where
  latest : Query
  count : Nat
  hits : List (String × Nat)
  quiet : List Nat
  key : String
  common : List Pred
  deriving Inhabited

private def mean (xs : List Nat) : Nat := xs.sum / max 1 xs.length

private def summarize (history : List Event) : List Sample := Id.run do
  let mut profiles : Array Sample := #[]
  let mut pos : Std.HashMap String Nat := {}
  for event in history do
    let key := shape event.query
    let i := pos[key]?.getD profiles.size
    if i == profiles.size then
      profiles := profiles.push ⟨event.query,0,[],[],key,Temporal.predicates event.query⟩
      pos := pos.insert key i
    profiles := profiles.modify i fun p =>
      {latest := event.query, count := p.count + 1,
       common := p.common.filter (Temporal.predicates event.query).contains,
       key := key,
       quiet := if event.producer.isSome || event.busy then p.quiet else event.micros :: p.quiet,
       hits := match event.producer with
         | some id => (id,event.micros) :: p.hits
         | none => p.hits}
  return profiles.toList

def catalog (qs : List Query) (common : List (List Pred)) (varying := true) (joint := true) : List Candidate := Id.run do
  let mut out : Array Candidate := #[]
  let dates := temporal qs
  let variants := dates.flatMap (Temporal.filtered common)
  -- Fixed bindings only license additional literal-dependent producers.
  -- Reusable producers compete in every workload.
  let fixed := if varying then [] else candidates qs joint ++ lookups qs joint
  let base := reusablePlans qs joint true
  let shared := if joint then MeasureFactors.separateGrains qs ++ sharedSuppliers qs else []
  let extra := variants ++ dates ++ CustomerRevenue.candidates qs ++ sparseComments qs
  for c in extra ++ shared ++ base ++ measureFactors qs joint ++ joinFactors qs joint ++ fixed do
    if !joint && (c.readers.map Prod.fst).eraseDups.length > 1 then continue
    if !joint then out := out.push c
    else if let some i := out.findIdx? (fun d => d.fact == c.fact && d.build == c.build &&
        d.deps == c.deps && d.whole == c.whole) then
      out := out.modify i fun d =>
        let readers := c.readers.foldl (fun rs r =>
          if (rs.lookup r.1).isSome then rs else rs ++ [r]) d.readers
        {d with readers}
    else out := out.push c
  return out.toList

def producerId (c : Candidate) := toString (hash (c.fact,c.build))

def targetFor (pins : List Pin) (c : Candidate) : Except String Published := do
  makeTarget pins (producerId c) "online-v1" c

def same (p q : Published) :=
  p.program == q.program && p.uuid == q.uuid && p.files == q.files

-- Retain one direct estimate per active shape. Never infer the cost of
-- direct execution from the latency of a different plan.
private def baseline (req : Request) (s : Sample) :=
  if !s.quiet.isEmpty then mean s.quiet
  else (req.priors.lookup s.key).getD 0

-- A busy sample only counts against a baseline established independently
-- of the current build. Forget the pressure signal after one observation
-- interval, so pausing cannot prevent the next admission indefinitely.
private def pressure (req : Request) (profiles : List Sample) : Nat := Id.run do
  let mut actual := 0
  let mut normal := 0
  let mut count := 0
  for e in req.history.drop (req.history.length - req.recent) do
    if !e.busy || e.producer.isSome then continue
    let key := shape e.query
    let some s := profiles.find? (·.key == key) | continue
    if s.quiet.isEmpty && (req.priors.lookup key).isNone then continue
    normal := normal + baseline req s
    actual := actual + e.micros
    count := count + 1
  return if count >= 2 && normal > 0 then actual * 100 / normal else 100

-- A small side index can leave almost the entire query in the reader.
-- Charge retained grouping, sorting, distinct and joins on the surviving
-- input volume. Each weight is a heuristic in equivalent scan passes.
private def residualPrice (sql : String) (scan residual us : Nat) : Nat :=
  let has := fun token => decide ((sql.splitOn token).length > 1)
  let weight := (if has "GROUP BY" then 1 else 0) +
    (if has "ORDER BY" then 1 else 0) +
    (if has "DISTINCT" then 2 else 0) +
    (if has "JOIN " || has " , " || has ", @state" then 1 else 0)
  let retained := min scan residual
  let extra := weight * retained
  let estimate := 500 + us * (residual + extra) / (scan + extra)
  -- Require 5% headroom before speculating on an unmeasured route.
  if estimate * 20 >= us * 19 then max us estimate else estimate

structure Demand where
  request : Request
  profiles : List Sample
  observed : Bool
  varying : Bool := true
  joint : Bool := true
  updatesBp : Nat := 0

def Demand.fromHistory (req : Request) : Demand :=
  {request := req, profiles := summarize req.history, observed := true}

def Demand.fromBatch (input : Input) : Demand :=
  let profiles := input.queries.map fun q =>
    Sample.mk q input.repeats [] [] (shape q) (Temporal.predicates q)
  let request : Request :=
    {pins := input.pins, history := [], previous := input.previous, budget := input.budget,
     sizes := input.measured, cached := [], excluded := input.excluded, recent := 0}
  {request, profiles, observed := false, varying := input.varying, joint := input.joint, updatesBp := input.updatesBp}

-- All callers share candidate identity, generation reconciliation, pricing,
-- admission and reader assignment. Only the source of demand differs.
def optimize (d : Demand) : Except String Json := do
  let req := d.request
  unless (req.pins.map Pin.name).Nodup do throw "duplicate pin"
  let offline := req.prebuild.getD false
  let sharedOnly := req.sharedInputsOnly.getD false
  let background := d.observed && !offline
  let profiles := d.profiles
  let qs := profiles.map (·.latest)
  let rows := fun n => ((req.pins.find? (·.name == n)).map Pin.records).getD 0
  let costs := profiles.map fun s =>
    if d.observed then baseline req s else 100000 + ((tables s.latest.ast).map rows).sum
  -- With only contended observations, wait for a clean direct sample.
  let priors := (profiles.zip costs).filterMap fun (s,us) =>
    if us == 0 then none else some (s.key,us)
  -- The scan may be larger than the entire block cache. Require some
  -- resident input, pricing uncached files instead of waiting forever
  -- for every file to have a block resident simultaneously.
  let coverage := req.pins.map fun p =>
    let warm := p.files.foldl (fun n f => if req.cached.contains f.1 then n+1 else n) 0
    (p.name, p.records * warm / max 1 p.files.size)
  let fileCount := fun n => ((req.pins.find? (·.name == n)).map (·.files.size)).getD 0
  let mut offers := #[]
  let mut routes := []
  let mut actions : List Action := []
  let mut cold := 0
  let mut factors := #[]
  for (c,idx) in (catalog qs (profiles.map Sample.common) d.varying d.joint).zipIdx do
    -- Optional diagnostic for cross-root reuse. Normal planning admits
    -- every candidate regardless of template count or physical grain.
    if req.genericOnly.getD false && (factorHint req.pins c).isNone then continue
    if sharedOnly && (c.readers.map Prod.fst).eraseDups.length < 2 then continue
    -- Only distinct join consumers establish early demand. Multiple
    -- first-time calendar queries do not establish a stable filter.
    let early := (isSupplierProjection c || multiplicity c || !c.edges.isEmpty) &&
      (c.readers.map Prod.fst).eraseDups.length ≥ 2
    if background && !early && c.readers.any (fun (i,_) => profiles[i]!.count < 2) then continue
    let target ← targetFor req.pins c
    let target := if d.joint then target else {target with id := target.id ++ "-" ++ toString idx}
    let id := target.id
    if req.excluded.contains id then continue
    let old := (req.previous.find? (·.id == id)).getD default
    let stable := same old target
    -- Reserve half the shared execution pool for the foreground.
    -- Budget 48 bytes per joined dependency row for hash build and
    -- payload. Published Parquet bytes alone do not bound join memory.
    if !stable && workingRows req.pins c rows * 48 > 4000000000 then continue
    let inputs := (c.fact :: c.deps).eraseDups
    let total := (inputs.map rows).sum
    let warm := (inputs.map (fun n => (coverage.lookup n).getD 0)).sum
    if background && !stable && total > 0 && (coverage.lookup c.fact).getD 0 == 0 then
      cold := cold + 1
      continue
    let transfer ← reconcile (keys old) (keys target)
    let pairs := target.files.toList.zip transfer.toList
    let keep := (pairs.filter (·.2.isSome)).map (·.1.1)
    let rebuild := (pairs.filter (·.2.isNone)).map (·.1.1)
    let files := max 1 target.files.size
    let grain := estimateGroups req.pins c
    let n := if c.whole then grain else if c.deps.isEmpty then min (rows c.fact) (files * grain) else files * grain
    let hint := factorHint req.pins c <|> temporalGroups c rows <|> CustomerRevenue.cost c rows <|> indexCost c rows
    let (groups,width,_) := hint.getD (n, 8 + 5 * ((c.build.splitOn " AS m").length - 1), n)
    let filtered := (c.build.splitOn " FROM @unit WHERE ").length > 1 && (temporalGroups c rows).isSome
    let groups := if filtered then groups / 2 else groups
    let estimate := 8192 + groups * width
    -- This worker is bound to immutable pins. Remember measured sizes
    -- even after eviction or a failed fit to avoid oversized rebuilds.
    let bytes := (req.sizes.lookup id).getD estimate
    if multiplicity c && c.deps.isEmpty then
      factors := factors.push (FactorOffer.mk id c groups)
    let mut setup := 0
    for (i,reader) in c.readers do
      let s := profiles[i]!
      -- Price against the single-pass execution path. Avoid a small
      -- lookup that only eliminates work already removed by factorization.
      if (immediate s.latest).isSome && !multiplicity c && !isSupplierProjection c && !isRankedInventory c && (partitionRankCost c rows).isNone then continue
      let us := costs[i]!
      let scan := 100000 + ((tables s.latest.ast).map rows).sum
      let residual := if multiplicity c then groups + remainingRows s.latest c rows
                      else if (joinGroups c rows).isSome then joinResidual reader groups rows
                      else if filtered then groups else (hint.map (·.2.2)).getD
                        (groups + if c.whole || c.keys.contains "supplier_no" then
                          ((tables s.latest.ast).filter (· != c.fact) |>.map rows).sum else 0)
      -- Competing lookups have similar residual work. A finalized group or
      -- ranked answer eliminates that residual and must be priced separately.
      let predicted := if multiplicity c || (joinGroups c rows).isSome then residualPrice reader scan residual us
                       else 500 + us * residual / scan
      -- The factored inventory query already scans partsupp just once.
      -- For this shared projection only, attribute a quarter of service
      -- time to file access. Charge the same fraction to construction.
      let tablesRead := (tables s.latest.ast).eraseDups
      let fileTime := us / (4 * max 1 (tablesRead.map fileCount).sum)
      let avoided := (inputs.filter tablesRead.contains).map fileCount |>.sum
      let predicted := if isSupplierProjection c then
          us - fileTime * (avoided - 1) + 500
        else predicted
      let measured := s.hits.filterMap fun (k,t) => if k == id then some t else none
      let read := if !measured.isEmpty && stable then mean measured
        else if (finalGroupCost c rows).isSome || (partitionRankCost c rows).isSome ||
            (guardedCost c rows).isSome || OrderUnits.enabled c then predicted
        else max (mean (s.hits.map Prod.snd)) predicted
      routes := Route.mk id i [id] (s.count * read) :: routes
      let buildRows := 100000 + joinVolume req.pins c + rows c.fact + (c.deps.map rows).sum
      let charge := if (immediate s.latest).isSome && !isSupplierProjection c then
          us * buildRows / (100000 + (tablesRead.map rows).sum)
        else if isSupplierProjection c then
          fileTime * (inputs.map fileCount).sum + 3 * us * buildRows / (4 * (100000 + (tablesRead.map rows).sum))
        else us * buildRows / scan
      setup := max setup charge
    -- The bounded order join needs serial staging only for multiple units.
    let factor := if OrderUnits.enabled c && files == 1 then 1 else setupFactor c
    let warm := if background then warm else total
    let full := setup * factor * (2 * total - warm) / max 1 total
    let build := if stable then 0 else 1000 + full * rebuild.length / files + (if keep.isEmpty then 0 else groups)
    -- A selective scan is a poor proxy for updating a large hash table
    -- on EVERY input row. Use a throughput floor for full grouped builds
    -- whose intermediate state exceeds a 32 MiB working set.
    let build := if !stable && (c.whole || (factorHint req.pins c).isSome) && groups * (width + 32) > 32 * 1024 * 1024 &&
        (c.build.splitOn " GROUP BY ").length > 1 then max build (rows c.fact / 50) else build
    offers := offers.push (Producer.mk id bytes (if offline then 0 else build + full * d.updatesBp / 10000))
    actions := actions ++ [Action.mk target c.fact keep transfer rebuild (old.files.size - keep.length)
      (← buildSql req.pins c keep rebuild stable) c.readers bytes
      (← buildSql req.pins c keep rebuild stable true)]
  let paired := combinations qs rows factors.toList
  for p in paired do
    let s := profiles[p.i]!
    let measured := s.hits.filterMap (fun (k,t) => if k == p.id then some t else none)
    let scan := 100000 + ((tables s.latest.ast).map rows).sum
    -- Two factor scans still pay for the residual join. Use the same
    -- headroom and grouping charge as a one-factor reader. Otherwise
    -- fixed scan startup alone can reward an uncompressed copy.
    let unchanged := [p.a,p.b].all fun id =>
      actions.any fun a => a.target.id == id && a.build.isNone
    let read := if measured.isEmpty || !unchanged then residualPrice p.reader scan p.groups costs[p.i]! else mean measured
    routes := Route.mk p.id p.i [p.a,p.b] (s.count * read) :: routes
  let direct := (profiles.zip costs).map fun (s,us) => s.count * us
  let slowdown := pressure req profiles
  let (decision,deferred) ← admit direct.toArray offers routes req.budget slowdown background sharedOnly
  let served := decision.routes
  let admitted := assignReaders actions decision paired
  -- Once the portfolio settles, amortize profiling over more completed
  -- events. A generation is always checked again before a read.
  let settled := deferred.isEmpty && !admitted.isEmpty && admitted.all (·.build.isNone)
  let explain := decision.routes.zipIdx.map fun (id,i) =>
    if id != "direct" then "admitted " ++ id
    else
      let options := actions.filter fun (a : Action) => a.readers.any (·.1 == i)
      if options.isEmpty then "direct: no supported fold"
      else if options.all (·.estimate > req.budget) then "direct: budget"
      else "direct: portfolio cost or capacity"
  let retry := req.sizes.isEmpty && !admitted.isEmpty &&
    actions.any fun (a : Action) => a.estimate <= req.budget && decision.bytes + a.estimate > req.budget &&
      a.readers.any fun (i,_) => decision.routes[i]? == some "direct"
  return Json.mkObj [("reprice",toJson retry),("estimates",toJson (offers.map fun o => (o.id,o.bytes,o.cost))),
    ("explain",toJson explain),("idle",toJson (admitted.all (·.build.isNone))),
    ("estimatedBytes",toJson decision.bytes),("cost",toJson decision.cost),("lowerBound",toJson decision.lowerBound),
    ("cadence",toJson (if settled then 4 else 1)),("slowdown",toJson slowdown),("pressure",toJson (decide (slowdown > 125))),("deferred",toJson deferred),
    ("priors",toJson priors),("actions",toJson admitted),("examples",toJson qs),
    ("counts",toJson (profiles.map (·.count))),("routes",toJson served),
    ("cold",toJson cold),("estimatedUs",toJson decision.cost),("baselineUs",toJson direct.sum)]

end SummonDB.Adapters.Iceberg.Workload
