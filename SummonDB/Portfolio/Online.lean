import SummonDB.Adapters.Iceberg.Workload

/-! Foreground dispatch only. Match against the planner's catalog and
verify each generation before returning the residual SQL. -/
namespace SummonDB.Portfolio.Online
open Lean Iceberg Fold SummonDB.Adapters.Iceberg.Workload

structure Ready where
  examples : List Query
  routes : List String
  published : List Published
  pins : List Pin
  deriving FromJson, Inhabited

private def publishedRoute (r : Ready) (shapes : List String) (q : Query) : Except String Json := do
  let key := shape q
  let some i := shapes.idxOf? key | return .null
  let some id := r.routes[i]? | return .null
  if id == "direct" then return .null
  -- Most programs can be regenerated from a single incoming root.
  -- Retry the full family only when cross-root key or measure unions
  -- are needed to reconstruct the published program.
  let localOffers := catalog [q] [Temporal.predicates q]
  let single := (id.splitOn "+").all fun name =>
    localOffers.any (fun c => producerId c == name)
  -- Try only the roots that use this state. The complete family remains
  -- necessary if one of the original consumers chose another route.
  let active := r.routes.zipIdx.filterMap fun (route,j) =>
    if route == id then some j else none
  let family := active.map fun j => if j == i then q else r.examples[j]!
  let partialOffers := if single then [] else catalog family (family.map Temporal.predicates)
  let matched := !single && (id.splitOn "+").all fun name =>
    partialOffers.any (fun c => producerId c == name && (c.readers.lookup (active.idxOf i)).isSome)
  let offers := if single then localOffers else if matched then partialOffers else
    let qs := r.examples.set i q
    catalog qs (qs.map Temporal.predicates)
  let i := if single then 0 else if matched then active.idxOf i else i
  let mut verified := []
  for name in id.splitOn "+" do
    let some p := r.published.find? (·.id == name) | return .null
    let mut found := none
    for c in offers do
      if producerId c != name || !(c.readers.lookup i).isSome then continue
      if same p (← targetFor r.pins c) then
        found := some c
        break
    let some c := found | return .null
    verified := c :: verified
  match verified with
  | [a] => return toJson (id,a.readers.lookup i)
  | [b,a] =>
    let some sql := JoinFactors.combine q a b i | return .null
    return toJson (id,sql)
  | _ => return .null

def lookup (r : Ready) (shapes : List String) (q : Query) : Except String Json := do
  let route ← publishedRoute r shapes q
  if route != .null then return route
  if let some sql := immediate q then return toJson ("",sql)
  return .null

-- Persistent checked dispatcher avoids a process start per foreground query.
def serve : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut ready : Ready := default
  let mut shapes := []
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Json.parse line)
    let result ← if (j.getObjVal? "examples").isOk then do
        ready := ← IO.ofExcept (fromJson? j)
        shapes := ready.examples.map shape
        pure Json.null
      else IO.ofExcept (fromJson? j >>= lookup ready shapes)
    stdout.putStrLn result.compress
    stdout.flush

end SummonDB.Portfolio.Online
