import SummonDB.Portfolio.Fold

/-! Orders are the ownership boundary. Each order row must see *all* matching
lines before evaluating EXISTS or the unique late supplier condition. The
adapter supplies conservative bounds keyed by field ID, never inferred from
file names. Missing statistics mean possible overlap. -/
namespace SummonDB.Portfolio.Fold
namespace OrderUnits

private structure Root where
  kind : String
  i : Nat
  sql : String

private def quotedList (s : String) :=
  let xs := s.splitOn "', '"
  !xs.isEmpty && xs.all fun x => !x.isEmpty && x.toList.all (fun a => a.isAlpha || a == ' ')

private def day (s : String) :=
  s.length == 10 && s.toList.all (fun c => c.isDigit || c == '-')

private def window (sql start mid last : String) : Option (String × String) := do
  guard (sql.startsWith start)
  let (lo,tail) := cut (sql.drop start.length) mid
  let hi := tail.take 10
  guard (day lo && day hi && sql == start ++ lo ++ mid ++ hi ++ last)
  return (lo,hi)

private def shipping (q : Query) (i : Nat) : Option Root := do
  let start := "SELECT l_shipmode, sum(CASE  WHEN (((o_orderpriority = '1-URGENT') OR (o_orderpriority = '2-HIGH'))) THEN (1) ELSE 0 END) AS high_line_count, sum(CASE  WHEN (((o_orderpriority != '1-URGENT') AND (o_orderpriority != '2-HIGH'))) THEN (1) ELSE 0 END) AS low_line_count FROM orders , lineitem WHERE ((o_orderkey = l_orderkey) AND (l_shipmode IN ('"
  let endModes := "')) AND (l_commitdate < l_receiptdate) AND (l_shipdate < l_commitdate) AND (l_receiptdate >= CAST('"
  guard (q.canonical.startsWith start)
  let modes := (cut (q.canonical.drop start.length) endModes).1
  guard (quotedList modes)
  let (lo,hi) ← window q.canonical (start ++ modes ++ endModes)
    "' AS date)) AND (l_receiptdate < CAST('" "' AS date))) GROUP BY l_shipmode ORDER BY l_shipmode"
  return ⟨"shipping",i,"SELECT dim AS l_shipmode,sum(n) AS high_line_count,sum(m) AS low_line_count " ++
    s!"FROM @state WHERE kind=12 AND dim IN ('{modes}') AND d>=DATE '{lo}' AND d<DATE '{hi}' GROUP BY dim ORDER BY dim"⟩

private def priority (q : Query) (i : Nat) : Option Root := do
  let (lo,hi) ← window q.canonical
    "SELECT o_orderpriority, count_star() AS order_count FROM orders WHERE ((o_orderdate >= CAST('"
    "' AS date)) AND (o_orderdate < CAST('"
    "' AS date)) AND EXISTS(SELECT * FROM lineitem WHERE ((l_orderkey = o_orderkey) AND (l_commitdate < l_receiptdate)))) GROUP BY o_orderpriority ORDER BY o_orderpriority"
  return ⟨"priority",i,"SELECT dim AS o_orderpriority,sum(n)::BIGINT AS order_count FROM @state " ++
    s!"WHERE kind=4 AND d>=DATE '{lo}' AND d<DATE '{hi}' GROUP BY dim ORDER BY dim"⟩

private def delay (q : Query) (i : Nat) : Option Root := do
  let start := "SELECT s_name, count_star() AS numwait FROM supplier , lineitem AS l1 , orders , nation WHERE ((s_suppkey = l1.l_suppkey) AND (o_orderkey = l1.l_orderkey) AND (o_orderstatus = 'F') AND (l1.l_receiptdate > l1.l_commitdate) AND EXISTS(SELECT * FROM lineitem AS l2 WHERE ((l2.l_orderkey = l1.l_orderkey) AND (l2.l_suppkey != l1.l_suppkey))) AND (NOT EXISTS(SELECT * FROM lineitem AS l3 WHERE ((l3.l_orderkey = l1.l_orderkey) AND (l3.l_suppkey != l1.l_suppkey) AND (l3.l_receiptdate > l3.l_commitdate)))) AND (s_nationkey = n_nationkey) AND (n_name = '"
  let mid := "')) GROUP BY s_name ORDER BY numwait DESC, s_name LIMIT "
  guard (q.canonical.startsWith start)
  let (nation,k) := cut (q.canonical.drop start.length) mid
  guard (k.toNat?.isSome && quotedList nation && !nation.toList.contains '\'' &&
    q.canonical == start ++ nation ++ mid ++ k)
  return ⟨"delay",i,"SELECT s_name,sum(n)::BIGINT AS numwait FROM @state JOIN supplier ON sk=s_suppkey " ++
    s!"JOIN nation ON s_nationkey=n_nationkey WHERE kind=21 AND n_name='{nation}' GROUP BY s_name ORDER BY numwait DESC,s_name LIMIT {k}"⟩

-- Separate output grains share input scans. Each output is additive across
-- order files, even with duplicate order rows and nullable supplier keys.
private def combine (roots : List Root) : Candidate := Id.run do
  let has := fun k => roots.any (·.kind == k)
  let late := has "delay"
  let ship := has "shipping"
  let pri := has "priority"
  let mut outputs := []
  let mut ctes := []
  let mat := if ship && (late || pri) then "MATERIALIZED " else ""
  let lineCols := ["l_orderkey","l_commitdate","l_receiptdate"] ++
    (if late then ["l_suppkey"] else []) ++ (if ship then ["l_shipmode","l_shipdate"] else [])
  let orderCols := ["o_orderkey"] ++ (if ship || pri then ["o_orderpriority"] else []) ++
    (if pri then ["o_orderdate"] else []) ++ (if late then ["o_orderstatus"] else [])
  ctes := ["ls AS " ++ mat ++ "(SELECT " ++ csv lineCols ++ " FROM @lines)",
           "os AS " ++ mat ++ "(SELECT " ++ csv orderCols ++ " FROM @unit)"]
  if ship then
    outputs := ["SELECT 12 AS kind,l_receiptdate AS d,l_shipmode AS dim,NULL::BIGINT AS sk," ++
      "count(*) FILTER (WHERE o_orderpriority IN ('1-URGENT','2-HIGH')) AS n," ++
      "count(*) FILTER (WHERE o_orderpriority NOT IN ('1-URGENT','2-HIGH')) AS m " ++
      "FROM ls JOIN os ON l_orderkey=o_orderkey WHERE l_shipdate<l_commitdate AND l_commitdate<l_receiptdate GROUP BY 2,3"]
  if pri || late then
    let stats := if late then
        ",min(l_suppkey) AS a,max(l_suppkey) AS b,min(l_suppkey) FILTER (WHERE l_commitdate<l_receiptdate) AS u," ++
        "max(l_suppkey) FILTER (WHERE l_commitdate<l_receiptdate) AS v," ++
        "count(l_suppkey) FILTER (WHERE l_commitdate<l_receiptdate) AS waits"
      else ""
    ctes := ctes ++ ["per_order AS (SELECT l_orderkey" ++ stats ++
      " FROM ls GROUP BY l_orderkey HAVING bool_or(l_commitdate<l_receiptdate))"]
  if pri then
    outputs := outputs ++ ["SELECT 4 AS kind,o_orderdate AS d,o_orderpriority AS dim,NULL::BIGINT AS sk," ++
      "count(*) AS n,0::BIGINT AS m FROM os JOIN per_order ON l_orderkey=o_orderkey GROUP BY 2,3"]
  if late then
    outputs := outputs ++ ["SELECT 21 AS kind,NULL::DATE AS d,NULL::VARCHAR AS dim,u AS sk," ++
      "sum(waits)::BIGINT AS n,0::BIGINT AS m FROM os JOIN per_order ON l_orderkey=o_orderkey " ++
      "WHERE o_orderstatus='F' AND a<b AND u=v GROUP BY u"]
  return {fact := "orders",deps := ["lineitem"],keys := "order_units" :: (roots.map Root.kind).eraseDups.mergeSort,
          build := "WITH " ++ csv ctes ++ " " ++ String.intercalate " UNION ALL " outputs,
          readers := roots.map fun r => (r.i,r.sql)}

def candidates (qs : List Query) (joint : Bool) : List Candidate := Id.run do
  let roots := qs.zipIdx.filterMap fun (q,i) => shipping q i <|> priority q i <|> delay q i
  let mut out := []
  for kinds in [["shipping"],["priority"],["delay"],["shipping","priority"],
      ["shipping","delay"],["priority","delay"],["shipping","priority","delay"]] do
    if !joint && kinds.length > 1 then continue
    let rs := roots.filter (fun r => kinds.contains r.kind)
    if kinds.all (fun k => rs.any (·.kind == k)) then out := combine rs :: out
  return out

def enabled (c : Candidate) := c.keys.head? == some "order_units"

def cost (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  guard (enabled c)
  let units := max 1 ((rows "orders" + 2999999) / 3000000)
  let n := (if c.keys.contains "domestic" then 65000 else 0) +
    (if c.keys.contains "direction" then 4375 else 0) +
    (if c.keys.contains "market" then 131250 else 0) +
    (if c.keys.contains "shipping" then 18000 else 0) +
    (if c.keys.contains "priority" then 13000 else 0) +
    (if c.keys.contains "delay" then min 1000000 (rows "supplier") else 0)
  return (units*n,if c.deps.length > 1 then 12 else 6,units*n + (if c.keys.contains "delay" then rows "supplier" else 0))
end OrderUnits
end SummonDB.Portfolio.Fold
