import SummonDB.Portfolio.Fold

/-! Workload mode for new bindings on each pass. Retain the attributes
needed to evaluate predicates later. Never bake the current bound into a
producer. The adapter accepts the DuckDB 2.0.1 TPC-H catalogue only. -/
namespace SummonDB.Portfolio.Fold

-- Separate top-level conjuncts without breaking BETWEEN, IN or EXISTS.
private def clauses (p : String) : Option (List String) := do
  guard (p.startsWith "(" && p.endsWith ")")
  if !p.startsWith "((" then return [p]
  let mut rest := p.drop 1 |>.dropRight 1
  let mut terms := []
  for _ in [:p.length] do
    let ex := rest.startsWith "EXISTS("
    guard (ex || rest.startsWith "(")
    let (body,tail) ← balanced (rest.drop (if ex then 7 else 1))
    terms := ((if ex then "EXISTS(" else "(") ++ body ++ ")") :: terms
    if tail.isEmpty then return terms.reverse
    guard (tail.startsWith " AND ")
    rest := tail.drop 5
  none

private def whereSql (ps : List String) :=
  if ps.isEmpty then "" else " WHERE " ++ String.intercalate " AND " ps

-- Only half-open month-aligned comparisons can use the month bucket.
-- All other supported dates are represented at exact day granularity.
private def liftedColumn (p : String) : Option String := do
  let k := (cut (p.drop 1) " ").1
  if ["o_orderdate","l_shipdate","l_receiptdate"].contains k then
    guard ((p.splitOn "CAST('").length == 2 && p.endsWith "' AS date))")
  else
    guard (["l_quantity","l_discount","r_name","l_shipmode","n_name"].contains k)
    guard (p.startsWith ("(" ++ k ++ " = '") || p.startsWith ("(" ++ k ++ " IN ('") ||
      p.startsWith ("(" ++ k ++ " BETWEEN 0.") || p.startsWith ("(" ++ k ++ " < ") && ((p.drop (k.length + 4)).dropRight 1).toNat?.isSome)
  return k

private def cube (s : Site) (rolling : Bool) : Option Candidate := do
  guard (s.wrapper == "@fold" && !s.source.startsWith "(SELECT ")
  let (base,pred) := cut s.source " WHERE "
  let terms ← clauses pred
  let (moved,fixed) := terms.partition fun t => (liftedColumn t).isSome
  guard (!moved.isEmpty)
  -- Reject remaining literals except invariant query-template constraints.
  guard (fixed.all fun t => (t.splitOn "'").length == 1 || t == "(o_orderstatus = 'F')")
  let mut keys := s.keys
  let mut aliases := s.aliases
  let mut residual := whereSql moved
  for col in (moved.filterMap liftedColumn).eraseDups do
    let termsFor := moved.filter fun t => liftedColumn t == some col
    let aligned := col.endsWith "date" && termsFor.all fun t =>
      (t.startsWith ("(" ++ col ++ " >= ") || t.startsWith ("(" ++ col ++ " < ")) &&
      t.endsWith "-01' AS date))"
    if aligned && !rolling then
      let year := termsFor.all fun t => t.endsWith "-01-01' AS date))"
      let grain := if year then "year" else "month"
      let name := "bucket_" ++ grain
      aliases := (name,"date_trunc('" ++ grain ++ "', " ++ col ++ ")") :: aliases
      residual := residual.replace col name
      keys := name :: keys
    else if !keys.contains col then
      keys := col :: keys
  let c := lower [{s with aliases}] (base ++ whereSql fixed) keys [] [residual]
  -- A fine-grained numeric cube repeated in every file can exceed the
  -- budget even when a snapshot-wide version is small.
  if rolling && keys.contains "l_quantity" && keys.contains "l_discount" then
    let sql := c.build.replace "SELECT filename, " "SELECT "
    let packed := sql.replace "GROUP BY filename, " "GROUP BY "
    let order := (["l_shipdate","l_discount","l_quantity"].filter keys.contains)
    return {c with whole := true, build := packed ++ " ORDER BY " ++ csv order}
  return c

-- The two nation names already occur as output keys. Move the symmetric
-- disjunction from the projected join to the final grouped lookup.
private def years (term col output : String) : Option String := do
  let start := "(" ++ col ++ " BETWEEN CAST('"
  guard (term.startsWith start)
  let [lo,hi] := (term.drop start.length).splitOn "-01-01' AS date) AND CAST('" | none
  let high := hi.take 4
  guard (lo.length == 4 && lo.toList.all Char.isDigit && high.length == 4 &&
         high.toList.all Char.isDigit && hi == high ++ "-12-31' AS date))")
  return output ++ " BETWEEN " ++ lo ++ " AND " ++ high

private def nationPair (s : Site) (rolling : Bool) : Option Candidate := do
  guard (s.keys == ["supp_nation","cust_nation","l_year"])
  let (lhs,rhs) := cut s.source " AND (((n1.n_name = "
  let (names,tail) := cut rhs " AND (l_shipdate BETWEEN "
  guard (!tail.isEmpty && (names.splitOn "'").length == 9)
  let test := ("(((n1.n_name = " ++ names).replace "n1.n_name" "supp_nation"
  if rolling then
    let close := ")) AS shipping"
    guard (tail.endsWith close)
    let period ← years ("(l_shipdate BETWEEN " ++ tail.dropRight close.length) "l_shipdate" "l_year"
    return lower [s] (lhs ++ close) s.keys []
      [" WHERE " ++ test.replace "n2.n_name" "cust_nation" ++ " AND " ++ period]
  let source := lhs ++ " AND (l_shipdate BETWEEN " ++ tail
  return lower [s] source s.keys [] [" WHERE " ++ test.replace "n2.n_name" "cust_nation"]

def rollups (qs : List Query) (rolling : Bool := false) : List Candidate :=
  qs.zipIdx.filterMap fun (q,i) => do
    let s ← site i q
    nationPair s rolling <|> cube s rolling

#guard clauses "((d BETWEEN 1 AND 2) AND (x IN (1, 2)))" ==
  some ["(d BETWEEN 1 AND 2)", "(x IN (1, 2))"]
#guard liftedColumn "(l_shipdate < l_commitdate)" == none

end SummonDB.Portfolio.Fold

namespace SummonDB.Portfolio.Fold

-- Conditional ratios need the numerator dimension as a retained key.
-- Group once by *all* values, then apply the nation test after merging.
private def market (q : Query) (i : Nat) (rolling : Bool) : Option Candidate := do
  let s ← site i q
  guard (s.keys == ["o_year"] && s.fact == "lineitem" &&
    s.source.startsWith "(SELECT filename, date_part('YEAR', o_orderdate)")
  let (lhs,body) := cut s.source " WHERE "
  guard (body.endsWith ") AS all_nations")
  let terms ← clauses (body.dropRight ") AS all_nations".length)
  let (moved,fixed) := terms.partition fun t =>
    t.startsWith "(p_type = '" || t.startsWith "(r_name = '"
  guard (moved.length == 2 && s.selectSql.endsWith " / sum(volume)) AS mkt_share")
  let mut moved := moved
  let mut fixed := fixed
  if rolling then
    let ([dateTerm],rest) := fixed.partition (·.startsWith "(o_orderdate BETWEEN ") | none
    moved := (← years dateTerm "o_orderdate" "o_year") :: moved
    fixed := rest
  let src := lhs.replace "(SELECT filename," "(SELECT filename, r_name, p_type," ++
    whereSql fixed ++ ") AS all_nations"
  let build := "SELECT filename, o_year, r_name, p_type, nation, sum(volume) AS volume FROM " ++
    src ++ " GROUP BY filename, o_year, r_name, p_type, nation"
  let read := "SELECT " ++ s.selectSql ++ " FROM @state" ++ whereSql moved ++
    group s.keys ++ s.tailSql
  return {fact := s.fact, deps := s.deps, keys := ["o_year","r_name","p_type","nation"],
          build, readers := [(i,read)]}

def markets (qs : List Query) (rolling : Bool := false) : List Candidate :=
  qs.zipIdx.filterMap fun (q,i) => market q i rolling

def cubeCost (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  if c.keys == ["n_name","s_name"] then
    -- Supplier names and nations are correlated. This is only a sizing
    -- estimate. Keep both columns, even if different nations share a name.
    let n := 1 + rows "supplier" * 2
    return (n,14,n)
  guard (c.keys == ["o_year","r_name","p_type","nation"])
  let n := (if (c.build.splitOn "o_orderdate BETWEEN").length == 1 then 7 else 2) * 5 * 150 * 25 * (1 + rows "lineitem" / 15000000)
  return (n,16,n)

end SummonDB.Portfolio.Fold
