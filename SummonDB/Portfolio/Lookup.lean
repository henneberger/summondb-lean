import SummonDB.Portfolio.Fold
namespace SummonDB.Portfolio.Fold

/-! A count lookup also supplies an unfiltered existence index. Keep a key
even when *all* of its rows fail the counted predicate. This allows an
anti-join against the unfiltered input to share the same relation. -/

private def countLookup (q : Query) (i : Nat) : Option Candidate := do
  let (outer,inner) := cut q.canonical " FROM (SELECT "
  let (columns,joinSql) := cut inner " FROM ("
  let [key,call] := columns.splitOn ", " | none
  let (lhs,right) := cut joinSql " LEFT JOIN "
  let (rhs,cond) := cut right " ON "
  let (onSql,after) ← balanced (cond.drop 1)
  let (eq,other) := cut (onSql.drop 2 |>.dropRight 2) ") AND ("
  let [leftCol,rightCol] := eq.splitOn " = " | none
  guard (lhs == "customer" && rhs == "orders" && key == leftCol && key == "c_custkey"
    && rightCol == "o_custkey" && call == "count(o_orderkey)" &&
    other.startsWith "o_comment !~~ '" && other.endsWith "'" &&
    after.startsWith (") GROUP BY " ++ key ++ ") AS "))
  let build := "SELECT " ++ rightCol ++ ", " ++ call ++ " FILTER (WHERE " ++ other ++
    ") AS matches FROM @unit GROUP BY " ++ rightCol ++ " ORDER BY " ++ rightCol
  -- Reaggregate over the left key. No FK, uniqueness or NOT NULL assumption.
  let read := outer ++ " FROM (SELECT " ++ key ++ ", " ++
    "sum(coalesce(matches,0))::BIGINT FROM (" ++ lhs ++ " LEFT JOIN @state ON " ++ eq ++ after
  return {fact := rhs, deps := [], build, readers := [(i,read)], keys := [rightCol], whole := true}

def lookups (qs : List Query) (joint : Bool) : List Candidate := Id.run do
  let mut out := []
  for (q,i) in qs.zipIdx do
    if let some c := countLookup q i then
      let anti := "NOT EXISTS(SELECT * FROM " ++ c.fact ++ " WHERE (o_custkey = c_custkey))"
      let readers := if !joint then [] else qs.zipIdx.filterMap fun (r,j) =>
        if (r.canonical.splitOn anti).length == 2 then
          some (j,r.canonical.replace anti (anti.replace ("FROM " ++ c.fact) "FROM @state"))
        else none
      out := {c with readers := c.readers ++ readers} :: out
  return out

end SummonDB.Portfolio.Fold
