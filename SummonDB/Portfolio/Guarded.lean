import SummonDB.Portfolio.JoinIndex

/-!
Data-dependent coverage checks for the DuckDB 2.0.1 catalogue. A guard
and its reader must run under the same lease. False, NULL or failure
means the caller must execute the original query on the pinned inputs.
-/
namespace SummonDB.Portfolio.Fold

private def checked (condition sql : String) :=
  condition ++ "\n-- @guarded-reader\n" ++ sql

-- Space-free literals cannot straddle a space. Bound the dictionary
-- *needles*, never the words tested against them. Deduplicate a hit only
-- within one part occurrence, preserving duplicate keys and duplicate
-- rows. A missing needle, even one present in other words, is a miss.
private def dictionaryBuild :=
  "WITH words AS MATERIALIZED (" ++
  "SELECT occurrence,p_partkey,unnest(list_distinct(string_split(p_name,' '))) AS token " ++
  "FROM (SELECT row_number() OVER () AS occurrence,p_partkey,p_name FROM part)), " ++
  "tokens AS MATERIALIZED (SELECT DISTINCT token FROM words WHERE token<>''), " ++
  "vocabulary AS (SELECT token AS needle FROM tokens ORDER BY token LIMIT 128), " ++
  "mapping AS (SELECT token,needle FROM tokens JOIN vocabulary ON contains(token,needle)), " ++
  "matches AS (SELECT DISTINCT occurrence,p_partkey,needle FROM words JOIN mapping USING(token)) " ++
  "SELECT filename,needle,n_name AS nation,date_part('YEAR',o_orderdate) AS o_year," ++
  "sum(l_extendedprice*(1-l_discount)-ps_supplycost*l_quantity) AS sum_profit " ++
  "FROM @unit JOIN matches ON p_partkey=l_partkey " ++
  "JOIN partsupp ON ps_partkey=l_partkey AND ps_suppkey=l_suppkey " ++
  "JOIN supplier ON s_suppkey=l_suppkey JOIN nation ON s_nationkey=n_nationkey " ++
  "JOIN orders ON o_orderkey=l_orderkey GROUP BY 1,2,3,4 ORDER BY 2,3,4 DESC"

private def dictionaryRead (q : Query) : Option String := do
  let pre := "SELECT nation, o_year, sum(amount) AS sum_profit FROM (SELECT n_name AS nation, " ++
    "date_part('YEAR', o_orderdate) AS o_year, ((l_extendedprice * (1 - l_discount)) - " ++
    "(ps_supplycost * l_quantity)) AS amount FROM part , supplier , lineitem , partsupp , " ++
    "orders , nation WHERE ((s_suppkey = l_suppkey) AND (ps_suppkey = l_suppkey) AND " ++
    "(ps_partkey = l_partkey) AND (p_partkey = l_partkey) AND (o_orderkey = l_orderkey) " ++
    "AND (s_nationkey = n_nationkey) AND (p_name ~~ '%"
  let post := "%'))) AS profit GROUP BY nation, o_year ORDER BY nation, o_year DESC"
  guard (q.canonical.startsWith pre && q.canonical.endsWith post)
  let needle := (q.canonical.drop pre.length).dropRight post.length
  guard (!needle.isEmpty && needle.toList.all Char.isAlpha)
  let src := s!" FROM @state WHERE needle='{needle}'"
  return checked ("SELECT EXISTS (SELECT 1" ++ src ++ ")")
    ("SELECT nation,o_year,sum(sum_profit) AS sum_profit" ++ src ++
     " GROUP BY nation,o_year ORDER BY nation,o_year DESC")

private def keep : Nat := 256

-- Group over the entire pinned relation before taking a prefix. No
-- assumption about disjoint file ranges. max_by discards NULL values
-- (which cannot pass HAVING). Packing the key keeps NULL part keys.
-- Rank only the retained candidates, including one omitted witness.
private def inventoryBuild :=
  "WITH inventory AS (" ++
  "SELECT n_name,ps_partkey,sum(ps_supplycost*ps_availqty) AS amount " ++
  "FROM @unit JOIN supplier ON ps_suppkey=s_suppkey " ++
  "JOIN nation ON s_nationkey=n_nationkey GROUP BY n_name,ps_partkey), " ++
  "tops AS (SELECT n_name,sum(amount) AS subtotal," ++
  s!"unnest(max_by(struct_pack(pk:=ps_partkey,v:=amount),amount,{keep + 1})) AS item " ++
  "FROM inventory GROUP BY n_name) " ++
  "SELECT n_name,item.pk AS ps_partkey,item.v AS amount,subtotal," ++
  "row_number() OVER (PARTITION BY n_name ORDER BY item.v DESC NULLS LAST,item.pk) AS inventory_pos " ++
  "FROM tops ORDER BY n_name,inventory_pos"

private def inventoryRead (q : Query) : Option String := do
  let v := "sum((ps_supplycost * ps_availqty))"
  let src := " FROM partsupp , supplier , nation WHERE ((ps_suppkey = s_suppkey) " ++
    "AND (s_nationkey = n_nationkey) AND (n_name = '"
  let pre := "SELECT ps_partkey, " ++ v ++ " AS \"value\"" ++ src
  guard (q.canonical.startsWith pre && q.types.getLast? == some "DECIMAL(38,2)")
  let [country,tailSql] := (q.canonical.drop pre.length).splitOn
    ("')) GROUP BY ps_partkey HAVING (" ++ v ++ " > (SELECT (" ++ v ++ " * ") | none
  let [fraction,rest] := tailSql.splitOn (")" ++ src) | none
  guard (!country.isEmpty && country.toList.all (fun c => c.isAlpha || c == ' ') &&
         rest == country ++ "')))) ORDER BY \"value\" DESC")
  -- Preserve the original literal and its decimal scale. Unsupported
  -- numeric syntax or precision falls through to the ordinary plan.
  guard (fraction.startsWith "0." && fraction.length == 12 &&
         (fraction.drop 2).toList.all Char.isDigit)
  let source := s!" FROM @state WHERE n_name='{country}'"
  let threshold := s!"subtotal * {fraction}"
  let cond := "SELECT coalesce(bool_and(" ++
    s!"TRY({threshold}) IS NOT NULL AND (inventory_pos <= {keep} OR amount <= TRY({threshold})))," ++
    " count(*)=0)" ++ source
  return checked cond ("SELECT ps_partkey,amount AS \"value\"" ++ source ++
    s!" AND inventory_pos <= {keep} AND amount > {threshold} ORDER BY \"value\" DESC")

def isDictionary (c : Candidate) : Bool := c.build == dictionaryBuild
def isRankedInventory (c : Candidate) : Bool := c.build == inventoryBuild

def guardedPlans (qs : List Query) : List Candidate := Id.run do
  let profits := qs.zipIdx.filterMap fun (q,i) => (dictionaryRead q).map (i,·)
  let inventory := qs.zipIdx.filterMap fun (q,i) => (inventoryRead q).map (i,·)
  let mut out := []
  if !profits.isEmpty then
    out := [{fact := "lineitem", deps := ["part","partsupp","supplier","nation","orders"],
             build := dictionaryBuild, keys := ["needle","nation","o_year"], readers := profits}]
  if !inventory.isEmpty then
    out := out ++ [{fact := "partsupp", deps := ["supplier","nation"], whole := true,
                    build := inventoryBuild, keys := ["n_name","inventory_pos"], readers := inventory}]
  return out

def guardedCost (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  if isDictionary c then
    let files := max 1 ((rows "lineitem" + 14999999) / 15000000)
    let groups := files * 128 * rows "nation" * 7
    return (groups, 16, 2 * groups)
  guard (isRankedInventory c)
  let groups := (keep + 1) * rows "nation"
  return (groups, 24, 2 * groups)

end SummonDB.Portfolio.Fold
