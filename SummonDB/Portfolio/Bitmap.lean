import SummonDB.Portfolio.Fold

namespace SummonDB.Portfolio.Fold

/-! Compact predicate signatures for the TPC-H catalogue. Each bit is one
allowed quantity window in one disjoint container class. The group key
retains the brand, so brand parameters do not multiply the bitmap width.
A row contributes once to its signature, even for overlapping windows. -/

private structure Arm where
  containers : String
  maxSize : Nat
  lo : Nat
  hi : Nat
  offset : Nat

private def arms : List Arm := [
  ⟨"'SM CASE', 'SM BOX', 'SM PACK', 'SM PKG'", 5, 1, 10, 0⟩,
  ⟨"'MED BAG', 'MED BOX', 'MED PKG', 'MED PACK'", 10, 10, 20, 10⟩,
  ⟨"'LG CASE', 'LG BOX', 'LG PACK', 'LG PKG'", 15, 20, 30, 21⟩]

private def shipping :=
  "(l_shipmode IN ('AIR', 'AIR REG')) AND (l_shipinstruct = 'DELIVER IN PERSON')"

private def revenue := "sum((l_extendedprice * (1 - l_discount)))"

private def Arm.bit (a : Arm) (n : Nat) : Nat := 2 ^ (a.offset + (n - a.lo))

private def Arm.size (a : Arm) := s!"(p_size BETWEEN 1 AND {a.maxSize})"

private def Arm.container (a : Arm) := s!"(p_container IN ({a.containers}))"

private def matchesQuantity (n : Nat) :=
  s!"(l_quantity >= {n}) AND (l_quantity <= ({n} + 10))"

private def Arm.mask (a : Arm) : String :=
  let terms := (List.range' a.lo (a.hi + 1 - a.lo)).map fun n =>
    s!"CASE WHEN {matchesQuantity n} THEN {a.bit n}::BIGINT ELSE 0 END"
  s!"WHEN {a.container} AND {a.size} THEN (" ++ String.intercalate " + " terms ++ ")"

private def buildWindows :=
  "SELECT filename, p_brand, window_bits, " ++ revenue ++ " AS m0 FROM (" ++
  "SELECT filename, p_brand, l_extendedprice, l_discount, (CASE " ++
  String.intercalate " " (arms.map Arm.mask) ++ " ELSE 0 END)::UINTEGER AS window_bits " ++
  "FROM @unit JOIN part ON l_partkey = p_partkey WHERE " ++ shipping ++
  " AND p_brand IS NOT NULL AND (" ++ String.intercalate " OR "
    (arms.map fun a => s!"({a.container} AND {a.size})") ++
  ")) AS eligible WHERE window_bits <> 0 GROUP BY filename, p_brand, window_bits"

-- Match the entire catalogue arm, including the shared shipping predicate
-- and both quantity endpoints. A changed expression needs a different plan.
private def windowPredicate (a : Arm) (sql : String) : Option String := do
  let brand := (cut (cut sql "(p_brand = '").2 "'").1
  guard (brand.startsWith "Brand#" && brand.length == 8 &&
         (brand.drop 6).toList.all (fun d => '1' <= d && d <= '5'))
  let n ← (cut (cut sql "(l_quantity >= ").2 ")").1.toNat?
  guard (a.lo <= n && n <= a.hi)
  guard (sql == s!"((p_partkey = l_partkey) AND (p_brand = '{brand}') AND {a.container} AND " ++
         s!"{matchesQuantity n} AND {a.size} AND {shipping})")
  return s!"(p_brand = '{brand}' AND (window_bits & {a.bit n}::UINTEGER) <> 0)"

private def windows (q : Query) (i : Nat) : Option Candidate := do
  let pre := "SELECT " ++ revenue ++ " AS revenue FROM lineitem , part WHERE ("
  guard (q.canonical.startsWith pre && q.canonical.endsWith ")")
  let terms := (q.canonical.drop pre.length |>.dropRight 1).splitOn " OR "
  guard (terms.length == arms.length)
  let filters ← (arms.zip terms).mapM fun (a,t) => windowPredicate a t
  let read := "SELECT sum(m0) AS revenue FROM @state WHERE " ++ String.intercalate " OR " filters
  return {fact := "lineitem", deps := ["part"], keys := ["p_brand","window_bits"],
          build := buildWindows, readers := [(i,read)]}

-- The correlated AVG must see the full fact relation before filtering any
-- brand, container or file. Depend on both occurrences of lineitem, so a
-- change to any file invalidates even unchanged files' qualifying rows.
private def smallOrders (q : Query) (i : Nat) : Option Candidate := do
  let pre := "SELECT (sum(l_extendedprice) / 7.0) AS avg_yearly FROM lineitem , part " ++
    "WHERE ((p_partkey = l_partkey) AND (p_brand = '"
  let post := "') AND (l_quantity < (SELECT (0.2 * avg(l_quantity)) " ++
    "FROM lineitem WHERE (l_partkey = p_partkey))))"
  guard (q.canonical.startsWith pre && q.canonical.endsWith post)
  let [brand, container] :=
    ((q.canonical.drop pre.length).dropRight post.length).splitOn "') AND (p_container = '" | none
  guard ([brand, container].all fun s => !s.contains '\'')
  -- Aggregate by part before expanding dimension attributes. A materialized
  -- boundary keeps the engine from attaching wide strings to 60M fact rows.
  let build := "WITH qualifying AS MATERIALIZED (SELECT l_partkey, sum(l_extendedprice) AS price " ++
    "FROM @unit JOIN (SELECT l_partkey AS pk, 0.2 * avg(l_quantity) AS cutoff FROM lineitem " ++
    "GROUP BY l_partkey) limits ON pk = l_partkey AND l_quantity < cutoff GROUP BY l_partkey) " ++
    "SELECT p_brand, p_container, sum(price) AS m0 FROM qualifying " ++
    "JOIN part ON p_partkey = l_partkey GROUP BY p_brand, p_container"
  let read := "SELECT (sum(m0) / 7.0) AS avg_yearly FROM @state " ++
    s!"WHERE p_brand = '{brand}' AND p_container = '{container}'"
  return {fact := "lineitem", deps := ["lineitem","part"], keys := ["p_brand","p_container"],
          whole := true, build, readers := [(i,read)]}

def bitmaps (qs : List Query) (joint : Bool) : List Candidate := Id.run do
  let cs := qs.zipIdx.filterMap fun (q,i) => windows q i <|> smallOrders q i
  if !joint then return cs
  return (cs.map Candidate.build).eraseDups.filterMap fun sql => do
    let c ← cs.find? (·.build == sql)
    return {c with readers := (cs.filter (·.build == sql)).flatMap (·.readers)}

def bitmapGroups (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  if c.keys == ["p_brand","p_container"] then
    let n := min (rows "lineitem") (25 * 40)
    return (n, 16, n)
  guard (c.keys == ["p_brand","window_bits"])
  -- Each window has two edges. All windows of one arm overlap, hence
  -- at most 2*n-1 nonzero signatures. Estimate 25 distinct brands and
  -- one 15M-row file per unit, as in the SF10 Iceberg layout.
  let files := max 1 ((rows "lineitem" + 14999999) / 15000000)
  let n := min (rows "lineitem") (files * 25 * (19 + 21 + 21))
  return (n, 16, n)

#guard (arms.flatMap fun a => (List.range' a.lo (a.hi + 1 - a.lo)).map a.bit) ==
  (List.range 32).map (fun n => 2 ^ n)

end SummonDB.Portfolio.Fold
