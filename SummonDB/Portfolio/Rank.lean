import SummonDB.Portfolio.Fold

/-!
Immutable rank runs for a grouped SUM threshold. One state serves a range
of thresholds, orderings and limits. Rank each orders file independently after computing the global
lineitem sum. An orders append adds a run. Lineitem or customer changes
invalidate every run, since absent keys can cross the threshold.
-/
namespace SummonDB.Portfolio.Fold

private def floorQty := 300
private def width := 4
private def bands := 10

-- Bands are open on the left and closed on the right. The last band has
-- no upper bound. Decimal comparisons avoid rounding at the boundaries.
private def bandSql : String :=
  let branches := (List.range bands).map fun i =>
    let lo := floorQty + i * width
    s!" WHEN qty <= {lo + width} THEN {lo}"
  "CASE" ++ String.join branches ++ s!" ELSE {floorQty + bands * width} END"

private def priceOrder := "o_totalprice DESC, o_orderdate"
private def dateOrder := "o_orderdate DESC, o_totalprice DESC"
private def attrs := "c_name, c_custkey, o_orderkey, o_orderdate, o_totalprice"

-- qty is the semijoin test. The second sum separately preserves duplicate
-- multiplication by orders and customer. Every eligible group survives
-- construction even when it ranks below the current query's limit.
private def rankBuild : String :=
  "WITH quantities AS (SELECT l_orderkey, sum(l_quantity) AS qty FROM lineitem " ++
  s!"GROUP BY l_orderkey HAVING sum(l_quantity) > {floorQty}), " ++
  "joined AS (SELECT filename, " ++ attrs ++ ", qty, sum(qty) AS total_qty " ++
  "FROM quantities JOIN @unit ON o_orderkey = l_orderkey " ++
  "JOIN customer ON c_custkey = o_custkey GROUP BY filename, " ++ attrs ++ ", qty), " ++
  "bucketed AS (SELECT *, " ++ bandSql ++ " AS lo FROM joined) " ++
  "SELECT *, dense_rank() OVER (PARTITION BY filename, lo ORDER BY " ++ priceOrder ++ ") AS by_price, " ++
  "dense_rank() OVER (PARTITION BY filename, lo ORDER BY " ++ dateOrder ++ ") AS by_date " ++
  "FROM bucketed ORDER BY lo, by_price"

-- A row with at least k strictly better peers in a completely covered
-- band has at least k strictly better peers globally. Use the lemma below
-- on distinct ordering tuples for dense_rank(). This undercounts better
-- groups safely even when one group contributes from multiple files.
def strictRank {α : Type} (rows : List α) (eligible better : α → Bool) :=
  (rows.filter (fun y => eligible y && better y)).length + 1

theorem skip_complete_band {α : Type} {k : Nat} {rows : List α}
    {band eligible better : α → Bool}
    (covered : ∀ y, band y = true → eligible y = true)
    (past : k < strictRank rows band better) :
    k < strictRank rows eligible better := by
  have h : ∀ xs : List α, strictRank xs band better ≤ strictRank xs eligible better := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      unfold strictRank at *
      cases hb : band x with
      | true => simp [hb, covered x hb, List.filter_cons] <;> split <;> simp_all
      | false =>
        simp [hb, List.filter_cons]
        split <;> simp_all <;> omega
  exact Nat.lt_of_lt_of_le past (h rows)

-- The two 9s share rank 2. A predicate that removes the 10 also
-- demonstrates why an incomplete band cannot be pruned at rank 1.
#guard strictRank [10,9,9,7] (fun _ => true) (· > 9) == 2
#guard strictRank [10,9,9,7] (· < 10) (· > 9) == 1
#guard strictRank [10,9,9,7] (fun _ => true) (· > 7) == 4

private def readRun (cutoff k : Nat) (order : String) : Option String := do
  guard (cutoff >= floorQty)
  let idx ← if order == priceOrder then some "by_price"
            else if order == dateOrder then some "by_date" else none
  let lower := floorQty + min bands ((cutoff - floorQty) / width) * width
  -- One band may be split by the predicate. Its first k rows could all
  -- fail the filter, so keep every qualifying member of that band.
  return "SELECT " ++ attrs ++ ", sum(total_qty) AS \"sum(l_quantity)\" FROM @state " ++
         s!"WHERE lo >= {lower} AND qty > {cutoff} AND (lo < {cutoff} OR {idx} <= {k}) " ++
         "GROUP BY " ++ attrs ++ " ORDER BY " ++ order ++ s!" LIMIT {k}"

private def rankRead (q : Query) (i : Nat) : Option (Nat × String) := do
  -- Reuse the aggregate and membership AST checks. The catalogue's exact
  -- projection, grouping and joins must also match before moving the join.
  let _ ← threshold q i
  let pre := "SELECT " ++ attrs ++ ", sum(l_quantity) FROM customer , orders , lineitem " ++
    "WHERE ((o_orderkey = ANY(SELECT l_orderkey FROM lineitem GROUP BY l_orderkey " ++
    "HAVING (sum(l_quantity) > "
  let post := "))) AND (c_custkey = o_custkey) AND (o_orderkey = l_orderkey)) GROUP BY " ++
    attrs ++ " ORDER BY "
  guard (q.canonical.startsWith pre)
  let [bound, tail] := (q.canonical.drop pre.length).splitOn post | none
  let [order, count] := tail.splitOn " LIMIT " | none
  return (i, ← readRun (← bound.toNat?) (← count.toNat?) order)

def ranks (qs : List Query) : List Candidate :=
  let readers := qs.zipIdx.filterMap fun (q, i) => rankRead q i
  if readers.isEmpty then [] else
    [{ fact := "orders", deps := ["lineitem", "customer"],
       keys := ["lo", "by_price"], build := rankBuild, readers }]

/-- The SF1 fixture has 57 qualifying orders out of 1.5 million. Estimate
all rows in the run as residual work since small runs occupy one row group. -/
def rankGroups (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  guard (c.build == rankBuild)
  let n := 1 + rows "orders" / 25000
  return (n, 40, n)

#guard (readRun 299 10 priceOrder).isNone
#guard (readRun 312 10 "c_name").isNone
#guard (readRun 313 10 priceOrder).any (fun s =>
  (s.splitOn "lo >= 312 AND qty > 313 AND (lo < 313 OR by_price <= 10)").length == 2)
#guard (readRun 360 2 dateOrder).any (fun s =>
  (s.splitOn "lo >= 340 AND qty > 360 AND (lo < 360 OR by_date <= 2)").length == 2)

end SummonDB.Portfolio.Fold
