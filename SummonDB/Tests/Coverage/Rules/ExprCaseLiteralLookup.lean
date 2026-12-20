import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `expr.case-literal-lookup`

-- GAP: no production rule with the id `expr.case-literal-lookup` exists. `standardRules`
-- (and hence `standardRegistry`) registers no such id, no production declaration
-- implements it, and the IR has no `CASE` node (`Expr` is `abs | lit | col | add | mul |
-- call`), so a conditional dispatcher is written as a `call` of `Builtin.choose` over its
-- discriminating predicate. The closest real production primitive that *does* index
-- literal alternatives is `Builtin.lookup`, which carries an ordered literal table
-- `List (Cell × Cell)` and a default cell.
--
-- This test pins the production contract of that primitive (`Builtin.lookup`,
-- `Builtin.raw`, `Builtin.eval` from `SummonDB/Semantics/Builtin.lean`) against the
-- hand-written `choose` chain performing the same linear literal scan, on concrete data
-- covering a repeated key, an unmatched key, `NULL` discriminants, a `NULL` in an
-- unchosen arm column and empty data. No optimizer integration is claimed, so no
-- `Verification.Evidence` is registered for this topic.
-/

namespace SummonDB.Tests.Coverage.ExprCaseLiteralLookup
open DAG

/-- The discriminant column and the three arm results pulled from the input row. -/
private def kCol : Expr := .col 0
private def armA : Expr := .col 1
private def armB : Expr := .col 2
private def defaultD : Expr := .col 3

/-- Source schema of the scanned relation: discriminant plus three result columns. -/
private def sources : Schemas := fun _ => some [.number, .number, .number, .number]

/-- The ordered literal table the index is built from: `7 -> 10`, `9 -> 21`. -/
private def entries : List (Cell × Cell) :=
  [((.num 7), .num 10), ((.num 9), .num 21)]

/-- The compiled `lookup` over that table, default `33`. -/
private def indexed : Expr :=
  .call (.lookup .number entries) kCol (.lit (Cell.num 33))

/-- The hand-written linear scan of the same alternatives: `k = 7 -> 10`,
`k = 9 -> 21`, else `33`. -/
private def chooseArm (lit : ℚ) (value : Cell) (fallback : Expr) : Expr :=
  .call (.choose .number value) (.call .inArray kCol (.lit (.array [.num lit]))) fallback

private def linearScan : Expr :=
  chooseArm 7 (Cell.num 10) (chooseArm 9 (Cell.num 21) (.lit (Cell.num 33)))

/-- Rows chosen to exercise: a repeated key `7` (the first entry must win), the second
key `9`, a key with no entry (`1`) reaching the default, a `NULL` discriminant, and a
row whose *unchosen* arm column is `NULL` (column 2 is `NULL` in row 1 while `armA` is
chosen). -/
private def rows : Table :=
  [[7, 10, 20, 30],
   [9, 11, .null, 31],
   [9, .null, 22, 32],
   [1, 13, 23, 33],
   [.null, 14, 24, .null],
   [7, 15, 25, 36]]

/-- Independent expected output, written row by row: `7 -> 10`, `9 -> 21`, `9 -> 21`,
`1` -> default `33`, `NULL` -> default `33`, repeated `7 -> 10`. -/
private def expected : Table := [[10], [21], [21], [33], [33], [10]]

/-- The claimed rule id is absent from the production registry, so nothing here
pretends the topic is implemented by an optimizer rule. -/
theorem rule_id_absent :
    standardRegistry.rules.any (fun r => r.id == "expr.case-literal-lookup") = false := by
  native_decide

/-- The production `lookup` reproduces the linear `choose` scan on the concrete rows. -/
theorem lookup_matches_scan :
    rows.map (fun r => indexed.eval r) = rows.map (fun r => linearScan.eval r) := by decide

/-- The concrete result equals the independent expected table. -/
theorem concrete_rows :
    rows.map (fun r => [indexed.eval r]) = expected := by decide

/-- Valid near misses: the repeated key `7` resolves through the *first* table entry, a
`NULL` discriminant never selects an entry, and an unmatched key reaches the default. -/
theorem near_misses :
    -- the duplicated key `7` takes the first entry, never a later arm
    indexed.eval (rows[0]) = Cell.num 10 ∧
    (indexed.eval (rows[0]) = Cell.num 25) = false ∧
    -- the `NULL` discriminant falls back to the default, not to the `7`-entry
    indexed.eval (rows[4]) = Cell.num 33 ∧
    (indexed.eval (rows[4]) = Cell.num 14) = false ∧
    -- an unmatched key also reaches the default
    indexed.eval (rows[3]) = Cell.num 33 ∧
    -- both declared keys reach their own entry, including the row whose unchosen arm
    -- column is `NULL`
    indexed.eval (rows[1]) = Cell.num 21 ∧
    indexed.eval (rows[2]) = Cell.num 21 := by decide

/-- The `lookup` builtin keeps first-match semantics among duplicate keys inside the
table, exposes its declared result type, and maps a `NULL` discriminant to the
default cell. -/
theorem first_match :
    (Builtin.result (.lookup .number [((.num 7), .num 1), ((.num 7), .num 2)]))
      = .number ∧
    (Builtin.eval (.lookup .number [((.num 7), .num 1), ((.num 7), .num 2)])
        (.num 7) (.num 0)) = Cell.num 1 ∧
    (Builtin.eval (.lookup .number [((.num 7), .num 1), ((.num 7), .num 2)])
        (.num 7) (.num 0)) ≠ Cell.num 2 ∧
    (Builtin.eval (.lookup .number [((.num 7), .num 1), ((.num 7), .num 2)])
        Cell.null (.num 0)) = Cell.num 0 := by decide

private def data : DB := fun name => if name == "items" then rows else []
private def emptyData : DB := fun _ => []

/-- The indexed projection over a scan of `items`; the roots are `[project, scan]`. -/
private def plan : MultiRoot := ⟨[.project [indexed] 0, .scan "items"], [0, 1]⟩
private def linearPlan : MultiRoot := ⟨[.project [linearScan] 0, .scan "items"], [0, 1]⟩

/-- Non-empty data executes to exactly the expected table at the projection root and to
the scanned relation at the scan root, for both the index form and the linear scan. -/
theorem executes_exactly :
    plan.eval data = [expected, rows] ∧
    linearPlan.eval data = [expected, rows] := by decide

/-- Empty data: the projection produces no rows, and nothing invents a default row. -/
theorem empty_input :
    plan.eval emptyData = [[], []] ∧
    linearPlan.eval emptyData = [[], []] := by decide

/-- A one-key alternative list stays a plain `choose`: no table is built, and the
expression evaluates identically to its single comparison. -/
private def shortExpr : Expr := chooseArm 7 (Cell.num 10) defaultD

theorem short_chain :
    standardRegistry.rules.any (fun r => r.id == "expr.case-literal-lookup") = false ∧
    shortExpr.eval (rows[0]) = Cell.num 10 ∧
    shortExpr.eval (rows[3]) = Cell.num 33 := by
  refine ⟨rule_id_absent, ?_, ?_⟩ <;> decide

/-- Production schema inference types the indexed projection as one numeric column, and
the linear scan the same way. -/
theorem validates :
    plan.validate sources = some [[.number], [.number, .number, .number, .number]] ∧
    linearPlan.validate sources = some [[.number], [.number, .number, .number, .number]] := by decide

#guard plan.eval data == [expected, rows]
#guard plan.eval emptyData == [[], []]

end SummonDB.Tests.Coverage.ExprCaseLiteralLookup
