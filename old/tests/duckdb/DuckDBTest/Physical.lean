import Mathlib.Algebra.Order.Ring.Rat
import SummonDB.IR.Relational.Node
import SummonDB.Statistics.Distributions
import DuckDBTest.Operators
import SummonDB.Semantics.Aggregates

open SummonDB

namespace DuckDBTest.Native

/-- Translate the selected policy to the native constructor that accepts its predicate. -/
def joinOperator (hashWidth : Option Nat) (kind : JoinKind) (p : Pred) : Operator :=
  match hashWidth, kind, p with
  | some _, _, _ => .HASH_JOIN
  | none, .inner, .const true => .CROSS_PRODUCT
  | none, _, _ => .BLOCKWISE_NL_JOIN

/-- Share SUM(x) with AVG(x) only for identical inputs, with the same
    NULL-elimination semantics and no filters, ordering or DISTINCT. -/
def sharedTotals (calls : List AggCall) (decimal : List Nat) : List (Nat × Nat) :=
  calls.zipIdx.filterMap fun (c,i) => do
    let .avg (.col k) := c.fn | none
    guard (c == {fn := .avg (.col k)})
    guard (decimal.contains i)
    -- A self index requests a new total when no matching SUM is available.
    let j := calls.findIdx? (· == {fn := .sum (.col k)})
    return (i,j.getD i)

/-- Decimal AVG denominator in the original aggregate call layout. A missing
    slot keeps COUNT(argument). Only unconditional non-null AVG inputs may
    share an unfiltered COUNT(*) or the first such AVG's count slot. -/
def sharedDenominators (calls : List AggCall) (nonNull : List Nat)
    (totals : List (Nat × Nat)) : List (Nat × Nat × Option Nat) :=
  let nonNullAvg := fun (i : Nat) => match calls[i]? with
    | some {fn := .avg (.col k), ..} => nonNull.contains k
    | _ => false
  let slot := (calls.findIdx? (· == {fn := .count})).orElse fun _ =>
    (totals.find? fun (i,_) => nonNullAvg i).map Prod.fst
  totals.map fun (i,j) => (i, j, if nonNullAvg i then slot else none)

theorem splitAvg_sound (e : Expr) (xs : Table)
    (numeric : (present e xs).length = (numbers e xs).length) :
    (do let s ← (Aggregate.sum e).eval xs
        let n ← (Aggregate.countExpr e).eval xs
        pure (s / n)) = (Aggregate.avg e).eval xs := by
  simp [Aggregate.eval, count, numeric, avg, finishAvg, finishSum]
  split <;> simp

/-- The per-row INTEGER multiplication must be total before it can be moved
    past SUM. Use storage bounds, never sampled bounds or estimated NDV. -/
def safeScale (c : ColumnStats) (k : ℚ) : Bool :=
  let fits := fun x : ℚ => decide (-2147483648 ≤ x ∧ x ≤ 2147483647)
  match c.lower, c.upper with
  | some lo, some hi => decide (lo ≤ hi) && k.den == 1 && fits k && fits (lo*k) && fits (hi*k)
  | _, _ => false

theorem safeScale_fits (lo hi k x : ℚ)
    (safe : safeScale {lower := some lo, upper := some hi} k)
    (hx : lo ≤ x ∧ x ≤ hi) : -2147483648 ≤ x*k ∧ x*k ≤ 2147483647 := by
  simp [safeScale] at safe
  rcases safe with ⟨⟨_,hl⟩,hh⟩
  rcases le_total 0 k with pos|neg
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hx.1 pos),
      (mul_le_mul_of_nonneg_right hx.2 pos).trans hh.2⟩
  · exact ⟨hh.1.trans (mul_le_mul_of_nonpos_right hx.2 neg),
      (mul_le_mul_of_nonpos_right hx.1 neg).trans hl.2⟩

end DuckDBTest.Native
