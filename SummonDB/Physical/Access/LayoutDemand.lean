import SummonDB.Statistics.Distributions
import SummonDB.DAG.Traversal.Indexed
import SummonDB.DAG.References
import SummonDB.Metadata.Schema
import SummonDB.Metadata.Width

namespace SummonDB.Physical

/-!
## Physical Column Demand & Retained Row-Byte Estimation

Pure column-demand analysis used by `Physical.Planning` to estimate retained row
widths after physical projection pruning, without depending on `Rules.*`.
-/

/-- Collect all column indices referenced by an expression. -/
def exprCols : Expr → List Nat
  | .col c => [c]
  | .lit _ => []
  | .abs a => exprCols a
  | .add a b | .mul a b | .call _ a b => exprCols a ++ exprCols b

/-- Collect all column indices referenced by a predicate. -/
def predCols : Pred → List Nat
  | .const _ | .unknown => []
  | .isNull a => exprCols a
  | .eq a b | .gt a b | .notDistinct a b => exprCols a ++ exprCols b
  | .and p q | .or p q => predCols p ++ predCols q
  | .neg p => predCols p

/-- Collect all column indices referenced by an aggregate function. -/
def aggFnCols : Aggregate → List Nat
  | .count => []
  | .countExpr e | .sum e | .min e | .max e | .avg e => exprCols e

/-- Collect all column indices referenced by an aggregate call (excluding order keys). -/
def aggCallCols (c : AggCall) : List Nat :=
  aggFnCols c.fn ++ predCols c.filter

/-- Collect all column indices referenced by a grouping specification. -/
def groupingCols (g : Grouping) : List Nat :=
  g.keys.flatMap exprCols ++ g.calls.flatMap aggCallCols

/-- Check if a grouping specification is eligible for column-subset remapping. -/
def canRemapGrouping (g : Grouping) : Bool :=
  g.sets.isNone && g.calls.all fun c => c.order.isEmpty && !(c.distinct && c.fn == .count)

def isColExpr : Expr → Bool
  | .col _ => true
  | _ => false

/-- Columns in original coordinates at each producer. All parents precede a producer,
so its demand is final when we visit it. Keep input layouts intact for operators
whose positional semantics cannot be remapped (including set and window nodes). -/
def demandedLayouts (g : DAG.Graph) (roots : List Nat) (widths : List Nat) :
    Array (List Nat) := Id.run do
  let full := fun i => List.range (DAG.read widths i)
  let mut cols := Array.replicate g.length ([] : List Nat)
  for i in roots do
    cols := cols.set! i (full i)
  for (n,i) in g.zipIdx do
    let need := cols[i]!
    -- Even an unreferenced input may determine multiplicity. Do not introduce
    -- zero-width physical scans or drop evaluation of computed expressions.
    let computed := match n with
      | .project es _ | .calc _ es _ => es.zipIdx.filterMap fun (e,k) =>
          if isColExpr e then none else some k
      | _ => []
    let out := if need.isEmpty then full i else (need ++ computed).eraseDups.mergeSort (· ≤ ·)
    cols := cols.set! i out
    let child := fun j => i + 1 + j
    let used := fun (es : List Expr) => (out.filterMap fun k => es[k]?).flatMap exprCols
    let inputs : List (Nat × List Nat) := match n with
      | .project es j => [(j, used es)]
      | .calc p es j => [(j, predCols p ++ used es)]
      | .filter p j => [(j, predCols p ++ out)]
      | .sort ks _ _ j => [(j, ks.map (·.col) ++ out)]
      | .aggregate spec j =>
          [(j, if canRemapGrouping spec then groupingCols spec else full (child j))]
      | .join _ p l r =>
          let w := DAG.read widths (child l)
          let refs := out ++ predCols p
          [(l, refs.filter (· < w)), (r, (refs.filter (w ≤ ·)).map (· - w))]
      | _ => n.refs.map fun j => (j, full (child j))
    for (j,cs) in inputs do
      let k := child j
      -- The existing scan planner already handles these consumers. Keep the
      -- filter adjacent to its scan so it can still become a table filter.
      let direct := match n, g[k]? with
        | .filter .., some (.scan _) | .project .., some (.scan _)
        | .calc .., some (.scan _) | .aggregate .., some (.scan _) =>
          DAG.refCount g roots k == 1
        | _, _ => false
      cols := cols.modify k fun old => if direct then full k else cs ++ old
  return cols

/-- Estimate the output payload after physical pruning, without changing the
    logical graph or any positional statistics. Ask the same statistics provider
    to price the retained projection so wide columns are charged individually.
    As in pruning, fall back to the original layout if widths are unknown. -/
def retainedRowBytes (s : Stats) (m : DAG.MultiRoot) (get : Nat → PlanStats) :
    Array (Option Nat) := Id.run do
  let entries := (Array.range m.graph.length).map get
  let original := entries.map (·.rowBytes)
  let some refine := s.refine | return original
  if !m.valid then return original
  let ws := DAG.tabulateAt (fun i child n => match n with
    | .scan _ => entries[i]!.origins.map List.length
    | _ => DAG.rowWidthProperty.derive child n) m.graph 0
  let some widths := ws.mapM id | return original
  let layouts := demandedLayouts m.graph m.roots widths
  let mut sizes := original
  for (cols,i) in layouts.toList.zipIdx do
    let w := DAG.read widths i
    if cols.any (· ≥ w) then return original
    if cols.isEmpty || cols.length == w then continue
    let input := entries[i]!
    if input.origins.any (·.length != w) then continue
    let projected := refine (fun _ => input) (.project (cols.map Expr.col) 0) input.rows
    if let some bytes := projected.rowBytes then
      sizes := sizes.set! i (some bytes)
  return sizes

end SummonDB.Physical
