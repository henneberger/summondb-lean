import SummonDB.Semantics.Joins

namespace SummonDB.Rules.Graph.Metrics
open SummonDB

/-- Per-depth execution metrics for a relational `Iteration` (`repeatUnion`). -/
structure DepthStats where
  depth : Nat
  frontierRows : Nat
  eligibleExpansions : Nat
  freshRows : Nat
  cumulativeRows : Nat
  deriving Repr, DecidableEq

/-- Trace `Iteration.run` step-by-step, returning `(finalTable, perDepthStats)`.
Depth 0 records the initial frontier (after `setRows spec.all seed`); each subsequent
depth `d + 1` records the active frontier, how many `(frontier, edge)` transitions
matched `spec.condition`, how many fresh rows were admitted, and cumulative rows. -/
def traceIterationWithResult (spec : Iteration) (seed links : Table) :
    Table × List DepthStats :=
  let advance (delta : Table) : Table :=
    (joinRows .inner spec.condition delta links).map (SummonDB.project spec.project)
  let rec go (depth : Nat) (acc delta : Table) : Nat → Table × List DepthStats
    | 0 => (acc, [])
    | n + 1 =>
      if delta.isEmpty then (acc, [])
      else
        let next := advance delta
        let fresh := if spec.all then next else next.eraseDups.filter (!acc.contains ·)
        let acc' := acc ++ fresh
        let stat : DepthStats :=
          { depth := depth
            frontierRows := delta.length
            eligibleExpansions := next.length
            freshRows := fresh.length
            cumulativeRows := acc'.length }
        let (finalTab, rest) := go (depth + 1) acc' fresh n
        (finalTab, stat :: rest)
  let init := if spec.all then seed else seed.eraseDups
  let stat0 : DepthStats :=
    { depth := 0
      frontierRows := init.length
      eligibleExpansions := 0
      freshRows := init.length
      cumulativeRows := init.length }
  let (finalTab, steps) := go 1 init init spec.limit
  (finalTab, stat0 :: steps)

def traceIteration (spec : Iteration) (seed links : Table) : List DepthStats :=
  (traceIterationWithResult spec seed links).2

private theorem traceGo_fst_eq_iterateRows_go (spec : Iteration) (advance : Table → Table) :
    ∀ (depth : Nat) (acc delta : Table) (n : Nat),
      (traceIterationWithResult.go spec advance depth acc delta n).1 =
        iterateRows.go spec.all advance acc delta n
  | _, acc, _, 0 => rfl
  | depth, acc, delta, n + 1 => by
    unfold traceIterationWithResult.go iterateRows.go
    dsimp only
    split
    · rfl
    · exact traceGo_fst_eq_iterateRows_go spec advance (depth + 1) _ _ n

/-- The traced execution produces the exact same table as `Iteration.run`. -/
theorem traceIterationWithResult_fst_eq_run (spec : Iteration) (seed links : Table) :
    (traceIterationWithResult spec seed links).1 = spec.run seed links :=
  traceGo_fst_eq_iterateRows_go spec _ 1 _ _ spec.limit

/-- Total eligible expansions across all depths. -/
def totalExpansions (stats : List DepthStats) : Nat :=
  stats.foldl (fun acc s => acc + s.eligibleExpansions) 0

/-- Peak frontier size across all depths. -/
def peakFrontier (stats : List DepthStats) : Nat :=
  stats.foldl (fun acc s => max acc s.frontierRows) 0

end SummonDB.Rules.Graph.Metrics
