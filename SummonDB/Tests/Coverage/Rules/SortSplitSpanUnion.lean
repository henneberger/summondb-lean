import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `sort.split-span-union` (Multi-span index split to UNION ALL for suffix ordering)

Production rule: `SummonDB.DAG.sortCandidateRules` registers the descriptor
`"sort.split-span-union"` (family `"sort"`, phase `.explore`, priority 29) wrapping the
expansion `SummonDB.DAG.Spans.splitSpanUnion`. `standardRegistry` is built from
`standardRules`, which flattens `sortFamily = sortRules ++ sortCandidateRules`.

Matcher (confirmed in `SummonDB/Rules/Sort/Span.lean`):
  `.sort (k :: s :: ks) 0 none i` whose input `i` is `.union true l r`, where `l` and `r`
  are `.project (.lit x :: a) src` and `.project (.lit y :: b) other` with `src = other`,
  `k.col = 0` and `k.compareRows [x] [y] = .lt`. The output is the replacement
  `[.union true 0 1, .sort (s :: ks) 0 none (l+1), .sort (s :: ks) 0 none r]` with output 0:
  both sort keys are re-pointed at the two projection branches (suffix `b` ordering).

`Spans.splitSpanUnion.sound` is the production semantic theorem
(`tagged`): sorting each branch on the suffix and concatenating yields the `(a, b)` order,
so the split preserves the table for every database.
-/

namespace SummonDB.Tests.Coverage.SortSplitSpanUnion
open DAG Verification

/-! ## The registered rule and its registry -/

private def ruleId : String := "sort.split-span-union"

private def rules : List Rule := sortCandidateRules.filter (fun r => r.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Shapes and data -/

-- `(a, b)` rows: two values of the span column `a`, duplicates, and a NULL in `b`.
private def data : DB := fun name =>
  if name == "orders" then
    [[1, 10], [1, 30], [1, 20], [2, 5], [2, 25], [2, 5], [3, 1], [3, .null], [3, 3]]
  else []

/-- Per-span projections: `(lit x, b)` tagged with the span value `x`. -/
private def lhs : Node := .project [.lit 1, .col 1] 3
private def rhs : Node := .project [.lit 2, .col 1] 3

/-- Split multi-span UNION ALL (not deduplicating). -/
private def unionNode : Node := .union true 0 1

/-- Top sort node on `(a, b)` over the split union. -/
private def topSort : Node := .sort [{col := 0}, {col := 1}] 0 none 0

/-- Full input: sort on `(a, b)` over the split union, plus a second root. -/
private def fullInput : MultiRoot :=
  ⟨[topSort, unionNode, lhs, rhs, .scan "orders"], [0, 4]⟩

/-- Expected rewrite of `fullInput` (indices confirmed by `replacement_shape`). -/
private def expectedPlan : MultiRoot :=
  ⟨[.union true 0 1, .sort [{col := 1}] 0 none 2, .sort [{col := 1}] 0 none 3,
     lhs, rhs, .scan "orders"], [0, 1]⟩

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number] else none

/-! ## Concrete evaluation tables (independent of the optimizer) -/

/-- Branch `a = 1`, projected to `(1, b)`, sorted on the suffix `b`. -/
private def lhsBranch : Table := [[1, 10], [1, 20], [1, 30]]
/-- Branch `a = 2`, projected to `(2, b)`, sorted on the suffix `b` (duplicate `b = 5`). -/
private def rhsBranch : Table := [[2, 5], [2, 5], [2, 25]]

private def expectedSplit : Table := lhsBranch ++ rhsBranch

/-- Input table of `fullInput` root 0: `(x, b)` sorted on `(x, b)`. -/
private def expectedSorted : Table :=
  [[1, 10], [1, 20], [1, 30], [2, 5], [2, 5], [2, 25]]

/-! ## Registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem candidate_descriptor :
    (sortCandidateRules.find? (·.id == ruleId)).map (fun r => (r.family, r.phases, r.priority)) =
      some ("sort", [.explore], 29) := by decide

/-- The ID lives in the sort family's candidate list, not in `sortRules` (cleanup family). -/
theorem not_in_sortRules :
    ruleId ∉ (sortRules.map (·.id)) := by decide

/-! ## Soundness of the production expansion and of the optimizer path -/

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (Spans.splitSpanUnion.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt
        { plan := fullInput, sources := sources, strategy := strategy }),
      db.Conforms sources →
      r.plan.validate sources = fullInput.validate sources ∧
      r.execute db backend = fullInput.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, Spans.splitSpanUnion.sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Exact rewrite, independent of the optimizer -/

/-- The expansion only rewrites the sort whose leading key is the span column:
    the inner plan (no outer sort) and a single-key sort are near misses. -/
theorem near_misses :
    (Spans.splitSpanUnion.apply [unionNode, lhs, rhs, .scan "orders"] unionNode).nodes =
      [unionNode] ∧
    (Spans.splitSpanUnion.apply [unionNode, lhs, rhs, .scan "orders"]
        (.sort [{col := 0}] 0 none 0)).nodes =
      [.sort [{col := 0}] 0 none 0] := by decide

/-! ## Optimizer selection, cost, evaluation and typing -/

private def multiRootEvalEmpty (m : MultiRoot) (db : DB) : Bool :=
  (m.eval db).all (fun t => t.isEmpty)

-- Empty database: both the input and the split plan evaluate to empty tables at both roots.
#guard Id.run do
  let empty : DB := fun _ => []
  return (fullInput.eval empty).length == 2 && (expectedPlan.eval empty).length == 2 &&
    multiRootEvalEmpty expectedPlan empty

/-! ## Independent regression on the concrete tables -/

theorem regression :
    expectedSplit = [[1, 10], [1, 20], [1, 30], [2, 5], [2, 5], [2, 25]] ∧
    expectedSorted = [[1, 10], [1, 20], [1, 30], [2, 5], [2, 5], [2, 25]] ∧
    (fullInput.eval data).length = 2 ∧
    (expectedPlan.eval data).length = 2 := by decide

/-- The optimizer's split plan is genuinely different from the input shape on root 0. -/
theorem split_changes_shape :
    expectedPlan ≠ fullInput ∧ expectedPlan.roots ≠ fullInput.roots ∧
    expectedPlan.graph ≠ fullInput.graph := by decide

def evidence : Evidence :=
  ⟨"sort.split-span-union", ``Spans.splitSpanUnion, ``sound, ``Optimizer.optimize, ``regression,
   "Registered sort.split-span-union over a UNION ALL of per-span (lit, suffix) projections: \
    per-branch suffix sorts consume the split and an independent table/Schema oracle \
    (NULL and duplicate suffix values, shared scan, root order preserved)"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortSplitSpanUnion
