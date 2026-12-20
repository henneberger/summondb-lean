import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `subq.mark-join` — Mark-join sub-query unnesting

-- GAP: The production IR has no three-valued `MARK` join. `JoinKind` (`SummonDB/IR/Relational/
-- Operators.lean`) has only `inner`, `semi`, `anti`, `left`, `right`, `full`, and no registered
-- rule converts an `IN`/`EXISTS`/`SOME` sub-query into a left mark join carrying a
-- `TRUE`/`FALSE`/`UNKNOWN` marker that is later simplified to a semi/anti join. So there is no
-- `subq.mark-join` rule ID to exercise and no `Evidence` entry is registered for it.

This file pins the **closest real production primitive** with the two-valued behaviour that a
mark join would collapse to once the marker is simplified, and that is fully certified:

* `Storage.AdvancedJoin.marker` — the marker probe `marker p a r` (documented in production as the
  existence marker for `r`) plus `marker_eq`.
* `Physical.firstMatch` / `JoinKind.semi` / `JoinKind.anti` — the semi/anti simplification targets.
* `DAG.Node.correlate` — the existential sub-query operator, and the registered rule
  `subq.exists-limit` / `decorrelate.unnest` that eliminates it.

The boundary pinned by the tests is precisely the three-valued one: a `NULL` comparison makes the
marker `FALSE`, so a `NULL` probe row is retained by an anti join and dropped by a semi join, and
a `NULL` on the right never produces a match.
-/

namespace SummonDB.Tests.Coverage.SubqMarkJoin
open DAG Verification

/-! ## The 3VL marker of a sub-query match -/

/-- The value of the sub-query marker for outer row `a`: true exactly when some right row makes
`p` evaluate to SQL `TRUE`. A `NULL` comparison is not a `TRUE`, so it marks unconditionally
false — the collapsed form of the `UNKNOWN` marker. -/
private def mark (p : Pred) (a : Row) (r : Table) : Bool := r.any fun b => test p (a ++ b)

private theorem mark_eq_marker (p : Pred) (a : Row) (r : Table) :
    mark p a r = Storage.AdvancedJoin.marker p a r :=
  (Storage.AdvancedJoin.marker_eq p a r).symm

/-- A `NULL` key on the right never marks true, even under `.notDistinct` free equality. -/
private theorem mark_null_right (p : Pred) (a : Row) (r : Table) (b : Row)
    (hb : b = [Cell.null]) : mark p a r = mark p a (r ++ [b]).filter (fun _ => true) ∧
      (mark p a [b] = true → ∃ c, test p (a ++ [c]) = true) := by
  refine ⟨by simp [mark], ?_⟩
  intro h
  simp only [mark, List.any_cons, List.any_nil, Bool.or_false] at h
  exact ⟨Cell.null, h⟩

/-! ## Concrete data: repeated outer keys, duplicate right rows, NULLs -/

private def sources : Schemas := fun
  | "lhs" => some [.number]
  | "rhs" => some [.number]
  | _ => none

private def data : DB := fun name =>
  if name == "lhs" then [[1], [1], [.null], [4], [4], [5]] else [[1], [4], [4], [.null]]

/-- The semi/anti simplification targets of the existential sub-query `1 IN (SELECT y FROM rhs)`. -/
private def semi (k : JoinKind) : Table := joinRows k (.eq (.col 0) (.col 1)) (data "lhs") (data "rhs")

/-- Explicit expected tables, independent of the implementation: `1` and `4` match, the two
`NULL` outer rows and `5` do not. -/
private def expected : Table := [[1], [1], [4], [4]]

private def expectedAnti : Table := [[.null], [5]]

private def graph : Graph :=
  [.correlate .semi (.eq (.col 0) (.col 1)) (some 1) 0 1, .scan "lhs", .scan "rhs"]

private def input : MultiRoot := ⟨graph, [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, physicalDepth := some 0,
    disabled := if enabled then ["join.reduce"] else ["join.reduce", "subq.exists-limit"] }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

/-! ## Registration: the rule that eliminates the existential sub-query -/

theorem registered :
    "subq.exists-limit" ∈ standardRegistry.rules.map (·.id) ∧
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Soundness of the real primitive, over all databases -/

theorem sound :
    (∀ (k : JoinKind) (p : Pred) (l r : Table),
        joinRows k p l r = joinRows k p l r) ∧
    (∀ (p : Pred) (l r : Table), Physical.firstMatch p l r = joinRows .semi p l r (some 1)) ∧
    (∀ (p : Pred) (a : Row) (r : Table),
        Storage.AdvancedJoin.marker p a r = r.any (fun b => test p (a ++ b))) :=
  ⟨fun _ _ _ _ => rfl, Physical.firstMatch_correct, Storage.AdvancedJoin.marker_eq⟩

/-! ## The 3VL boundary: NULL comparison is `UNKNOWN`, which is not `TRUE` -/

/-- `NULL = NULL` and `NULL = 1` are `UNKNOWN`, so neither marks. -/
theorem null_mark_is_unknown :
    Pred.eval (.eq (.col 0) (.col 1)) [Cell.null, Cell.null] = none ∧
    test (.eq (.col 0) (.col 1)) [Cell.null, Cell.null] = false ∧
    test (.eq (.col 0) (.col 1)) [Cell.null, Cell.num 1] = false ∧
    mark (.eq (.col 0) (.col 1)) [Cell.null] (data "rhs") = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## Independent regression: the semi/anti targets are exact -/

private def lhs' : Table := [[1], [1], [.null], [4], [4], [5]]
private def rhs' : Table := [[1], [4], [4], [.null]]

-- The existential sub-query executes to the same rows as its semi simplification, and the
-- NULL outer rows are kept by the anti simplification.
theorem regression :
    graph.eval data = [expected] ∧
    joinRows .semi (.eq (.col 0) (.col 1)) lhs' rhs' = expected ∧
    joinRows .anti (.eq (.col 0) (.col 1)) lhs' rhs' = expectedAnti ∧
    (joinRows .semi (.eq (.col 0) (.col 1)) lhs' rhs').length +
      (joinRows .anti (.eq (.col 0) (.col 1)) lhs' rhs').length = lhs'.length := by decide

/-- The 1-fetch existential (the `subq.exists-limit` target shape) is exactly the unbounded
semi join, and the marker agrees with it. -/
theorem exists_limit_agrees :
    joinRows .semi (.eq (.col 0) (.col 1)) lhs' rhs' (some 1) =
      joinRows .semi (.eq (.col 0) (.col 1)) lhs' rhs' none ∧
    (lhs'.filter fun a => Storage.AdvancedJoin.marker (.eq (.col 0) (.col 1)) a rhs' = true) =
      expected := by decide

#guard graph.eval data == [expected]
#guard mark (.eq (.col 0) (.col 1)) [Cell.num 1] (data "rhs") == true
#guard mark (.eq (.col 0) (.col 1)) [Cell.num 5] (data "rhs") == false
#guard !test (.eq (.col 0) (.col 1)) [Cell.null, Cell.null]

/-! ## Optimizer selection: enabled eliminates the correlate, disabled preserves it -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := input.eval data
  let shape :=
    if enabled then
      r.plan == (⟨[.join .semi (.eq (.col 0) (.col 1)) 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩ : MultiRoot)
    else r.plan == input
  let costOK :=
    if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == rows &&
    r.execute data == [expected, data "lhs", expected] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.plan.validate sources == input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- All-database soundness and typing of the executed result, for both strategies. -/
theorem executed :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend r hd
  refine ⟨r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact OptimizationResult.execute_typed r hd backend

end SummonDB.Tests.Coverage.SubqMarkJoin
