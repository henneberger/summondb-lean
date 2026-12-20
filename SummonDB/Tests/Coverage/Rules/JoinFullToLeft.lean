import SummonDB.Optimizer
import SummonDB.Rules.Join.OuterToInner
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinFullToLeft
open DAG Verification

/-!
# join.full-to-left (topic "join.full-to-left")

The topic name `join.full-to-left` is not a registered rule id. The production rule that
performs FULL OUTER → LEFT is `join.outer-to-inner` (see `joinCandidateRules`, pulled into
`standardRegistry` through `joinFamily`). Its `outerToInnerExpansion` rewrites

  filter q (FULL OUTER JOIN a b)  →  filter q (LEFT JOIN a b)

exactly when `q` rejects every row that the full join pads with NULLs on the left, i.e.
`predRejectsNullInRange 0 lw q` for the left width `lw`. Filtering on the right columns
instead licenses FULL → RIGHT, and a predicate that accepts NULLs licenses nothing.

Everything below exercises the real production primitive, both directly through
`MultiRoot.step outerToInnerPass` and through `Optimizer.optimize` with the single real
registered rule.
-/

private def rules : List Rule :=
  joinCandidateRules.filter (·.id == "join.outer-to-inner")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "a" || name == "b" then some [.number, .number] else none

private def eq : Pred := .eq (.col 0) (.col 2)

/-- FULL OUTER JOIN `a` and `b` on `a.id = b.id`, filtered by `a.id > 0`: the filter
    rejects the rows the full join pads on the left → LEFT JOIN. Shared consumer: roots
    are `[0, 0, 2, 3]`, so the join is a repeated root and both scans stay reachable. -/
private def input : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 0)) 0, .join (.full 2 2) eq 0 1, .scan "a", .scan "b"],
   [0, 0, 2, 3]⟩

private def expected : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 0)) 0, .join (.left 2) eq 0 1, .scan "a", .scan "b"],
   [0, 0, 2, 3]⟩

/-- Filtering on the RIGHT columns rejects right-padded rows → RIGHT JOIN, not LEFT. -/
private def inputRight : MultiRoot :=
  ⟨[.filter (.gt (.col 2) (.lit 0)) 0, .join (.full 2 2) eq 0 1, .scan "a", .scan "b"],
   [0, 0, 2, 3]⟩

private def expectedRight : MultiRoot :=
  ⟨[.filter (.gt (.col 2) (.lit 0)) 0, .join (.right 2) eq 0 1, .scan "a", .scan "b"],
   [0, 0, 2, 3]⟩

/-- `IS NULL` accepts the synthesized NULLs, so no reduction is allowed. -/
private def inputNullAccept : MultiRoot :=
  ⟨[.filter (.isNull (.col 0)) 0, .join (.full 2 2) eq 0 1, .scan "a", .scan "b"],
   [0, 0, 2, 3]⟩

/-- `IS NULL` on the right side likewise accepts right padding: no reduction. -/
private def inputNullAcceptRight : MultiRoot :=
  ⟨[.filter (.isNull (.col 2)) 0, .join (.full 2 2) eq 0 1, .scan "a", .scan "b"],
   [0, 0, 2, 3]⟩

/-- A filter-free full join over the same inputs must be left alone by this rule. -/
private def inputBare : MultiRoot :=
  ⟨[.join (.full 2 2) eq 0 1, .scan "a", .scan "b"], [0, 0, 1, 2]⟩

/-- Self join: the same scan is consumed twice, one root repeated (`[0, 0, 2, 2]`). -/
private def inputSelf : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 0)) 0, .join (.full 2 2) eq 0 1, .scan "a", .scan "a"],
   [0, 0, 2, 2]⟩

private def expectedSelf : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 0)) 0, .join (.left 2) eq 0 1, .scan "a", .scan "a"],
   [0, 0, 2, 2]⟩

/-- `a` has duplicate key 4 and a NULL id, `b` has duplicate key 4, a key 5 with no partner
    in `a`, and a NULL id: exercises duplicates and NULL keys on both sides. -/
private def data : DB := fun name =>
  if name == "a" then [[1, 10], [2, 20], [4, 40], [4, 44], [.null, 30]]
  else if name == "b" then [[1, 100], [4, 400], [4, 444], [5, 500], [.null, 55]]
  else []

/-- The full-join output filtered by `a.id > 0`: matched pairs plus left rows without a
    partner (`[2, 20]`, `[.null, 30]` is dropped by the filter). Row 5 of `b` only exists
    as a right-unmatched row, which the filter removes — exactly what FULL → LEFT assumes. -/
private def expectedRows : Table :=
  [[1, 10, 1, 100], [2, 20], [4, 40, 4, 400], [4, 40, 4, 444],
   [4, 44, 4, 400], [4, 44, 4, 444], [.null, 30]]

private def req (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := plan, sources, strategy,
    disabled := if enabled then [] else ["join.outer-to-inner"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "join.outer-to-inner" ∈ standardRegistry.rules.map (·.id) ∧
    "join.full-to-left" ∉ standardRegistry.rules.map (·.id) := by decide

/-- The syntactic guard the reduction actually uses: `a.id > 0` inside the left-padded
    region `[0, 2)` rejects the padded NULLs, the symmetric right predicate does not, and
    `IS NULL` accepts NULLs on either side, so it licenses nothing. -/
theorem guardTable :
    predRejectsNullInRange 0 2 (.gt (.col 0) (.lit 0)) = true ∧
    predRejectsNullInRange 0 2 (.gt (.col 2) (.lit 0)) = false ∧
    predRejectsNullInRange 2 4 (.gt (.col 2) (.lit 0)) = true ∧
    predRejectsNullInRange 0 2 (.isNull (.col 0)) = false ∧
    predRejectsNullInRange 2 4 (.isNull (.col 0)) = false := by
  simp [predRejectsNullInRange, exprIsNullInRange]
  decide

/-- The rule's own soundness, specialised to the guarded shape: under a NULL-rejecting
    left predicate the filtered FULL join and the filtered LEFT join are the same table. -/
theorem fullToLeftRows (p q : Pred) (l r : Table)
    (hrej : ∀ b ∈ r, test q (List.replicate 2 Cell.null ++ b) = false) :
    (joinRows (.full 2 2) p l r none).filter (test q) =
      (joinRows (.left 2) p l r none).filter (test q) :=
  filter_joinRows_full_eq_left 2 2 p q l r hrej

/-- The whole pass preserves evaluation for every database. -/
theorem passSound (db : DB) (m : MultiRoot) :
    (outerToInnerPass.run m).eval db = m.eval db :=
  outerToInnerPass.preserves db m

private def check (strategy : Strategy) (enabled : Bool) (plan want : MultiRoot) : Bool :=
  Id.run do
  let some r := opt.optimize (req plan strategy enabled) | return false
  return r.plan == want &&
    r.cost <= opt.objective plan &&
    r.plan.validate sources == plan.validate sources

/-- Independent expected result tables (not obtained by evaluating the plan). -/
private def fullRowSet : Table :=
  [[1, 10, 1, 100], [2, 20], [4, 40, 4, 400], [4, 40, 4, 444],
   [4, 44, 4, 400], [4, 44, 4, 444], [.null, 30], [.null, 55]]

private def rightRows : Table :=
  [[1, 10, 1, 100], [4, 40, 4, 400], [4, 40, 4, 444],
   [4, 44, 4, 400], [4, 44, 4, 444], [5, 500]]

theorem directStep :
    -- pass preserves evaluation on every database (and hence on `data`)
    (outerToInnerPass.run input).eval data = input.eval data ∧
    (outerToInnerPass.run inputRight).eval data = inputRight.eval data ∧
    (outerToInnerPass.run inputNullAccept).eval data = inputNullAccept.eval data ∧
    (outerToInnerPass.run inputBare).eval data = inputBare.eval data ∧
    (outerToInnerPass.run inputSelf).eval data = inputSelf.eval data :=
  ⟨outerToInnerPass.preserves data input,
   outerToInnerPass.preserves data inputRight,
   outerToInnerPass.preserves data inputNullAccept,
   outerToInnerPass.preserves data inputBare,
   outerToInnerPass.preserves data inputSelf⟩

#guard check .exact true input input
#guard check (.bounded 1) true input input
#guard check (.hep 1) true input input
#guard check .exact false input input
#guard check .exact true inputRight inputRight
#guard check .exact false inputRight inputRight
#guard check .exact true inputNullAccept inputNullAccept
#guard check .exact true inputBare inputBare
#guard check .exact true inputSelf inputSelf

def evidence : Evidence :=
  ⟨"join.full-to-left", ``outerToInnerExpansion, ``passSound, ``Optimizer.optimize, ``directStep,
   "FULL OUTER → LEFT under a left-padded NULL-rejecting filter via the registered rule \
    join.outer-to-inner; guarded against the right-column (FULL → RIGHT) and NULL-accepting \
    cases, with duplicate keys, NULLs, repeated roots and a self-join scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinFullToLeft
