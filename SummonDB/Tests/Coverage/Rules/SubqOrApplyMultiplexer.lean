import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `subq.or-apply-multiplexer` — OR-of-pattern multiplexer contract

-- GAP: no production rule is registered under the id `subq.or-apply-multiplexer`
-- (nor under any spelling containing `multiplexer` or `or-apply`). The topic's
-- described rewrite — a short-circuit multiplexer that evaluates an `OR` of
-- pattern predicates as a union of per-disjunct sub-plans — has no registered
-- `Rule` in `standardRegistry`. Per the contract we therefore test the closest
-- REAL production primitives that a multiplexer must respect:

--   * `SummonDB.DAG.filterThroughUnion` (the registered `filter.push` expansion
--     arm) — it multiplexes one predicate onto every branch of a `union`,
--     which is exactly the shape a disjunctive multiplexer produces;
--   * `SummonDB.Pred.eval` / `Truth.or` — three-valued OR acceptance, so the
--     multiplexer's branch selection must be NULL-correct;
--   * `SummonDB.DAG.MultiRoot.step` + `SummonDB.Optimizer.optimize` — the actual
--     production selection path with explicit expected tables and schemas.

-- Since no `subq.or-apply-multiplexer` rule exists, no `Evidence` is emitted.
-/

namespace SummonDB.Tests.Coverage.SubqOrApplyMultiplexer
open DAG Verification

/-! ## 1. The real registered rule that multiplexes a predicate over branches -/

/-- Production primitive under test: the `union`-distribution arm of the
registered `filter.push` expansion, plus the rule that schedules it. -/
private def muxRules := explorationRules.filter (·.id == "filter.push")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create muxRules).get (by decide) }

/-- `p v = 1 OR (v > 3)`: a disjunction of two pattern predicates, 3-valued
under NULL because `= 1` and `> 3` both yield `unknown` for NULL. -/
private def disj : Pred := .or (.eq (.col 0) (.lit (.scalar (.num 1))))
  (.gt (.col 0) (.lit (.scalar (.num 3))))

/-- Two branches selected by the disjuncts, joined by a bag `union`
(`all := true`) so both sub-plans contribute their own rows. -/
private def multiplexed : Graph :=
  [.union true 1 2,
   .filter (.eq (.col 0) (.lit (.scalar (.num 1)))) 3,
   .filter (.gt (.col 0) (.lit (.scalar (.num 3)))) 3,
   .scan "t"]

/-- The equivalent single-filter plan: one `filter` over the shared scan. -/
private def singleFilter : Graph := [.filter disj 0, .scan "t"]

private def input : MultiRoot := ⟨multiplexed, [0, 3, 0]⟩
private def equiv : MultiRoot := ⟨singleFilter, [0, 1, 0]⟩

/-- NULL and duplicate rows; `5` appears twice, and `1` matches both branches. -/
private def data : DB := fun _ => [[.null], [.scalar (.num 1)], [.scalar (.num 4)],
  [.scalar (.num 4)], [.scalar (.num 9)]]

/-- Explicit expected table for the multiplexed roots: the bag union of the two
branch filters (deduplicating nothing, `1` is emitted by both branches). -/
private def expectedMux : Table :=
  [[.scalar (.num 1)], [.scalar (.num 4)], [.scalar (.num 4)],
   [.scalar (.num 1)], [.scalar (.num 4)], [.scalar (.num 4)], [.scalar (.num 9)]]

/-- Explicit expected table for the single-filter disjunction (one row per input
row that satisfies the OR; NULL rejects in both). -/
private def expectedSingle : Table :=
  [[.scalar (.num 1)], [.scalar (.num 4)], [.scalar (.num 4)], [.scalar (.num 9)]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["filter.push"] }

/-! ## 2. Registration is proved from the actual `standardRegistry` -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "filter.push" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The multiplexer's `union` arm really is the production `filterThroughUnion`
`FilterRule` (a positive match and a near miss). -/
theorem unionMultiplexerMatch :
    filterThroughUnion.match? disj (.union true 1 2) = some [.union true 0 1, .filter disj 2, .filter disj 3] ∧
    filterThroughUnion.match? disj (.union true 0 1) = some [.union true 0 1, .filter disj 1, .filter disj 2] ∧
    -- near miss: a *bag* union still distributes (bag union of filters), but a
    -- non-union node must be rejected by this arm.
    filterThroughUnion.match? disj (.scan "t") = none ∧
    filterThroughUnion.match? disj (.filter disj 0) = none := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := r.plan
  let muxOK := plan == input && r.execute data == [expectedMux, data "t", expectedMux]
  let offOK := r.execute data == input.eval data
  return muxOK && offOK &&
    plan.validate (request strategy true).sources ==
      some [[.number], [.number], [.number]] &&
    (if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- The disjunction is NOT equivalent to the multiplexed union: a union of
    -- two branch filters emits the doubly-matched row twice, while the single
    -- filter emits it once. This is the load-bearing semantic boundary.
    expectedMux ≠ expectedSingle ∧
    (spec.disjAccept 1) = true ∧
    input.eval data = [expectedMux, data "t", expectedMux] ∧
    equiv.eval data = [expectedSingle, data "t", expectedSingle] ∧
    input.validate (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

/-! ## 3. Three-valued OR acceptance that any OR multiplexer must respect -/

/-- `Truth.or` acceptance on the real `Pred.eval`/`test` pipeline: a NULL row is
rejected by both disjuncts and by the OR; a row satisfying one disjunct is
accepted by the OR even when the other disjunct is unknown. -/
theorem orThreeValued :
    -- NULL row: `= 1` is unknown, `> 3` is unknown, OR is unknown → reject.
    test disj [.null] = false ∧
    test (.eq (.col 0) (.lit (.scalar (.num 1)))) [.null] = false ∧
    test (.gt (.col 0) (.lit (.scalar (.num 3)))) [.null] = false ∧
    -- true ∨ unknown = true in Kleene logic → accept.
    test disj [.scalar (.num 1)] = true ∧
    -- false ∨ true = true.
    test disj [.scalar (.num 4)] = true ∧
    -- false ∨ false = false.
    test disj [.scalar (.num 2)] = false := by decide

/-! ## 4. Guarded optimizer runs with explicit expected tables at each root -/

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## 5. Soundness of the production pass that owns the multiplexer arm -/

theorem sound :
    "filter.push" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pushDown.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pushDown.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

end SummonDB.Tests.Coverage.SubqOrApplyMultiplexer
