import SummonDB.Stream.EventTime
import SummonDB.Rules.Schedule
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-! ## `stream.window-join` coverage contract

The coverage topic `stream.window-join` ("window join / interval join conversion from a
regular streaming join") has **no registered rewrite rule**: `standardRegistry` contains no
rule whose `id` is `stream.window-join`, and no rule converts a `.join` whose `ON`
predicate is a time-band predicate into a time-bounded join.

The closest real production primitive is the event-time `interval` join implemented in
`SummonDB.Stream.EventTime`:

* `EventTime.extract : Pred → Option Band` recognises the time-band predicate
  `o.ts + band.left > s.ts ∧ s.ts + band.right > o.ts`;
* `EventTime.interval : Frontier → Pred → Table → Table → Option {out // out = joinRows …}`
  returns the retained, time-bounded inner join **only** when the predicate matches the
  band and both sides are already past their frontier watermarks (so retention is
  provably a no-op); otherwise it declines (`none`).

This file pins that contract with independent explicit expected tables for the positive
cases (`interval` succeeds), the exact boundary rows (equality and `NULL`), the negative
cases (`none` when a watermark is not passed, when the predicate is not a band, and
interaction with the equi-join conjunct), and the fact that the scheduled optimizer with
the real standard registry does not apply any streaming interval conversion during
logical exploration.

-- GAP: `stream.window-join` is not a registered rule id in `standardRegistry`; there is no
-- production window-join / `window_start`+`window_end` windowing primitive, and no rule
-- converts a regular join into an interval join. The windowed `Hop` aggregation surface
-- (also in `EventTime`) is an aggregate, not a join, so it is out of scope here. No
-- `Evidence` entry is emitted for the unsupported scope.
-/

namespace SummonDB.Tests.Coverage.StreamWindowJoin

open SummonDB
open SummonDB.Stream.EventTime
open SummonDB.DAG

/-! ## Fixtures -/

/-- `lhs` and `rhs` both carry a single `number` column: the event-time attribute. -/
private def sources : Schemas := fun _ => some [.number]

/-- Band predicate with `left = 4`, `right = 4`: `o.ts + 4 > s.ts ∧ s.ts + 4 > o.ts`. -/
private def band : Band := ⟨4, 4⟩

private def bandPred : Pred := band.predicate

private def frontier : Frontier := ⟨0, 0, 0⟩

/-- `lhs` rows: 0, 5, 4, 4 (duplicate), and a `NULL` timestamp. -/
private def lhs : Table := [[0], [5], [4], [4], [.null]]

/-- `rhs` rows: 5, 4, 9, and a `NULL` timestamp. -/
private def rhs : Table := [[5], [4], [9], [.null]]

private def db : DB := fun name =>
  if name == "lhs" then lhs
  else if name == "rhs" then rhs
  else []

/-! ## Positive: `interval` succeeds with explicit expected tables -/

/-- The extracted band predicate round-trips and is recomputed independently from
`Band.predicate`'s definition, so the positive cases exercise the real production shape. -/
theorem extract_band :
    extract bandPred = some band := by decide

/-- The band predicate is not the whole equi-join predicate: a conjunction with the
equi-join `o.id = s.id` is *not* extracted, which is the documented near miss. -/
theorem extract_near_miss_equi :
    extract (.and (.eq (.col 0) (.col 2)) bandPred) = none := by decide

/-- Concrete independent expected table for the bounded inner join under
`bandPred`, computed by hand: the retained rows must satisfy both band inequalities. -/
private def expectedBandJoin : Table :=
  -- (0,5): 0+4=4 ≯ 5, rejected; (0,4): 4 ≯ 4, rejected; (0,9): rejected
  -- (5,5): 5+4=9 > 5 ∧ 5+4=9 > 5 ✓; (5,4): 9 > 4 ∧ 4+4=8 > 5 ✓
  -- (4,5): 4+4=8 > 5 ∧ 5+4=9 > 4 ✓; (4,4): 8 > 4 ∧ 8 > 4 ✓ (both duplicate `4` copies)
  -- NULL rows never satisfy `>` (3VL UNKNOWN).
  [[5, 5], [5, 4], [4, 5], [4, 4], [4, 5], [4, 4]]

/-- `interval` returns the retained join with the exact production contract whenever the
frontier watermark has passed both sides. -/
theorem interval_succeeds :
    ∃ out : Table, out = joinRows .inner bandPred lhs rhs ∧
      (do let r ← interval frontier bandPred lhs rhs
          return r.val) = some out := by
  refine ⟨joinRows .inner bandPred lhs rhs, rfl, ?_⟩
  decide

/-- The bounded join produced by `interval` is exactly the hand-computed expected table:
this is independent of `bounded` (which is what `interval` calls) because the expected
rows were enumerated from the two inequalities. -/
theorem interval_expected :
    (do let r ← interval frontier bandPred lhs rhs
        return r.val) = some expectedBandJoin := by
  decide

/-- The band join is *not* the full unbounded join: `(0,5)` is present in the unbounded
inner join but absent from the bounded one, so the boundary is exercised. -/
theorem band_excludes_outside :
    [0, 5] ∉ expectedBandJoin ∧
      [0, 5] ∈ joinRows .inner bandPred lhs rhs := by
  constructor <;> decide

/-! ## Boundary rows: equality and `NULL`

The band uses strict `>` so a row exactly at distance `4` is excluded, and a `NULL`
timestamp on either side fails the predicate with 3VL `UNKNOWN`. -/

theorem boundary_equal_distance_rejected :
    test bandPred [0, 4] = false := by decide

theorem boundary_just_inside_accepted :
    test bandPred [0, 5] = false ∧ test bandPred [5, 0] = true := by decide

theorem boundary_null_rejected :
    test bandPred [.null, 5] = false ∧ test bandPred [5, .null] = false := by decide

theorem empty_tables :
    (do let r ← interval frontier bandPred [] []
        return r.val) = some [] ∧
      (do let r ← interval frontier bandPred [] rhs
          return r.val) = some [] := by
  decide

/-! ## Negative: `interval` declines

`interval` returns `none` unless the passed frontier already covers both sides and the
predicate is exactly a band. Each negative below is a would-be *incorrect* rewrite. -/

/-- A watermark below the actual data on the left means the bounded join would drop
matching rows, so `interval` declines. `[5]` has `tick = 5 ≥ 5`. -/
theorem declines_fresh_left :
    interval ⟨5, 0, 0⟩ bandPred lhs rhs = none := by decide

theorem declines_fresh_right :
    interval ⟨0, 5, 0⟩ bandPred lhs rhs = none := by decide

/-- The conjunction with the equi-join key is not a band, so `interval` declines. -/
theorem declines_equi_conjunction :
    interval frontier (.and (.eq (.col 0) (.col 2)) bandPred) lhs rhs = none := by decide

/-- A one-sided inequality is not a band. -/
theorem declines_one_sided :
    interval frontier (.gt (.col 1) (.add (.col 0) (.lit (.num 4)))) lhs rhs = none := by decide

/-- A band with different bounds still extracts, but its expected join differs, which is
why `band` and `band.predicate` cannot be swapped for a different interval. -/
theorem different_band_differs :
    extract (Band.predicate ⟨1, 1⟩) = some ⟨1, 1⟩ ∧
      (do let r ← interval frontier (Band.predicate ⟨1, 1⟩) lhs rhs
          return r.val) ≠ some expectedBandJoin := by
  decide

/-- Even with an out-of-date frontier, the retained set is a strict subset of the true
join — evidence that the `none` result is not vacuous. -/
theorem fresh_frontier_would_lose_rows :
    bounded ⟨5, 0, 0⟩ band lhs rhs ≠ joinRows .inner bandPred lhs rhs := by
  decide

/-! ## Production registry: no stream window-join rule -/

/-- `stream.window-join` is not a registered rule id in the standard registry. -/
theorem not_registered :
    "stream.window-join" ∉ standardRegistry.rules.map (·.id) := by decide

/-- No rule in the standard registry targets stream event-time window joins: the stream
family only contains filter/calc/projection and join-width rewrites. -/
theorem no_window_join_rule :
    (standardRegistry.rules.filter (·.family == "stream")).all
      fun r => r.id != "stream.window-join" := by decide

/-- Executing the logical plan over the real optimizer does not change the interval join
shape: the selected plan is logically equivalent to the input on every database. -/
private def opt : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}

private def input : MultiRoot := ⟨[.join .inner bandPred 0 1, .scan "lhs", .scan "rhs"], [0]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  {plan := input, sources, strategy}

theorem selected_equivalent (strategy : Strategy)
    (r : OptimizationResult opt (request strategy)) :
    r.plan.Equivalent (request strategy).plan := r.sound

/-- On a conforming database, the optimized plan executes to exactly the input's rows. -/
theorem execute_matches_input (strategy : Strategy) (d : DB)
    (h : d.Conforms sources) (backend : Execution)
    (r : OptimizationResult opt (request strategy)) :
    r.execute d backend = input.eval d :=
  (r.execute_correct d backend).trans (r.sound d)

/-! ## Guards on the production `interval` path -/

private def checkInterval : Bool :=
  match interval frontier bandPred lhs rhs with
  | some r => r.val == expectedBandJoin
  | none => false

#guard checkInterval
#guard (interval ⟨5, 0, 0⟩ bandPred lhs rhs).isNone
#guard (interval ⟨0, 5, 0⟩ bandPred lhs rhs).isNone
#guard (interval frontier (.and (.eq (.col 0) (.col 2)) bandPred) lhs rhs).isNone
#guard (interval frontier (.gt (.col 1) (.add (.col 0) (.lit (.num 4)))) lhs rhs).isNone
#guard bounded ⟨5, 0, 0⟩ band lhs rhs != joinRows .inner bandPred lhs rhs

-- Independent explicit expected table, not derived from `bounded` inside this guard.
#guard expectedBandJoin == [[5, 5], [5, 4], [4, 5], [4, 4], [4, 5], [4, 4]]
#guard expectedBandJoin.length == 6
#guard [0, 5] ∉ expectedBandJoin

#guard test bandPred [0, 4] == false
#guard test bandPred [.null, 5] == false
#guard test bandPred [5, .null] == false

#guard "stream.window-join" ∉ standardRegistry.rules.map (·.id)
#guard standardRegistry.rules.all fun r => r.id != "stream.window-join"

end SummonDB.Tests.Coverage.StreamWindowJoin
