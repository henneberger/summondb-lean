import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `stream.interval-join-time-bound` — Bounded Event-Time Interval Join

-- GAP: `stream.interval-join-time-bound` and `FlinkPlan.intervalJoin` do not exist in
production. The id is absent from `DAG.standardRules`, `DAG.streamCandidateRules`
(`SummonDB/Rules/Stream/Registry.lean`) and `DAG.streamFamily` (which is only
`streamCandidateRules ++ [InequalityTopicRule, JoinWidthTopicRule, ConstantAntiTopicRule]`);
`search:FlinkPlan` / `search:intervalJoin` return no matches. No registered rule
consumes an `INTERVAL` predicate, so no logical rewrite applies.

The bounded event-time interval join that *is* implemented is a **physical, certified**
compile in `SummonDB.Stream.EventTime`, reached from `Stream.Maintenance.offer` on the
`.join .inner p i j` arm:

    if let some hit := m.event.frontier.bind (fun w => EventTime.interval w p (get i) (get j))

`EventTime.interval` recognizes the band predicate (`EventTime.extract`), refuses unless
the band predicate is syntactically identical to the requested one, and returns a bounded
join whose value is proved equal to the plain unbounded inner join
(`EventTime.bounded_eq`). Boundedness comes from `EventTime.retain`: rows that can no
longer contribute are expired once the row-count budget is exceeded.

This file is therefore an executable **contract test on that real primitive**, not on
the non-existent rule id: `EventTime.extract` (positive + near-miss negatives),
`EventTime.bounded_eq` / `EventTime.interval` (soundness), explicit hand-written
expected tables, NULL / duplicate / empty data, the row-count budget, and the
`Maintenance.offer` dispatch site.

No `Evidence` entry is emitted: the named topic id is not a registered rule and its
claimed `FlinkPlan.intervalJoin` target does not exist.
-/

namespace SummonDB.Tests.Coverage.StreamIntervalJoinTimeBound

open SummonDB.Stream

/-! ## The recognized band predicate -/

/-- The production recognizer's input shape: a strict band on the two time columns,
`l.ts + k < r.ts` and `r.ts + m > l.ts`, i.e. `k < r.ts - l.ts ≤ m` in row order. -/
def bandPred (k m : ℚ) : Pred :=
  .and (.gt (.add (.col 0) (.lit (.num k))) (.col 1))
       (.gt (.add (.col 1) (.lit (.num m))) (.col 0))

/-! ## Positives: the recognizer hits, and the compiled predicate is the original -/

theorem extract_hits : EventTime.extract (bandPred 0 10) = some ⟨0, 10⟩ := by decide

/-- Whenever the recognizer hits, the predicate it builds is *exactly* the input
predicate — this is the equality `EventTime.interval` demands before compiling. -/
theorem extracts_predicate : ∀ (k m : ℚ),
    (EventTime.extract (bandPred k m)).map EventTime.Band.predicate = some (bandPred k m) := by
  intro k m
  have h : EventTime.extract (bandPred k m) = some ⟨k, m⟩ := by
    simp [bandPred, EventTime.extract]
  rw [h]
  rfl

/-! ## Negatives (valid near misses): the recognizer refuses -/

/-- Reversed operand order: the band on `l.ts - r.ts` instead of `r.ts - l.ts`. -/
def reversedPred : Pred :=
  .and (.gt (.add (.col 1) (.lit (.num 0))) (.col 0))
       (.gt (.add (.col 0) (.lit (.num 10))) (.col 1))

/-- Only the lower bound is present (unbounded above): not a bounded band. -/
def oneSidedPred : Pred := .gt (.add (.col 0) (.lit (.num 0))) (.col 1)

/-- A band whose slack is a *column*, not a literal — no compile. -/
def columnSlackPred : Pred :=
  .and (.gt (.add (.col 0) (.col 2)) (.col 1))
       (.gt (.add (.col 1) (.lit (.num 10))) (.col 0))

/-- Conjuncts in the opposite order (the recognizer's pattern is ordered). -/
def flippedConjunctsPred : Pred :=
  .and (.gt (.add (.col 1) (.lit (.num 10))) (.col 0))
       (.gt (.add (.col 0) (.lit (.num 0))) (.col 1))

theorem extract_rejects :
    EventTime.extract reversedPred = none ∧
    EventTime.extract oneSidedPred = none ∧
    EventTime.extract columnSlackPred = none ∧
    EventTime.extract flippedConjunctsPred = none ∧
    EventTime.extract (.const true) = none ∧
    EventTime.extract (.unknown) = none := by
  decide

/-! ## The compiled band predicate: explicit expected truth tables -/

/-- A pair `(l.ts, r.ts)` is accepted by the compiled predicate exactly when it lies
in the band. `[l, r]` is the joined row shape the predicate evaluates on. -/
private def accepts (k m : ℚ) (l r : ℚ) : Bool :=
  test (EventTime.Band.predicate ⟨k, m⟩) [Cell.num l, Cell.num r]

-- Explicit expected table for the band `0 < r - l ≤ 10`.
#guard accepts 0 10 100 99 == false        -- below the band
#guard accepts 0 10 100 100 == false       -- 0: the lower edge is *strict* (`>`)
#guard accepts 0 10 100 101 == true        -- 1, just inside
#guard accepts 0 10 100 105 == true        -- 5, inside
#guard accepts 0 10 100 110 == true        -- 10, on the upper boundary (inclusive)
#guard accepts 0 10 100 111 == false       -- 11, just outside (near miss)
#guard accepts 0 10 100 120 == false       -- 20, far outside

-- NULL timestamps are never accepted (3-valued logic).
#guard test (EventTime.Band.predicate ⟨0, 10⟩) [Cell.num 100, Cell.null] == false
#guard test (EventTime.Band.predicate ⟨0, 10⟩) [Cell.null, Cell.num 100] == false

-- The empty band (`m = 0`) accepts nothing: the lower edge is strict and they coincide.
#guard (List.range 12).all (fun i => !accepts 0 0 100 (100 + (i : ℚ))) == true

-- The inverted band `10 < r - l ≤ 0` is unsatisfiable; the recognizer still accepts its
-- shape, so we pin the (empty) result explicitly.
#guard (List.range 22).all (fun i => !accepts 10 0 100 (100 + (i : ℚ))) == true

/-! ## Certified contract: the bounded join equals the unbounded inner join -/

/-- Single-column time tables: column 0 is the event time. -/
private def lTimes : Table := [[Cell.num 100], [Cell.num 100], [Cell.num 105]]
private def rTimes : Table := [[Cell.num 100], [Cell.num 110], [Cell.num 111], [Cell.num 90]]

/-- A frontier whose watermarks are at or below every input row time, so both inputs
are `EventTime.after` their respective watermark. -/
private def w : EventTime.Frontier := ⟨90, 90, 100⟩

/-- Explicit hand-computed band join of `lTimes` and `rTimes` under band `0 < r - l ≤ 10`:
the accepted pairs `(l.ts, r.ts)` are `(100,110)` twice (duplicate left time) and
`(105,110)`. Column order is `l ++ r`. -/
private def expectedBandJoin : Table :=
  [[Cell.num 100, Cell.num 110], [Cell.num 100, Cell.num 110], [Cell.num 105, Cell.num 110]]

private theorem lTimes_ready : lTimes.all (EventTime.after 90) = true := by decide
private theorem rTimes_ready : rTimes.all (EventTime.after 90) = true := by decide

/-- The contract: a hit on the recognizer, plus watermark-ready inputs, yields a
*certified* bounded join equal to the plain unbounded inner join. -/
theorem interval_sound :
    EventTime.extract (bandPred 0 10) = some ⟨0, 10⟩ ∧
    (∀ (l r : Table), l.all (EventTime.after 90) = true →
       r.all (EventTime.after 90) = true →
       (EventTime.interval w (bandPred 0 10) l r).map Subtype.val =
         some (joinRows .inner (bandPred 0 10) l r)) ∧
    (∀ (l r : Table), l.all (EventTime.after 90) = true →
       r.all (EventTime.after 90) = true →
       EventTime.bounded w ⟨0, 10⟩ l r = joinRows .inner (bandPred 0 10) l r) ∧
    EventTime.extract reversedPred = none := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro l r hl hr
    have hb : (⟨0, 10⟩ : EventTime.Band).predicate = bandPred 0 10 := rfl
    simp only [EventTime.interval, EventTime.extract, hb, hl, hr, Bool.and_self, and_self,
      ↓reduceDIte, Option.bind_some, Option.map_some, Subtype.val]
    exact congrArg some (EventTime.bounded_eq w ⟨0, 10⟩ l r hl hr)
  · intro l r hl hr
    exact EventTime.bounded_eq w ⟨0, 10⟩ l r hl hr

/-! ## Independent regression: explicit expected tables -/

theorem regression :
    -- the recognizer hits this shape and builds the identical predicate
    (EventTime.extract (bandPred 0 10)).map EventTime.Band.predicate = some (bandPred 0 10) ∧
    -- boundary / near-miss truth table
    test (EventTime.Band.predicate ⟨0, 10⟩) [Cell.num 100, Cell.num 110] = true ∧
    test (EventTime.Band.predicate ⟨0, 10⟩) [Cell.num 100, Cell.num 111] = false ∧
    test (EventTime.Band.predicate ⟨0, 10⟩) [Cell.num 100, Cell.num 100] = false ∧
    -- the certified interval compile agrees with the hand-written table …
    (EventTime.interval w (bandPred 0 10) lTimes rTimes).map Subtype.val =
      some expectedBandJoin ∧
    -- … and the bounded join equals it, as does the plain inner join
    EventTime.bounded w ⟨0, 10⟩ lTimes rTimes = expectedBandJoin ∧
    joinRows .inner (bandPred 0 10) lTimes rTimes = expectedBandJoin := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · have hb : (⟨0, 10⟩ : EventTime.Band).predicate = bandPred 0 10 := rfl
    simp only [EventTime.interval, EventTime.extract, hb, lTimes_ready, rTimes_ready,
      Bool.and_self, and_self, ↓reduceDIte, Option.bind_some, Option.map_some]
    rw [EventTime.bounded_eq w ⟨0, 10⟩ lTimes rTimes lTimes_ready rTimes_ready]
    rfl
  · rw [EventTime.bounded_eq w ⟨0, 10⟩ lTimes rTimes lTimes_ready rTimes_ready]
    decide

/-! ## Row-count budget and watermark expiration -/

theorem budget_and_expiration :
    -- a budget of 0 disables filtering, so the bounded join is the plain inner join
    EventTime.bounded ⟨90, 90, 0⟩ ⟨0, 10⟩ lTimes rTimes =
      joinRows .inner (bandPred 0 10) lTimes rTimes ∧
    -- a budget at least as large as the inputs retains every row
    EventTime.bounded ⟨90, 90, 100⟩ ⟨0, 10⟩ lTimes rTimes =
      joinRows .inner (bandPred 0 10) lTimes rTimes ∧
    -- `retain` keeps a row at or above the watermark once over budget, drops older ones
    EventTime.retain 4 0 90 0 [Cell.num 90] = true ∧
    EventTime.retain 4 0 90 0 [Cell.num 89] = false ∧
    -- strictly inside the slack window is retained (slack = band edge, here 10)
    EventTime.retain 4 0 90 10 [Cell.num 82] = true ∧
    EventTime.retain 4 0 90 10 [Cell.num 79] = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Empty data, one-sided empty, duplicates -/

theorem empty_and_duplicates :
    -- empty inputs: the certified compile yields the empty table
    (EventTime.interval w (bandPred 0 10) [] []).map Subtype.val = some [] ∧
    -- one-sided empty: still empty, and never an error
    (EventTime.interval w (bandPred 0 10) lTimes []).map Subtype.val = some [] ∧
    (EventTime.interval w (bandPred 0 10) [] rTimes).map Subtype.val = some [] ∧
    -- duplicate left rows are preserved verbatim (bag semantics, no dedup)
    (joinRows .inner (bandPred 0 10) lTimes rTimes).length = 3 ∧
    -- the join carried no padding, so each row is exactly two cells wide
    (joinRows .inner (bandPred 0 10) lTimes rTimes).all (fun r => r.length = 2) = true := by
  decide

/-! ## The plan a stream interval join sits in: roots, order and duplicates -/

private def sources : Schemas := fun _ => some [.number, .number]

private def input : DAG.MultiRoot :=
  ⟨[.join .inner (bandPred 0 10) 0 1, .scan "person", .scan "auction"], [0, 2, 0]⟩

theorem input_validates :
    input.validate sources = some [[.number, .number, .number, .number],
      [.number, .number], [.number, .number, .number, .number]] := by
  decide

/-- The same join under both roots, preserving root order and the duplicate `0`. -/
private def bothRoots : DAG.MultiRoot :=
  ⟨[.join .inner (bandPred 0 10) 0 1, .scan "person", .scan "auction"], [0, 0]⟩

theorem roots_preserved :
    bothRoots.roots = [0, 0] ∧
    bothRoots.validate sources = some [[.number, .number, .number, .number],
      [.number, .number, .number, .number]] ∧
    -- a shared consumer: the joined graph is the same node in both roots
    (bothRoots.roots.getD 0 1) = 0 ∧ (bothRoots.roots.getD 1 1) = 0 := by
  decide

/-! ## The production dispatch site -/

/-- `Stream.Maintenance` carries the event-time `Config` whose `frontier` gates the
interval compile on the `.join .inner` arm of `offer`. -/
theorem frontier_structure :
    ({} : EventTime.Config).frontier = none ∧
    (({ frontier := some w } : EventTime.Config)).frontier = some w ∧
    -- a Frontier's default row-count budget is 0, i.e. no budget-driven expiry
    (EventTime.Frontier.mk 90 90).budget = 0 := by
  decide

end SummonDB.Tests.Coverage.StreamIntervalJoinTimeBound
