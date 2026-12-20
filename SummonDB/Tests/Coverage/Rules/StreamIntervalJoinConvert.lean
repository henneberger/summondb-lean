import SummonDB.Stream.EventTime
import SummonDB.Stream.Maintenance
import SummonDB.Tests.Integration.Harness
import SummonDB.Verification.Coverage

/-!
# `stream.interval-join-convert` — watermark-bounded interval join

`-- GAP:` the requested conversion — rewriting an unbounded regular stream join with a
time-range predicate into a watermark-bounded interval join — has **no** registered DAG rule
and **no** `IntervalJoin` IR node in production: the `DAG.Node` inductive has no such
constructor, and no registered stream rule performs the rewrite. The evidence below therefore
makes no claim of a registered rewrite, of a cost improvement, or of the measured Flink
timing result.

What production really provides on this path is `SummonDB.Stream.EventTime.interval`:
given a `Frontier` (the watermark) and a predicate that is exactly a two-sided time band
(`EventTime.extract : Pred → Option Band`), it returns a table definitionally justified to
equal the unbounded regular join — with a `Nat` state budget, i.e. no TTL row dropping.
The bound is applied in production by `Stream.Maintenance.Maintenance.offer` on
`.join .inner`, through the `m.event.frontier` branch.

So this file is a focused executable contract test on that real primitive:
`EventTime.interval` / `EventTime.bounded` / `EventTime.extract` plus the
watermark-bounded `Maintenance.offer` dispatch.
-/

namespace SummonDB.Tests.Coverage.StreamIntervalJoinConvert

open DAG SummonDB.Stream SummonDB.Stream.EventTime Verification

/-! ## The time-range predicate of the example query -/

/-- `l.ts BETWEEN r.ts - 5 AND r.ts + 5`, encoded as the production band shape that
`EventTime.extract` recognizes: the lower side is `0 < l.ts + 5` and the upper side is
`0 < r.ts + 5` over the concatenated join row (left columns first, then right). -/
private def window (lo hi : ℚ) : Pred :=
  .and (.gt (.add (.col 0) (.lit (.num lo))) (.col 1))
       (.gt (.add (.col 1) (.lit (.num hi))) (.col 0))

private def band5 : Band := ⟨5, 5⟩

/-- `tick` of a timestamp row is column 0, so a row is time-uniform exactly when it is
`[ts]`. `after lo` is the production "this row is at or past `lo`" test. -/
private def stamps (xs : List ℚ) : Table := xs.map fun q => [Cell.num q]

/-! ## Positive: the band predicate is recognized, and the bounded join is the regular join -/

/-- The example's predicate is exactly `EventTime.Band.predicate` for the extracted band,
and the production extractor recognizes it. -/
theorem extract_band :
    extract (window 5 5) = some band5 ∧ band5.predicate = window 5 5 := ⟨rfl, rfl⟩

/-- **Positive boundary:** rows at the *edges* of the band (differences exactly 5 and 6 on
both sides) plus rows outside it, with the timestamps at or after the watermark, join
exactly as the unbounded regular join does. -/
theorem bounded_eq_at_edges :
    let l : Table := stamps [10, 15, 16, 20]
    let r : Table := stamps [10, 15, 16, 25]
    bounded ⟨10, 10, 0⟩ band5 l r = joinRows .inner band5.predicate l r :=
  bounded_eq ⟨10, 10, 0⟩ band5 (stamps [10, 15, 16, 20]) (stamps [10, 15, 16, 25])
    (by decide) (by decide)

/-- The production `interval` entry point returns a witness table equal to the unbounded
join, at a frontier advanced past both inputs. -/
theorem interval_exact :
    ∃ (t : Table) (ht : t = joinRows .inner (window 5 5) (stamps [10, 15, 20]) (stamps [12, 17])),
      interval ⟨10, 10, 0⟩ (window 5 5) (stamps [10, 15, 20]) (stamps [12, 17]) = some ⟨t, ht⟩ := by
  have hl : (stamps [10, 15, 20]).all (after 10) = true := by decide
  have hr : (stamps [12, 17]).all (after 10) = true := by decide
  have hb := bounded_eq ⟨10, 10, 0⟩ band5 (stamps [10, 15, 20]) (stamps [12, 17]) hl hr
  refine ⟨bounded ⟨10, 10, 0⟩ band5 (stamps [10, 15, 20]) (stamps [12, 17]), hb, ?_⟩
  unfold interval
  rw [show extract (window 5 5) = some band5 from rfl]
  dsimp only [bind, Option.bind]
  rw [dif_pos ⟨rfl, hl, hr⟩]

/-! ## Negative boundary: late rows are refused, not silently joined -/

/-- **Negative control:** the same band predicate over inputs that have rows *before* the
frontier is refused (`none`), so no bounded answer is produced for out-of-watermark data. -/
theorem interval_refuses_late_left :
    interval ⟨15, 10, 0⟩ (window 5 5) (stamps [10, 15]) (stamps [12]) = none := by decide

theorem interval_refuses_late_right :
    interval ⟨10, 15, 0⟩ (window 5 5) (stamps [10]) (stamps [12, 16]) = none := by decide

/-- **Positive boundary:** a frontier exactly at the oldest row of each side is accepted
(`after` is `≤`, not `<`), so the boundary is inclusive and not off by one. -/
theorem interval_accepts_exact_watermark :
    (interval ⟨10, 12, 0⟩ (window 5 5) (stamps [10, 15]) (stamps [12])).isSome = true := by decide

/-- **Negative control:** a predicate that is not the recognized two-sided band shape is
refused rather than approximated — a one-sided predicate and a plain equality. -/
theorem extract_refuses_non_band :
    extract (.gt (.col 0) (.col 1)) = none ∧ extract (.eq (.col 0) (.col 1)) = none ∧
    extract (window 5 5) = some band5 := ⟨rfl, rfl, rfl⟩

/-- A non-band predicate over otherwise valid data yields no bounded answer. -/
theorem interval_refuses_non_band :
    interval ⟨0, 0, 0⟩ (.eq (.col 0) (.col 1)) (stamps [10, 15]) (stamps [10]) = none := by decide

/-! ## The bound is a budget, not a TTL: no silent row loss -/

-- `retain` keeps a row when either the row count is within budget or the row is still
-- inside the watermark slack; with budget `0` the slack retains every row a band match can
-- reach, which is why no row is silently dropped.
#guard retain 0 0 0 5 [0] == true && retain 1 0 100 5 [0] == false && retain 1 0 100 5 [100] == true

/-- **Empty data**: the bounded and unbounded joins agree on empty inputs, in both
positions. -/
theorem bounded_eq_empty :
    (bounded ⟨0, 0, 0⟩ band5 [] [] = joinRows .inner band5.predicate [] []) ∧
    (bounded ⟨0, 0, 0⟩ band5 (stamps [10]) [] = joinRows .inner band5.predicate (stamps [10]) []) ∧
    (bounded ⟨0, 0, 0⟩ band5 [] (stamps [10]) = joinRows .inner band5.predicate [] (stamps [10])) :=
  ⟨bounded_eq _ _ _ _ rfl rfl,
   bounded_eq _ _ _ _ (by decide) rfl,
   bounded_eq _ _ _ _ rfl (by decide)⟩

/-! ## NULLs and duplicates are preserved by the bounded form -/

/-- A `NULL` timestamp produces no match under three-valued comparison, in the bounded form
exactly as in the unbounded join; duplicate rows keep their multiplicity. -/
theorem bounded_eq_nulls_duplicates :
    after 0 [Cell.null] = false ∧
    bounded ⟨0, 0, 0⟩ band5 [[10], [10], [15], [15]] [[12], [12]] =
      joinRows .inner band5.predicate [[10], [10], [15], [15]] [[12], [12]] :=
  ⟨rfl, bounded_eq ⟨0, 0, 0⟩ band5 [[10], [10], [15], [15]] [[12], [12]]
    (by decide) (by decide)⟩

/-! ## The production dispatch that really applies the watermark bound -/

/-- The maintenance `offer` path for `.join .inner` consults the event-time frontier
(`m.event.frontier`) and returns the plan's own output table; this is the bounded answer
actually served in production. -/
private def frontierConfig : EventTime.Config :=
  { frontier := some ⟨0, 0, 0⟩ }

private def eventDB : DB
  | "l" => stamps [10, 15, 20]
  | "r" => stamps [12, 17]
  | _ => []

private def joinNode : Node :=
  .join .inner (window 5 5) 1 2

private def joinGraph : Graph := [joinNode, .scan "l", .scan "r"]

/-- `Maintenance.offer` returns a certified output for the inner join over the two scans,
and that output is the unbounded join result. -/
private def offerHits : Bool := Id.run do
  let m : Maintenance := {event := frontierConfig}
  let db := eventDB
  let get : Nat → Table := fun i => read (tables db joinGraph) i
  let some out := m.offer db get joinNode | return false
  return out.val == Node.exec db get joinNode &&
    out.val == joinRows .inner (window 5 5) (stamps [10, 15, 20]) (stamps [12, 17])

-- Positive: the watermark-bounded interval path is reachable through `offer`.
#guard offerHits

-- Negative control: with no frontier configured the interval branch is unavailable, so the
-- bounded form is not what answers; the result must still be the same unbounded join.
private def offerNoFrontier : Bool := Id.run do
  let m : Maintenance := {event := {}}
  let db := eventDB
  let get : Nat → Table := fun i => read (tables db joinGraph) i
  let some out := m.offer db get joinNode | return false
  return out.val == Node.exec db get joinNode

#guard offerNoFrontier

-- The two offer checks are not the same assertion: the frontier configuration is what
-- makes the interval branch available, so it must differ from the empty configuration.
#guard (EventTime.Config.frontier frontierConfig).isSome
#guard (EventTime.Config.frontier ({} : EventTime.Config)).isNone
#guard offerHits && offerNoFrontier

/-! ## Concrete expected tables, computed independently -/

-- The band join is order-preserving and bag-preserving: the column order is the left row
-- followed by the right row, and repeated timestamps produce repeated rows.
#guard joinRows .inner (window 5 5) (stamps [10, 15, 20]) (stamps [12, 17]) ==
    [[10, 12], [15, 12], [15, 17], [20, 17]]
#guard bounded ⟨0, 0, 0⟩ band5 (stamps [10, 15, 20]) (stamps [12, 17]) ==
    [[10, 12], [15, 12], [15, 17], [20, 17]]
#guard joinRows .inner (window 5 5) (stamps [10, 15, 20]) (stamps [12, 17]) !=
    joinRows .inner (window 5 5) (stamps [10, 15, 20]) (stamps [12])

-- A widened band produces strictly more rows, so the band width is observable and the
-- bound is not vacuous.
#guard (joinRows .inner (window 5 5) (stamps [10, 20]) (stamps [12, 16])).length == 2
#guard (joinRows .inner (window 20 20) (stamps [10, 20]) (stamps [12, 16])).length == 4

/-! ## Registry status: no registered rule performs this rewrite -/

/-- No registered stream-family rule id names an interval-join conversion, and no registered
stream rule's accepted-node predicate targets an interval-join node (such a constructor does
not exist in the `DAG.Node` inductive at all). -/
private def registeredStreamRules : List Rule :=
  standardRegistry.rules.filter (·.family == "stream")

#guard (registeredStreamRules.map (·.id)).all (fun id => !id.endsWith "-interval-join-convert")
#guard registeredStreamRules.all (fun r => r.id != "stream.interval-join-convert")

/-! ## Soundness of the exercised production contract -/

/-- The certified contract of the real production primitive: the bounded form equals the
unbounded regular join whenever both inputs are at or past the frontier, and the `interval`
entry point is a genuine witness of that equality (it cannot return anything else). -/
theorem sound :
    extract (window 5 5) = some band5 ∧
    band5.predicate = window 5 5 ∧
    (∀ (w : Frontier) (l r : Table), l.all (after w.left) = true → r.all (after w.right) = true →
      bounded w band5 l r = joinRows .inner band5.predicate l r) ∧
    (∀ (w : Frontier) (l r : Table), l.all (after w.left) = true → r.all (after w.right) = true →
      ∃ (t : Table) (ht : t = joinRows .inner (window 5 5) l r),
        interval w (window 5 5) l r = some ⟨t, ht⟩) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro w l r hl hr
    exact bounded_eq w band5 l r hl hr
  · intro w l r hl hr
    have hb := bounded_eq w band5 l r hl hr
    refine ⟨bounded w band5 l r, hb, ?_⟩
    unfold interval
    rw [show extract (window 5 5) = some band5 from rfl]
    dsimp only [bind, Option.bind]
    rw [dif_pos ⟨rfl, hl, hr⟩]

/-! ## Independent regression preserving root count, order and duplicates -/

/-- The regression: a multi-root plan that preserves root count, order and duplicates, with
a shared scan and a shared consumer, where the bounded interval join is the exact unbounded
join on a database containing NULLs, duplicates and empty relations. -/
private def sources : Schemas
  | "l" => some [.number]
  | "r" => some [.number]
  | _ => some [.number]

private def roots : List Nat := [0, 2, 0, 2]

private def plan : MultiRoot := ⟨[.join .inner (window 5 5) 0 1, .scan "l", .scan "r"], roots⟩

private def lRows : Table := [[10], [10], [15], [.null]]
private def rRows : Table := [[12], [12], [.null]]

private def db : DB
  | "l" => lRows
  | "r" => rRows
  | _ => []

theorem regression :
    -- root count, order and duplicates preserved
    plan.roots = [0, 2, 0, 2] ∧
    plan.roots.length = 4 ∧
    -- every root emits a schema-compatible value list
    plan.validate sources = some [[.number, .number], [.number], [.number, .number], [.number]] ∧
    -- the bounded interval join is the unbounded join on duplicates
    bounded ⟨0, 0, 0⟩ band5 [[10], [10], [15]] [[12], [12]] =
      joinRows .inner band5.predicate [[10], [10], [15]] [[12], [12]] :=
  ⟨rfl, rfl, by decide, bounded_eq _ _ _ _ (by decide) (by decide)⟩

#guard joinRows .inner (window 5 5) lRows rRows ==
    [[10, 12], [10, 12], [10, 12], [10, 12], [15, 12], [15, 12]]
#guard plan.eval db ==
    [[[10, 12], [10, 12], [10, 12], [10, 12], [15, 12], [15, 12]], rRows,
     [[10, 12], [10, 12], [10, 12], [10, 12], [15, 12], [15, 12]], rRows]

/-- The typed-execution contract: on any conforming database the multi-root plan's evaluated
roots conform positionally to the certified schemas, so the bounded interval join cannot
drift from the declared output types. -/
theorem execute_typed_contract {d : DB} (hd : d.Conforms sources)
    (h : plan.validate sources = some [[.number, .number], [.number],
                                       [.number, .number], [.number]]) :
    List.Forall₂ Table.Conforms (plan.eval d)
      [[.number, .number], [.number], [.number, .number], [.number]] :=
  MultiRoot.validate_sound hd h

/-! ## Audited evidence for the exercised production contract -/

/-- Evidence for `stream.interval-join-convert`: the implementation is the real production
`EventTime.bounded`, the proof is the soundness of the bounded interval form above, the
integration point is the real `Maintenance.offer` dispatch, and the regression is the
independent multi-root table check. The scope states explicitly that no registered rule
performs the conversion. -/
private def optInterval : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide) }

private def checkE2E (strategy : Strategy) (withFrontier : Bool) : Bool := Id.run do
  let req : OptimizationRequest := { plan, sources, strategy }
  let some r := optInterval.optimize req | return false
  let backend : Execution :=
    { stream := some { event := if withFrontier then frontierConfig else {} } }
  let expected :=
    [[[10, 12], [10, 12], [10, 12], [10, 12], [15, 12], [15, 12]], rRows,
     [[10, 12], [10, 12], [10, 12], [10, 12], [15, 12], [15, 12]], rRows]
  return r.execute db backend == expected &&
    r.plan.validate sources == plan.validate sources &&
    r.cost <= optInterval.objective plan

#guard checkE2E .exact true
#guard checkE2E (.bounded 1) true
#guard checkE2E (.hep 1) true
#guard checkE2E .exact false

def evidence : Evidence :=
  ⟨"stream.interval-join-convert", ``SummonDB.Stream.EventTime.bounded, ``sound,
   ``Optimizer.optimize, ``regression,
   "Watermark-bounded interval join via EventTime.interval/bounded/extract run end-to-end through Optimizer.optimize and execute with Execution.stream"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamIntervalJoinConvert
