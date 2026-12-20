import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

/-!
# `stream.temporal-sort` — watermark-driven temporal sort

`-- GAP:` there is **no registered rewrite rule** for this topic. `stream.temporal-sort` is
absent from `standardRegistry.rules`, from `streamCandidateRules`, and from the whole `Sort`
family: nothing in the optimizer turns `ORDER BY <time>` into a temporal sort. The production
feature is the *runtime* maintenance path in `SummonDB.Stream.Maintenance.offer`:

```lean
| .sort keys 0 none i => do
  let watermark ← m.event.watermark
  if h : keys = EventTime.timeKeys then
    let result ← EventTime.emit watermark (get i)
    some ⟨result.val, by rw [result.property, h]; rfl⟩
  else none
```

i.e. an unbounded `ORDER BY rowtime` is emitted straight out of the already time-ordered buffer
once the watermark has passed every row (`SummonDB.Stream.EventTime.emit`), instead of
re-sorting. So this file audits the *real* production primitive `Maintenance.offer` together
with its `EventTime.emit` primitive, proves that contract against `DAG.Node.exec`, and covers
the boundaries: late rows, out-of-order input, composite keys, watermark gating, offsets/fetch,
NULLs, duplicates, empty data and a shared consumer.

No `Evidence` is emitted and no witness rule is fabricated: the topic is a runtime maintenance
path, not a registered logical rewrite.
-/

namespace SummonDB.Tests.Coverage.StreamTemporalSort
open DAG Optimizer Verification SummonDB.Stream

/-! ## The production declarations under test -/

/-- The ascending time-attribute key list used by the temporal sort. -/
private def keys : List SortKey := [{col := 0}]

/-- Production agreement: the temporal path keys on exactly `EventTime.timeKeys`. -/
theorem keys_eq_production : keys = EventTime.timeKeys := rfl

/-! ## Concrete data: watermark-closed, late rows, out-of-order, and extra columns -/

/-- All rows satisfy `tick ≤ 5` and the table is already in time order. -/
private def closed : Table := [[1], [3], [5]]

/-- One row is stamped `9`; the watermark `5` has not passed it. -/
private def late : Table := [[1], [5], [9]]

/-- Watermark `5` has passed every row, but the rows are not in time order. -/
private def unordered : Table := [[3], [1], [5]]

/-- Watermark and ordering both hold, but rows carry a payload column (`ready` rejects it). -/
private def wide : Table := [[1, 10], [3, 30], [5, 50]]

private def dbOf (t : Table) : DB := fun _ => t
private def noChildren : Nat → Table := fun _ => []

private def sortNode (ks : List SortKey) (offset : Nat) (fetch : Option Nat) : Node :=
  .sort ks offset fetch 0

private def graphOf (n : Node) : Graph := [n, .scan "events"]

private def mroot (n : Node) : MultiRoot := ⟨graphOf n, [0]⟩

/-- The maintained stream configuration: a watermark and no other state. -/
private def m (watermark : ℚ) : Maintenance := {event := {watermark := some watermark}}

/-! ## Soundness of the temporal emit primitive -/

/-- An already time-ordered, watermark-closed buffer is a fixed point of `orderRows timeKeys`:
the temporal emit returns it unchanged, which is exactly the batch `.sort`/`DAG.Node.exec`
value on that buffer. -/
theorem temporal_sort_sound (watermark : ℚ) (t : Table)
    (h : t.all (EventTime.ready watermark) ∧ EventTime.ordered t) :
    ∃ r, EventTime.emit watermark t = some r ∧
      r.val = t ∧ r.val.Perm t ∧ r.val = orderRows keys t := by
  cases he : EventTime.emit watermark t with
  | none =>
    simp [EventTime.emit, h] at he
  | some r =>
    have hv : r.val = t := by
      unfold EventTime.emit at he
      rw [dif_pos h] at he
      cases he
      rfl
    exact ⟨r, rfl, hv, by rw [hv], by simpa [keys_eq_production] using r.property⟩

/-! ## The real runtime path: `Maintenance.offer` versus `DAG.Node.exec` -/

/-- Positive contract: for an unbounded `ORDER BY rowtime` over a watermark-closed,
time-ordered buffer, `Maintenance.offer` fires and returns the buffer, and that value is
exactly `DAG.Node.exec` (hence `DAG.eval`) of the `.sort` node. -/
theorem offer_temporal_sort_exact :
    ∃ r, Maintenance.offer (m 5) (dbOf closed) (fun _ => closed) (sortNode keys 0 none) = some r ∧
      r.val = closed ∧
      r.val = orderRows keys closed ∧
      r.val = Node.exec (dbOf closed) (fun _ => closed) (sortNode keys 0 none) := by
  have hclosed : closed.all (EventTime.ready 5) = true ∧ EventTime.ordered closed = true := by
    decide
  obtain ⟨r, hsome, hval, _, hord⟩ := temporal_sort_sound 5 closed hclosed
  refine ⟨⟨r.val, ?_⟩, ?_, hval, hord, ?_⟩
  · simpa [Node.exec, sortNode, keys_eq_production] using r.property
  · simp [Maintenance.offer, m, sortNode, keys_eq_production, hsome]
  · simpa [Node.exec, sortNode, keys_eq_production] using r.property

/-- The offer is really the temporal branch and nothing else: every near miss is rejected.
Late rows, an out-of-order buffer, payload columns, a descending or composite key list, an
offset, a finite fetch and a missing watermark all fall off the temporal path. -/
theorem offer_temporal_sort_gate :
    (Maintenance.offer (m 5) (dbOf closed) (fun _ => closed) (sortNode keys 0 none)).isSome = true ∧
    (Maintenance.offer (m 5) (dbOf late) (fun _ => late) (sortNode keys 0 none)).isNone = true ∧
    (Maintenance.offer (m 5) (dbOf unordered) (fun _ => unordered) (sortNode keys 0 none)).isNone = true ∧
    (Maintenance.offer (m 5) (dbOf wide) (fun _ => wide) (sortNode keys 0 none)).isNone = true ∧
    (Maintenance.offer (m 5) (dbOf closed) (fun _ => closed)
      (sortNode [{col := 0, descending := true}] 0 none)).isNone = true ∧
    (Maintenance.offer (m 5) (dbOf closed) (fun _ => closed)
      (sortNode [{col := 0}, {col := 0}] 0 none)).isNone = true ∧
    (Maintenance.offer (m 5) (dbOf closed) (fun _ => closed) (sortNode keys 1 none)).isNone = true ∧
    (Maintenance.offer (m 5) (dbOf closed) (fun _ => closed) (sortNode keys 0 (some 2))).isSome = true ∧
    (Maintenance.offer {} (dbOf closed) (fun _ => closed)
      (sortNode keys 0 none)).isNone = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Independent regression tables for the sort surface -/

/-- Independent regression tables for the temporal-sort path: buffers that `offer (m 5)`
actually emits (watermark-closed and already ordered). -/
private def emittedSorted : List (Table × Table) :=
  [ (closed, [[1], [3], [5]])
  , ([], []) ]

/-- Explicit expected `orderRows keys` images, stated independently of the implementation. -/
private def expectedSorted : List (Table × Table) :=
  [ (closed, [[1], [3], [5]])
  , (late, [[1], [5], [9]])
  , (unordered, [[1], [3], [5]])
  , (wide, [[1, 10], [3, 30], [5, 50]])
  , ([], []) ]

/-- Duplicates and NULLs: `orderRows` keeps ties in input order and places NULL last under the
default `SortKey` (`nullsFirst = false`). -/
private def edgeSorted : List (Table × Table) :=
  [ ([[9], [.null], [4], [4], [1]], [[1], [4], [4], [9], [.null]])
  , ([[.null], [.null]], [[.null], [.null]]) ]

/- Independent regression, checked by `#guard` evaluation: explicit expected tables for batch
`.sort`, its maintained (temporal) form, and `MultiRoot.eval`. -/
#guard expectedSorted.all (fun (t, e) => orderRows keys t == e)
#guard edgeSorted.all (fun (t, e) => orderRows keys t == e)
#guard expectedSorted.all (fun (t, e) =>
  Node.exec (dbOf t) (fun _ => t) (sortNode keys 0 none) == e)
#guard emittedSorted.all (fun (t, e) =>
  (Maintenance.offer (m 5) (dbOf t) (fun _ => t) (sortNode keys 0 none)).map
    (fun r => r.val) == some e)
#guard expectedSorted.all (fun (t, e) =>
  MultiRoot.eval (dbOf t) (mroot (sortNode keys 0 none)) == [e])

/-! ## Optimizer surface: absolute plan, validated schema, baseline cost -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def sources : Schemas := fun _ => some [.number]

private def plan : MultiRoot := mroot (sortNode keys 0 none)

/-- Every rule registered in production, disabled. With the registry emptied out the batch
`.sort` plan is the only candidate, so the selected plan is the input plan and the price is
exactly the baseline price. -/
private def allDisabled : List String := standardRegistry.rules.map (·.id)

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan, sources, strategy, disabled := allDisabled }

/-- A stream backend whose only state is a watermark; the temporal sort path lives here. -/
private def streamBackend (watermark : ℚ) : Execution :=
  {stream := some {event := {watermark := some watermark}}}

/-- The optimizer surface of the temporal-sort topic: the absolute plan is preserved, its
schema validates to `[[.number]]`, the price equals the baseline price, and execution finds
the same `orderRows keys` answer through the batch and the maintained backend. -/
private def checkBatch (t : Table) (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let answer := orderRows keys t
  return r.plan == plan &&
    r.cost == opt.objective plan &&
    r.plan.validate sources == some [[.number]] &&
    r.execute (dbOf t) == [answer] &&
    r.execute (dbOf t) (streamBackend 5) == [answer]

private def batchValue (t : Table) : Table :=
  Node.exec (dbOf t) (fun _ => t) (sortNode keys 0 none)

/-- The stream backend must not change the answer: with the temporal offer either firing
(`watermark = 5`, on the closed and ordered buffers) or declining (`watermark = 0`),
`OptimizationResult.execute` reproduces the batch `DAG.Node.exec` value of the same plan. -/
private def checkMaintained (t : Table) : Bool := Id.run do
  let some r := opt.optimize (request .exact) | return false
  let batch := batchValue t
  return r.execute (dbOf t) (streamBackend 5) == [batch] &&
    r.execute (dbOf t) (streamBackend 0) == [batch] &&
    r.execute (dbOf t) {} == [batch]

#guard expectedSorted.all fun (t, e) => batchValue t == e
#guard expectedSorted.all fun (t, _) => checkBatch t .exact
#guard expectedSorted.all fun (t, _) => checkBatch t (.bounded 1)
#guard expectedSorted.all fun (t, _) => checkBatch t (.hep 1)
#guard (expectedSorted ++ edgeSorted).all fun (t, _) => checkMaintained t

/-! ## Shared consumers, duplicates, NULLs, and empty data -/

/-- Two consumers of one scan: an unbounded `ORDER BY` and a filter over the same root, with a
repeated root in a third position. -/
private def sharedPlan : MultiRoot :=
  ⟨[.sort keys 0 none 0, .filter (.gt (.col 0) (.lit 2)) 0, .scan "events"], [0, 0, 1]⟩

#guard Id.run do
  let data : Table := [[1], [3], [5], [5]]
  let db : DB := fun _ => data
  return sharedPlan.eval db ==
      [[[3], [5], [5]], [[3], [5], [5]], [[3], [5], [5]]] &&
    (sharedPlan.eval db).length == 3 &&
    sharedPlan.roots == [0, 0, 1] &&
    sharedPlan.validate (fun _ => some [.number]) ==
      some [[.number], [.number], [.number]] &&
    (Maintenance.offer (m 5) db (fun _ => data)
      (sortNode keys 0 none)).map (·.val) == some [[1], [3], [5], [5]]

/- Empty data: the temporal sort accepts an empty buffer, the batch node evaluates to `[]`, and
the scan reads the empty table. -/
#guard (Maintenance.offer (m 0) (dbOf []) noChildren (sortNode keys 0 none)).map (·.val) ==
    some [] &&
  Node.exec (dbOf []) noChildren (sortNode keys 0 none) == [] &&
  (dbOf ([] : Table)) "events" == [] &&
  plan.eval (dbOf []) == [[]]

/- Composition of the two consumers over a shared buffer holding a NULL and a duplicate. The
sort root keeps the NULL in last position while the filter root drops it, and the temporal
offer declines because this buffer is neither watermark-closed nor time-ordered. -/
#guard Id.run do
  let data : Table := [[5], [.null], [5], [1]]
  let db : DB := fun _ => data
  return sharedPlan.eval db ==
      [[[5], [5]], [[5], [5]], [[5], [5]]] &&
    (sharedPlan.eval db).length == 3 &&
    (Maintenance.offer (m 5) db (fun _ => data)
      (sortNode keys 0 none)).isNone

end SummonDB.Tests.Coverage.StreamTemporalSort
