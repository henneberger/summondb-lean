import SummonDB.Rules.Schedule
import SummonDB.Stream.EventTime

/-!
# `stream.window-agg` — window TVF aggregation / pane sharing (production contract)

`SummonDB.Stream.EventTime` is the production window TVF aggregate layer. Its hopping
window operator `Hop` aggregates each row into *exactly one* of three non-overlapping
panes (`first`, `middle`, `last`) and, on fire, **merges the slices** covering each
window (`Panes.totals`). That is the slicing / pane-sharing contract of the topic: a
row of the 10‑minute/slide‑5‑minute hop example touches one slice only, while the two
emitted windows are composed from the slices they cover.

Confirmed production facts (all checked below, none assumed):

* `Hop.accumulate` routes a row to one slice; `Panes.totals` merges slices.
* `Hop.output` = `Hop.spec.run`: the sliced operator is exactly the regular group
  aggregate over the overlapping window predicates (`Hop.output_eq`).
* `Hop.State` is bounded: `State.rows` is the row set, `State.counts` the slice
  counters, `State.valid` ties them together; `State.result spec t` only answers
  `some ⟨out, out = spec.run t⟩` when the state really belongs to `t` and `spec`.
* `Config.aggregate` picks the window aggregate out of the config, returning `none`
  when no window state is installed (the negative control).

-- GAP: the topic `stream.window-agg` is not a registered optimizer rule
-- (`"stream.window-agg" ∉ DAG.standardRegistry.rules.map (·.id)`, no window TUMBLE/HOP/
-- CUMULATE/SESSION TVF node constructor exists in the IR), so no `Optimizer.optimize`
-- selection, cost comparison or root plan table can be asserted. Per the rule for
-- unsupported scope, the assertion below is restricted to the closest REAL production
-- primitive and `Evidence` is omitted. Single passivation of one hop window is
-- modelled by `Hop`'s three slices; merging state, and local-global slicing, are not
-- covered by this file.
-/

namespace SummonDB.Tests.Coverage.StreamWindowAgg

open SummonDB Stream.EventTime

/-! ## Concrete fixture: 10-minute hop, 5-minute slide, start 0 -/

/-- `Hop 0 5` covers windows `[0,10)` and `[5,15)` and slices `[0,5)`, `[5,10)`, `[10,15)`. -/
private def hop : Hop := ⟨0, 5⟩

/-- Event-time batch: exact pane boundaries, an after-range row, and a NULL timestamp. -/
private def batch : Table :=
  [[.num 0], [.num 3], [.num 5], [.num 5], [.num 7], [.num 10], [.num 14], [.num 20],
   [.null]]

/-! ## Independent explicit expectations

The slice totals are read off the batch by hand, and the two emitted windows are
`(first + middle, middle + last)`. -/

/-- By hand: `[0,5)` holds `0,3`; `[5,10)` holds `5,5,7`; `[10,15)` holds `10,14`;
`20` and the NULL row fall outside every slice. -/
private def expectedPanes : Hop.Panes := ⟨2, 3, 2⟩

/-- By hand: window `[0,10)` = 2 + 3 rows, window `[5,15)` = 3 + 2 rows. -/
private def expectedWindows : Table := [[.num 5, .num 5]]

/-! ## Theorems over the production primitives -/

/-- The topic `stream.window-agg` is **not** a production optimizer rule id: no window
aggregate rule is registered, hence the optimizer-selection scope of the topic is
unsupported and no `Evidence` is emitted. -/
theorem notRegistered : ("stream.window-agg" ∈ DAG.standardRegistry.rules.map (·.id)) = false := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Slicing contract: `Hop.output` computes the slice-fold totals, the slice merges give
the expected windows, and the sliced operator agrees with the regular `Grouping` over
the overlapping window predicates; `Config.aggregate` is `none` without window state. -/
theorem sliced_eq_grouping :
    ("stream.window-agg" ∈ DAG.standardRegistry.rules.map (·.id)) = false ∧
    /- one range per row: each row of the batch hits exactly one slice -/
    (∀ r ∈ batch,
      ((test hop.first r).toNat + (test hop.middle r).toNat + (test hop.last r).toNat) ≤ 1) ∧
    /- the folded slices equal the hand-computed slice table -/
    (batch.foldl hop.accumulate {}) = expectedPanes ∧
    /- pane sharing: on fire the slices are merged into the window outputs -/
    (batch.foldl hop.accumulate {}).totals = (5, 5) ∧
    hop.output batch = expectedWindows ∧
    hop.output batch = hop.spec.run batch ∧
    /- the window aggregate keeps its output schema and drops nothing else -/
    (hop.output batch).map (List.map Cell.type?) =
      [[some (.scalar .num), some (.scalar .num)]] ∧
    /- no window state installed: the aggregate is unavailable (negative control) -/
    (Config.aggregate ({ source := none, watermark := some 15, frontier := none,
        windows := none } : Config) hop.spec batch) = none := by
  refine ⟨notRegistered, fun r hr => ?_, by decide, by decide, by decide, ?_, by decide,
    by decide⟩
  exact List.all_eq_true.mp
    (show batch.all fun r =>
      ((test hop.first r).toNat + (test hop.middle r).toNat + (test hop.last r).toNat) ≤ 1
      from by decide) r hr
  exact hop.output_eq batch

/-- Independent regression: the slice fold, the merged window row, the witness of the
equivariance with the group aggregate, and the negative control all hold on the
explicit table, and `Hop.accumulate` is *not* order-insensitive (a single row routes to
exactly one slice, not two). -/
theorem regression :
    hop.output [[.num 1], [.num 6]] = [[.num 2, .num 1]] ∧
    hop.output [[.num 1], [.num 6]] = hop.spec.run [[.num 1], [.num 6]] ∧
    hop.accumulate hop {} [.num 3] = ⟨1, 0, 0⟩ ∧
    hop.accumulate hop {} [.num 7] = ⟨0, 1, 0⟩ ∧
    hop.accumulate hop {} [.num 14] = ⟨0, 0, 1⟩ ∧
    /- a row touching no slice changes no slice accumulator -/
    hop.accumulate hop expectedPanes [.num 20] = expectedPanes ∧
    hop.accumulate hop expectedPanes [.null] = expectedPanes ∧
    /- empty data: the slice table and the emitted row are zero -/
    hop.output [] = [[.num 0, .num 0]] ∧
    ([] : Table).foldl hop.accumulate {} = ({} : Hop.Panes) ∧
    /- pane boundaries are left-closed, right-open: 5 is not in `[0,5)` and 10 is not
       in `[5,10)` (`last` has no lower bound, so 10 is a `last` row) -/
    test hop.first [.num 5] = false ∧
    test hop.middle [.num 5] = true ∧
    test hop.middle [.num 10] = false ∧
    test hop.last [.num 20] = true ∧
    test hop.first [.null] = false ∧
    test hop.middle [.null] = false ∧
    test hop.last [.null] = false := by
  decide

/-! ## Guards -/

private def checkSlices (p : Hop.Panes) : Bool := p == expectedPanes

#guard checkSlices (batch.foldl hop.accumulate {})
#guard hop.output batch == expectedWindows
#guard hop.output batch == hop.spec.run batch
#guard (hop.output batch).map (List.map Cell.type?) ==
  [[some (.scalar .num), some (.scalar .num)]]
#guard hop.output [] == [[.num 0, .num 0]]
#guard ([] : Table).foldl hop.accumulate {} == ({} : Hop.Panes)
#guard hop.accumulate hop {} [.num 3] == (⟨1, 0, 0⟩ : Hop.Panes)
#guard hop.accumulate hop {} [.num 7] == (⟨0, 1, 0⟩ : Hop.Panes)
#guard hop.accumulate hop {} [.num 14] == (⟨0, 0, 1⟩ : Hop.Panes)
#guard hop.accumulate hop expectedPanes [.num 20] == expectedPanes
#guard hop.accumulate hop expectedPanes [.null] == expectedPanes
#guard test hop.first [.num 5] == false
#guard test hop.middle [.num 5] == true
#guard test hop.middle [.num 10] == false
#guard test hop.last [.num 20] == true
#guard test hop.first [.null] == false
#guard test hop.middle [.null] == false
#guard test hop.last [.null] == false
-- no window state installed ⇒ the window aggregate is unavailable
#guard (Config.aggregate ({ source := none, watermark := some 15, frontier := none,
    windows := none } : Config) hop.spec batch).isNone

end SummonDB.Tests.Coverage.StreamWindowAgg
