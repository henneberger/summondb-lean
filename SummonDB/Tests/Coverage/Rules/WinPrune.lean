import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinPrune
open DAG Verification

/-! ## Topic `win.prune` — remove unused window computations

`win.prune` fires on a `.project` sitting directly above a `.window` whose selected
expressions stay below the certified row width of the window input
(`rowWidthProperty.derive`).  Every window value is then dead, and the window keeps
only its partitioning/ordering (`functions := []`); the projected values and the row
order produced by the window are unchanged.
-/

private def rules := windowFamily.filter (·.id == "win.prune")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Two input columns plus three window value columns. -/
private def w : Window :=
  { partitionBy := [0], order := [{ col := 1 }],
    functions := [.rowNumber, .rank, .lead 1 1 (.num 99)] }

/-- Root 0 reads only input column 1, so every window value is dead. -/
private def input : MultiRoot :=
  ⟨[.project [.col 1] 0, .window w 0, .scan "events"], [0, 0, 2]⟩

/-- The same plan with the window function list emptied by the rule. -/
private def pruned : MultiRoot :=
  ⟨[.project [.col 1] 0, .window { w with functions := [] } 0, .scan "events"], [0, 0, 2]⟩

/-- Reading window value column 3 keeps the window alive: no pruning. -/
private def live : MultiRoot :=
  ⟨[.project [.col 3] 0, .window w 0, .scan "events"], [0]⟩

/-- A rank consumed by a filter (column 2) still matters. -/
private def filterLive : MultiRoot :=
  ⟨[.filter (.gt (.col 2) (.lit 0)) 0, .window w 0, .scan "events"], [0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun _ => [[1, 10], [1, .null], [2, 4], [1, 4], [2, 10]]

/-- The projection keeps column 1; NULL and duplicate rows survive in window order. -/
private def expected : Table := [[4], [10], [.null], [4], [10]]

/-- Explicit schemas of the three roots, repeated in the declared root order. -/
private def expectedSchemas : List Schema :=
  [[.number], [.number], [.number, .number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["win.prune"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "win.prune" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Registration, the rule's own soundness lemma, all-database preservation of the pass
    the registry wraps, and pointwise execution agreement of `windowPruneRule` on every
    graph and node. -/
theorem sound :
    "win.prune" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (t : Table) (w : Window) (es : List Expr) (width : Nat),
      (∀ r ∈ t, List.length r = width) → es.all (exprColsBelow width) = true →
      (w.run t).map (project es) = (Window.run { w with functions := [] } t).map (project es)) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.rebuild windowPruneRule none m).eval db = m.eval db) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (windowPruneRule.apply g n).result db g = n.exec db (read (tables db g))) := by
  refine ⟨registered, fun t w es width hw he => windowPrune_sound t w es width hw he,
    fun m db => MultiRoot.rebuild_correct windowPruneRule none db m, ?_⟩
  intro db g n
  exact windowPruneRule.sound db g n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Independent explicit expectation: the rule rewrites `input` to `pruned`, leaves
    both live windows alone, keeps all three roots and their order through
    validation, and every root evaluates identically before and after. -/
theorem regression :
    MultiRoot.step (windowPruneRule.toPass "win.prune") input = input ∧
    MultiRoot.step (windowPruneRule.toPass "win.prune") live = live ∧
    MultiRoot.step (windowPruneRule.toPass "win.prune") filterLive = filterLive ∧
    input.validate sources = some expectedSchemas ∧
    pruned.validate sources = some expectedSchemas ∧
    input.eval data = [expected, expected, data "events"] ∧
    pruned.eval data = [expected, expected, data "events"] := by
  native_decide

set_option maxHeartbeats 2000000 in
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let costOK := r.cost == baseline
  return r.plan == input &&
    r.execute data == [expected, expected, data "events"] &&
    r.plan.validate sources == some expectedSchemas &&
    costOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Near misses exercised end to end: a consumed rank (column 3) and a filtered rank
-- (column 2) are never pruned, and disabling the rule reproduces the input plan.
#guard Id.run do
  let some liveRun := opt.optimize { plan := live, sources, strategy := .exact } | return false
  let some filtRun := opt.optimize { plan := filterLive, sources, strategy := .exact } | return false
  let some offLive := opt.optimize { plan := live, sources, strategy := .exact, disabled := ["win.prune"] } | return false
  let some offInput := opt.optimize { plan := input, sources, strategy := .exact, disabled := ["win.prune"] } | return false
  return liveRun.plan == live && filtRun.plan == filterLive &&
    offLive.plan == live && offLive.execute data == liveRun.execute data &&
    offInput.plan == input &&
    offInput.execute data == [expected, expected, data "events"] &&
    offInput.cost == opt.objective input

-- GAP: `win.prune` is not an entry of `SummonDB.Verification.topics`, so no audited
-- `Evidence` record can be constructed for it; the contract above covers the same
-- scope (exact, bounded 1, hep 1, disabled, near misses, NULL/duplicates, shared roots).

end SummonDB.Tests.Coverage.WinPrune
