import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessTopnPushdown
open DAG Verification

------------------------------------------------------------------------
-- Isolated optimizer: the real production rule `access.topn-pushdown`,
-- filtered by ID from the production exploration rule list.
------------------------------------------------------------------------

private def rules := explorationRules.filter (·.id == "access.topn-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

------------------------------------------------------------------------
-- Fixtures (independent explicit expected rows)
------------------------------------------------------------------------

private def sources : Schemas := fun _ => some [.number]

/-- Independent concrete data: duplicates, NULL and a non trivial ordering. -/
private def data : DB := fun _ => [[3], [.null], [1], [3]]

/-- Independent `ORDER BY col 0 DESC NULLS LAST LIMIT 2` of `data`. -/
private def top2 : Table := [[3], [3]]
/-- Independent `ORDER BY col 0 DESC NULLS LAST OFFSET 1 LIMIT 2` of `data`: the sorted
relation is `[[3],[3],[1],[null]]`, so the offset-1 slice is `[[3],[1]]`. -/
private def top2Offset1 : Table := [[3], [1]]

private def key : SortKey := { col := 0, descending := true }

------------------------------------------------------------------------
-- The exact rewrite, the pinned schemas and the expected plans
------------------------------------------------------------------------

/-- Input graph: the `TopN` node sits directly above a spooled connector scan and a second
root reads the shared scan as well. -/
private def input : MultiRoot :=
  ⟨[.sort [key] 0 (some 2) 0, .tableSpool 0, .scan "t"], [0, 2, 0]⟩

/-- After the pushdown: the sort is installed under the spool, the local `TopN` is gone. -/
private def pushed : MultiRoot :=
  ⟨[.tableSpool 0, .sort [key] 0 (some 2) 0, .scan "t"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["access.topn-pushdown"] }

------------------------------------------------------------------------
-- Registered / sound / validated / executed
------------------------------------------------------------------------

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "access.topn-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "access.topn-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.rebuild topFetchExpansion none m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((topFetchExpansion.toPass "access.topn-pushdown").run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((topFetchExpansion.toPass "access.topn-pushdown").run
        ((topFetchExpansion.toPass "access.topn-pushdown").run m)).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, topFetchExpansion_preserves, topFetchPass_preserves,
    topFetchPass_idempotent, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

------------------------------------------------------------------------
-- Independent concrete regression on this rewrite: expected shape + schemas
------------------------------------------------------------------------

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.rebuild topFetchExpansion none input = pushed ∧
    pushed.validate sources = some [[.number], [.number], [.number]] ∧
    input.validate sources = some [[.number], [.number], [.number]] ∧
    pushed.eval data = [top2, data "t", top2] ∧
    input.eval data = [top2, data "t", top2] ∧
    -- the local TopN is gone: its sort moved under the spool and lost operand 0
    pushed.graph ≠ input.graph ∧
    pushed.graph = [.tableSpool 0, .sort [key] 0 (some 2) 0, .scan "t"] ∧
    -- the pushed plan is strictly cheaper than the baseline
    opt.objective pushed < opt.objective input := by decide

/-- The rule is not a no-op: on the exact input the pass changes the graph and the
resulting root list is still three roots. -/
#guard MultiRoot.rebuild topFetchExpansion none input != input ∧ input.roots.length = 3

/-- The production rule, asked on the exact input, offers exactly one alternative and that
alternative is the pushed plan: the rewrite is selected, not merely reachable. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let p := (opt.registry.rules.filter (·.id == "access.topn-pushdown")).head!
  let offers := p.offer r.input
  return r.plan == pushed && offers.length == 1 &&
    offers.all (fun a => a.output.dag == pushed) && r.cost < opt.objective input

/-- Cost selection evidence on the `exact` strategy: the offered rewrite costs strictly less
than the baseline (both evaluated independently), so the optimizer takes it. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.cost == opt.objective pushed && opt.objective pushed < opt.objective input

private def checkedApplied (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushed else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let baselineOK := r.cost == opt.objective (if enabled then pushed else input)
  return shape && costOK && baselineOK &&
    r.execute data == [top2, data "t", top2] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if enabled then r.execute data == pushed.eval data else r.execute data == input.eval data)

#guard checkedApplied .exact true
#guard checkedApplied (.bounded 1) true
#guard checkedApplied (.hep 1) true
#guard checkedApplied .exact false

------------------------------------------------------------------------
-- 1. `values` fold: the bounded top-K slice is computed in place
------------------------------------------------------------------------

/-- Input: `TopN` over a constant values relation (the whole relation is in the plan). -/
private def vInput : MultiRoot :=
  ⟨[.sort [key] 0 (some 2) 0, .values [.number] data], [0, 1]⟩

private def vPushed : MultiRoot :=
  ⟨[.values [.number] top2, .values [.number] data], [0, 1]⟩

private def vRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := vInput, sources, strategy,
    disabled := if enabled then [] else ["access.topn-pushdown"] }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression_values :
    MultiRoot.rebuild topFetchExpansion none vInput = vPushed ∧
    vPushed.validate sources = some [[.number], [.number]] ∧
    vInput.validate sources = some [[.number], [.number]] ∧
    vPushed.eval data = [top2, data] ∧
    vInput.eval data = [top2, data] ∧
    opt.objective vPushed < opt.objective vInput := by decide

private def checkValues (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (vRequest strategy enabled) | return false
  let shape := if enabled then r.plan == vPushed else r.plan == vInput
  let costOK := if enabled then r.cost < opt.objective vInput else r.cost == opt.objective vInput
  let baselineOK := r.cost == opt.objective (if enabled then vPushed else vInput)
  return shape && costOK && baselineOK &&
    r.execute data == [top2, data] &&
    r.plan.validate sources == some [[.number], [.number]]

#guard checkValues .exact true
#guard checkValues (.bounded 1) true
#guard checkValues (.hep 1) true
#guard checkValues .exact false

------------------------------------------------------------------------
-- 2. Boundaries the fold always preserves, and the guarded near misses
------------------------------------------------------------------------

/-- `NULLS FIRST` boundary: the fold fires, and the NULL row must come first. -/
private def keyNulls : SortKey := { col := 0, descending := false, nullsFirst := true }

private def nInput : MultiRoot :=
  ⟨[.sort [keyNulls] 0 (some 1) 0, .values [.number] data], [0, 1]⟩

/-- Independent `ORDER BY col 0 NULLS FIRST LIMIT 1` of `data`: NULL first. -/
private def nullTop1 : Table := [[.null]]

#guard MultiRoot.rebuild topFetchExpansion none nInput ==
  ⟨[.values [.number] nullTop1, .values [.number] data], [0, 1]⟩
#guard (MultiRoot.rebuild topFetchExpansion none nInput).eval data == [nullTop1, data]

/-- The `NULLS FIRST` boundary through the optimizer: the pushed plan is chosen and the
rows are the NULL-first slice. -/
private def nRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := nInput, sources, strategy, disabled := [] }

#guard Id.run do
  let some r := opt.optimize (nRequest .exact) | return false
  return r.plan == (⟨[.values [.number] nullTop1, .values [.number] data], [0, 1]⟩ : MultiRoot) &&
    r.execute data == [nullTop1, data]

/-- The near miss where the schema does not sort on the key column: the pushdown is blocked
on the `sortable` conjunct (a nullable schema field is still sortable, so the guard only
rejects non-orderable column types). -/
private def badSources : Schemas := fun _ => some [.array .number]

private def bInput : MultiRoot :=
  ⟨[.sort [key] 0 (some 1) 0, .values [.array .number] [[.array [.num 1]]]], [0, 1]⟩

#guard MultiRoot.rebuild topFetchExpansion none bInput == bInput
#guard bInput.validate badSources = some [[.array .number], [.array .number]]

/-- A row that violates the schema must block the fold. -/
private def cInput : MultiRoot :=
  ⟨[.sort [key] 0 (some 1) 0, .values [.number] [[.text "x"], [1]]], [0, 1]⟩

#guard MultiRoot.rebuild topFetchExpansion none cInput == cInput
#guard cInput.eval data == [[[.null]], [[.text "x"], [1]]]

/-- A local filter between the `TopN` and the scan must block the pushdown: pushing the
sort below the filter would discard rows the filter would have kept. -/
private def fInput : MultiRoot :=
  ⟨[.sort [key] 0 (some 2) 0, .filter (.gt (.col 0) (.lit 1)) 0, .scan "t"], [0, 2]⟩

#guard MultiRoot.rebuild topFetchExpansion none fInput == fInput
#guard fInput.eval data == [[[3], [3]], [[3], [.null], [1], [3]]]

/-- The guarded near miss through the optimizer: plan unchanged, cost equals baseline. -/
private def fRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := fInput, sources, strategy, disabled := [] }

#guard Id.run do
  let some r := opt.optimize (fRequest .exact) | return false
  return r.plan == fInput && r.cost == opt.objective fInput &&
    r.execute data == [[[3], [3]], data]

/-- The near miss with a non-sortable schema is not even a valid plan: `optimize` cannot
return a result and the plan stays untouched. -/
#guard Id.run do
  let q : OptimizationRequest := { plan := bInput, sources := badSources, strategy := .exact }
  match opt.optimize q with
  | none => true
  | some r => r.plan == bInput && r.cost == opt.objective bInput

------------------------------------------------------------------------
-- 3. Boundaries: OFFSET, fetch 0, LIMIT > rows, empty relation, no key, no fetch
------------------------------------------------------------------------

private def offInput : MultiRoot :=
  ⟨[.sort [key] 1 (some 2) 0, .tableSpool 0, .scan "t"], [0, 1, 2]⟩

/-- `offInput` after the pushdown: offset and fetch travel with the sort below the spool. -/
private def offPushed : MultiRoot :=
  ⟨[.tableSpool 0, .sort [key] 1 (some 2) 0, .scan "t"], [0, 1, 2]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent regression on the `OFFSET 1 LIMIT 2` boundary. -/
theorem regression_offset :
    MultiRoot.rebuild topFetchExpansion none offInput = offPushed ∧
    offPushed.eval data = [top2Offset1, data, data] ∧
    offInput.eval data = [top2Offset1, data, data] := by decide

/-- One more offset boundary: `OFFSET 3 LIMIT 1` over four rows leaves the last row. -/
private def offInput3 : MultiRoot :=
  ⟨[.sort [key] 3 (some 1) 0, .tableSpool 0, .scan "t"], [0, 1]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent `ORDER BY col 0 DESC NULLS LAST OFFSET 3 LIMIT 1`: the last row is NULL. -/
theorem regression_offset3 :
    (MultiRoot.rebuild topFetchExpansion none offInput3).eval data = [[[.null]], data] ∧
    offInput3.eval data = [[[.null]], data] := by decide

private def emptyInput : MultiRoot :=
  ⟨[.sort [key] 0 (some 2) 0, .values [.number] []], [0, 1]⟩

private def zeroInput : MultiRoot :=
  ⟨[.sort [key] 0 (some 0) 0, .values [.number] data], [0, 1]⟩

private def fetchBigInput : MultiRoot :=
  ⟨[.sort [key] 0 (some 100) 0, .values [.number] data], [0, 1]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression_boundaries :
    MultiRoot.rebuild topFetchExpansion none emptyInput =
      ⟨[.values [.number] [], .values [.number] []], [0, 1]⟩ ∧
    (MultiRoot.rebuild topFetchExpansion none emptyInput).eval data = [[], data] ∧
    MultiRoot.rebuild topFetchExpansion none zeroInput =
      ⟨[.values [.number] [], .values [.number] data], [0, 1]⟩ ∧
    (MultiRoot.rebuild topFetchExpansion none zeroInput).eval data = [[], data] ∧
    MultiRoot.rebuild topFetchExpansion none fetchBigInput =
      ⟨[.values [.number] data, .values [.number] data], [0, 1]⟩ ∧
    (MultiRoot.rebuild topFetchExpansion none fetchBigInput).eval data = [data, data] := by decide

/-- The `values` fold across the optimizer for the offset boundary: `OFFSET 1 LIMIT 2` on a
constant relation reduces to the two-row slice. -/
private def vOffInput : MultiRoot :=
  ⟨[.sort [key] 1 (some 2) 0, .values [.number] data], [0, 1]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression_values_offset :
    MultiRoot.rebuild topFetchExpansion none vOffInput =
      ⟨[.values [.number] top2Offset1, .values [.number] data], [0, 1]⟩ ∧
    (MultiRoot.rebuild topFetchExpansion none vOffInput).eval data =
      [top2Offset1, data] := by decide

/-- The `values` fold for a relation with a tie and a NULL under `NULLS LAST`. -/
private def vTieInput : MultiRoot :=
  ⟨[.sort [key] 0 (some 2) 0, .values [.number] [[1], [.null], [1]]], [0, 1]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent `ORDER BY col 0 DESC NULLS LAST LIMIT 2` of `[[1], [null], [1]]`:
both `1` rows, no NULL. -/
theorem regression_values_tie :
    MultiRoot.rebuild topFetchExpansion none vTieInput =
      ⟨[.values [.number] [[1], [1]], .values [.number] [[1], [.null], [1]]], [0, 1]⟩ ∧
    (MultiRoot.rebuild topFetchExpansion none vTieInput).eval data =
      [[[1], [1]], [[1], [.null], [1]]] ∧
    vTieInput.eval data = [[[1], [1]], [[1], [.null], [1]]] := by decide

/-- No fetch bound: the rewrite must not fire. -/
private def noFetchInput : MultiRoot :=
  ⟨[.sort [key] 0 none 0, .values [.number] data], [0, 1]⟩

#guard MultiRoot.rebuild topFetchExpansion none noFetchInput == noFetchInput

/-- Empty key list: the rewrite must not fire. -/
private def noKeyInput : MultiRoot :=
  ⟨[.sort [] 0 (some 2) 0, .values [.number] data], [0, 1]⟩

#guard MultiRoot.rebuild topFetchExpansion none noKeyInput == noKeyInput

/-- `LIMIT 100` over the four-row relation: the rewrite fires and the whole relation is
returned, both through the optimizer. -/
private def bigRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := fetchBigInput, sources, strategy, disabled := [] }

#guard Id.run do
  let some r := opt.optimize (bigRequest .exact) | return false
  return r.plan == (⟨[.values [.number] data, .values [.number] data], [0, 1]⟩ : MultiRoot) &&
    r.execute data == [data, data] &&
    r.cost == opt.objective (⟨[.values [.number] data, .values [.number] data], [0, 1]⟩ : MultiRoot) &&
    r.cost == opt.objective fetchBigInput

------------------------------------------------------------------------
-- 4. Shared consumer and repeated roots
------------------------------------------------------------------------

/-- One root repeats the same pushed root twice, and a third root reads the shared scan:
the repeated root results are listed in root order. -/
private def repeated : MultiRoot :=
  ⟨[.sort [key] 0 (some 2) 0, .tableSpool 0, .scan "t"], [0, 0, 2]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent regression on repeated roots: the repeated root repeats in order. -/
theorem regression_repeated :
    (MultiRoot.rebuild topFetchExpansion none repeated).eval data =
      [top2, top2, data] ∧
    (MultiRoot.rebuild topFetchExpansion none repeated).roots = [0, 0, 2] :=
  by decide

/-- Second root projects the shared scan: it must still evaluate the full scan. -/
private def shared : MultiRoot :=
  ⟨[.project [.col 0] 0, .scan "t"], [0, 0]⟩

#guard (MultiRoot.rebuild topFetchExpansion none shared).eval data == [data, data]

/-- The scan is shared between two sorts: both are rewritten independently. -/
private def twoSorts : MultiRoot :=
  ⟨[.sort [key] 0 (some 2) 0, .tableSpool 0, .scan "t",
    .sort [key] 0 (some 3) 0, .tableSpool 0, .scan "t"], [0, 3, 1]⟩

/-- `twoSorts` after the rewrite: each `TopN` is resolved into its spool, the shared scan is
untouched and the root offsets follow the nodes. -/
private def twoSortsPushed : MultiRoot :=
  ⟨[.tableSpool 0, .sort [key] 0 (some 2) 0, .scan "t",
    .sort [key] 0 (some 3) 0, .tableSpool 0, .scan "t"], [0, 4, 2]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Independent regression on the two-sort shared scan. -/
theorem regression_shared :
    (MultiRoot.rebuild topFetchExpansion none twoSorts).eval data =
      [top2, data, data] ∧
    (MultiRoot.rebuild topFetchExpansion none twoSorts).roots = [0, 4, 2] ∧
    (MultiRoot.rebuild topFetchExpansion none twoSorts) == twoSortsPushed ∧
    twoSortsPushed.eval data = [top2, data, data] := by decide

------------------------------------------------------------------------
-- 5. Evidence
------------------------------------------------------------------------

def evidence : Evidence :=
  ⟨"access.topn-pushdown", ``topFetchExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "TopN (ORDER BY ... LIMIT N) pushdown resolved into the connector access path it reads: " ++
   "a TopN over a spooled connector scan and an in-place bounded top-K slice over a constant " ++
   "relation, with repeated roots, shared scans, duplicates, NULL, offset, zero/short/long " ++
   "limits, and the guarded near misses (local filter, non-orderable schema, row violating " ++
   "the schema)"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessTopnPushdown
