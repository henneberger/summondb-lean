import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Coverage.PhysShuffleUnionPushdown
open DAG Optimizer Verification

/-!
Coverage for `phys.shuffle-union-pushdown`.

The rule pushes `exchange d` down through `union true` when at least one branch is
already distributed on `d`, eliminating the outer exchange on the compatible branch
(and bypassing it when both branches are compatible). All fixtures are evaluated
through the real production registry with every unrelated rule disabled.
-/

private def ruleId := "phys.shuffle-union-pushdown"
private def dist : Distribution := .hash [0]

private def allIds : List String := standardRegistry.rules.map (·.id)
private def otherIds : List String := allIds.filter (· != ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4]]
  else if name == "other" then [[7], [4], [.null]]
  else if name == "a" then [[.null], [2]]
  else if name == "b" then [[2], [5], [5]]
  else []

private def emptyData : DB := fun _ => []

/-- Independently specified fixture rows. -/
private def itemsRows : Table := [[1], [.null], [4], [4]]
private def otherRows : Table := [[7], [4], [.null]]
private def aRows : Table := [[.null], [2]]
private def bRows : Table := [[2], [5], [5]]

-- Primary: union branch `other` already hash-partitioned, branch `items` not.
private def primary : MultiRoot :=
  ⟨[ .exchange dist 0
   , .union true 0 1
   , .exchange dist 1
   , .scan "items"
   , .scan "other" ], [0, 0]⟩

-- Expected after pushdown + prune of the unreachable old union node.
private def primaryPushed : MultiRoot :=
  ⟨[ .union true 2 0
   , .exchange dist 2
   , .values [] []
   , .exchange dist 1
   , .scan "items"
   , .scan "other" ], [0, 0]⟩

-- Right branch compatible (union refs swapped): `other` exchange is the right child.
private def rightInput : MultiRoot :=
  ⟨[ .exchange dist 0
   , .union true 1 0
   , .exchange dist 1
   , .scan "items"
   , .scan "other" ], [0, 0]⟩

private def rightPushed : MultiRoot :=
  ⟨[ .union true 0 2
   , .exchange dist 2
   , .values [] []
   , .exchange dist 1
   , .scan "items"
   , .scan "other" ], [0, 0]⟩

-- Both branches compatible: the outer exchange is bypassed (removed), roots all map to
-- the union root (repeated roots survive the one-node index shift).
private def bothInput : MultiRoot :=
  ⟨[ .exchange dist 0
   , .union true 0 1
   , .exchange dist 1
   , .exchange dist 1
   , .scan "a"
   , .scan "b" ], [0, 1, 0]⟩

private def bothPushed : MultiRoot :=
  ⟨[ .union true 0 1
   , .exchange dist 1
   , .exchange dist 1
   , .scan "a"
   , .scan "b" ], [0, 0, 0]⟩

-- Compatible `sortExchange` branch (distribution matches even though it sorts).
private def sortInput : MultiRoot :=
  ⟨[ .exchange dist 0
   , .union true 0 1
   , .sortExchange dist [] 1
   , .scan "items"
   , .scan "other" ], [0, 0]⟩

private def sortPushed : MultiRoot :=
  ⟨[ .union true 2 0
   , .exchange dist 2
   , .values [] []
   , .sortExchange dist [] 1
   , .scan "items"
   , .scan "other" ], [0, 0]⟩

-- Shared scan: both union branches read the same `scan "a"` node.
private def sharedInput : MultiRoot :=
  ⟨[ .exchange dist 0
   , .union true 0 1
   , .exchange dist 0
   , .scan "a" ], [0, 0]⟩

private def sharedPushed : MultiRoot :=
  ⟨[ .union true 2 0
   , .exchange dist 2
   , .values [] []
   , .exchange dist 0
   , .scan "a" ], [0, 0]⟩

-- Near misses: the rule must keep the input unchanged.
private def noneCompatInput : MultiRoot :=
  ⟨[ .exchange dist 0, .union true 0 1, .scan "items", .scan "other" ], [0, 0]⟩

private def distinctInput : MultiRoot :=
  ⟨[ .exchange dist 0, .union false 0 1, .exchange dist 1, .scan "items", .scan "other" ], [0, 0]⟩

private def wrongDistInput : MultiRoot :=
  ⟨[ .exchange dist 0, .union true 0 1, .exchange .broadcast 1, .scan "items", .scan "other" ], [0, 0]⟩

private def wrongSortInput : MultiRoot :=
  ⟨[ .exchange dist 0, .union true 0 1, .sortExchange .broadcast [] 1, .scan "items", .scan "other" ],
    [0, 0]⟩

private def nonUnionInput : MultiRoot :=
  ⟨[ .exchange dist 0, .filter (.const true) 0, .scan "items" ], [0, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := primary, sources, strategy,
    disabled := if enabled then otherIds else allIds }

/-! ## Proofs -/

private def shufflePass : Pass := shuffleUnionPushdownRule.toPass "phys.shuffle-union-pushdown"

theorem registered : "phys.shuffle-union-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "phys.shuffle-union-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (shufflePass.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.step shufflePass m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = primary.validate (request strategy true).sources ∧
      r.plan.valid ∧
      r.execute db backend = primary.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => shufflePass.preserves db m,
    fun m db => (MultiRoot.step_correct shufflePass m).1 db, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.valid, r.execute_correct db backend, r.execute_typed hd backend⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem regression :
    MultiRoot.step shufflePass primary = primaryPushed ∧
    (MultiRoot.step shufflePass primary).validate sources = some [[.number], [.number]] ∧
    MultiRoot.step shufflePass rightInput = rightPushed ∧
    (MultiRoot.step shufflePass rightInput).validate sources = some [[.number], [.number]] := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem regressionBoth :
    MultiRoot.step shufflePass bothInput = bothPushed ∧
    (MultiRoot.step shufflePass bothInput).validate sources =
      some [[.number], [.number], [.number]] ∧
    MultiRoot.step shufflePass sharedInput = sharedPushed ∧
    (MultiRoot.step shufflePass sharedInput).validate sources = some [[.number], [.number]] := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem regressionSort :
    MultiRoot.step shufflePass sortInput = sortPushed ∧
    (MultiRoot.step shufflePass sortInput).validate sources = some [[.number], [.number]] := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem regressionNearMiss :
    MultiRoot.step shufflePass noneCompatInput = noneCompatInput ∧
    MultiRoot.step shufflePass distinctInput = distinctInput ∧
    MultiRoot.step shufflePass wrongDistInput = wrongDistInput ∧
    MultiRoot.step shufflePass wrongSortInput = wrongSortInput ∧
    MultiRoot.step shufflePass nonUnionInput = nonUnionInput := by decide

/-! ## Execution-level regression through the optimizer -/

private def primaryRows : Table := otherRows ++ itemsRows
private def aPlusB : Table := aRows ++ bRows

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then primaryPushed else primary
  let costOK := if enabled then r.cost < opt.objective primary else r.cost == opt.objective primary
  return r.plan == plan && costOK && r.execute data == [primaryRows, primaryRows] &&
    r.plan.validate sources == some [[.number], [.number]]

private def checkWith (plan want : MultiRoot) (expRows : List Table) (wantSchemas : List Schema)
    (strategy : Strategy) : Bool := Id.run do
  let q : OptimizationRequest := { plan, sources, strategy, disabled := otherIds }
  let some r := opt.optimize q | return false
  return r.plan == want && r.cost < opt.objective plan && r.execute data == expRows &&
    r.plan.validate sources == some wantSchemas && (plan.validate sources).isSome

private def checkKeep (plan : MultiRoot) (expRows : List Table) (wantSchemas : List Schema)
    (strategy : Strategy) : Bool := Id.run do
  let q : OptimizationRequest := { plan, sources, strategy, disabled := otherIds }
  let some r := opt.optimize q | return false
  return r.plan == plan && r.cost == opt.objective plan && r.execute data == expRows &&
    r.plan.validate sources == some wantSchemas && (plan.validate sources).isSome

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Pinned legacy costs: the pushed plan (600) is strictly cheaper than the baseline (700).
#guard opt.objective primary == 700 && opt.objective primaryPushed == 600
#guard opt.objective bothInput == 800 && opt.objective bothPushed == 600
#guard opt.objective sharedInput == 600 && opt.objective sharedPushed == 500
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.cost == 600

#guard checkWith rightInput rightPushed
  [itemsRows ++ otherRows, itemsRows ++ otherRows] [[.number], [.number]] .exact
#guard checkWith rightInput rightPushed
  [itemsRows ++ otherRows, itemsRows ++ otherRows] [[.number], [.number]] (.bounded 1)

#guard checkWith bothInput bothPushed [aPlusB, aPlusB, aPlusB]
  [[.number], [.number], [.number]] .exact
#guard checkWith bothInput bothPushed [aPlusB, aPlusB, aPlusB]
  [[.number], [.number], [.number]] (.bounded 1)
#guard checkWith bothInput bothPushed [aPlusB, aPlusB, aPlusB]
  [[.number], [.number], [.number]] (.hep 1)

#guard checkWith sortInput sortPushed
  [otherRows ++ itemsRows, otherRows ++ itemsRows] [[.number], [.number]] .exact

#guard checkWith sharedInput sharedPushed
  [aRows ++ aRows, aRows ++ aRows] [[.number], [.number]] .exact

-- Boundaries: empty relations keep the shape and select the pushed plan.
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == primaryPushed && r.cost < opt.objective primary &&
    r.execute emptyData == [[], []] && r.plan.validate sources == some [[.number], [.number]]

-- Valid near misses: no rule fires, the plan stays identical and validation succeeds.
#guard checkKeep noneCompatInput [itemsRows ++ otherRows, itemsRows ++ otherRows]
  [[.number], [.number]] .exact
#guard checkKeep distinctInput
  [[[7], [4], [.null], [1]], [[7], [4], [.null], [1]]]
  [[.number], [.number]] .exact
#guard checkKeep wrongDistInput [otherRows ++ itemsRows, otherRows ++ itemsRows]
  [[.number], [.number]] .exact
#guard checkKeep wrongSortInput [otherRows ++ itemsRows, otherRows ++ itemsRows]
  [[.number], [.number]] .exact
#guard checkKeep nonUnionInput [itemsRows, itemsRows] [[.number], [.number]] .exact

-- Enumeration witness: the pushed offer is reached and the winner is the minimum price.
#guard Id.run do
  let q := request .exact true
  let some r := opt.optimize q | return false
  let xs := enumerate (Candidate.steps opt q r.input) (Candidate.initial opt q r.input)
  return xs.contains r.selected && r.plan == primaryPushed &&
    xs.any (fun x => x.logical.output.dag == primaryPushed) &&
    xs.all (fun x => r.cost ≤ x.price)

def evidence : Evidence :=
  ⟨"phys.shuffle-union-pushdown", ``shuffleUnionPushdownRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "Push exchange d through UNION ALL when one or both branches already carry d; bypass when both do. Covers left/right compatible, sortExchange, shared scan, repeated roots, NULL/duplicate/empty rows, exact/bounded/HEP and no-rewrite near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysShuffleUnionPushdown
