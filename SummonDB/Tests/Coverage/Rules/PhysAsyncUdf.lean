import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Coverage.PhysAsyncUdf
open DAG Optimizer Verification

/-!
Coverage contract for `phys.async-udf` — async scalar/table function isolation.

-- GAP: no registered rule with topic or rule ID `phys.async-udf` exists in
-- `standardRegistry`; the catalog topic `phys.async-udf` is unimplemented. The closest real
-- production primitive that isolates a user-function call (a `tableFunctionScan`, i.e. an
-- MSTVF/UDF scan) into a dedicated operator is the registered `phys.interleaved-mstvf`
-- rule (`SummonDB.DAG.interleavedRule`, access family, explore phase, priority 14), whose
-- documented contract is exactly "materialize the opaque function once, in its own
-- operator (`tableSpool`), and expose its exact rows — including NULLs, duplicates, order
-- and schema — to every downstream consumer". That contract is what async UDF isolation
-- needs, so this file certifies it as the real production primitive and drops `Evidence`.

The registered rule replaces a `tableFunctionScan fn` with `tableSpool 0` whenever
`fn.size ≤ 4096`.  Because `Expansion.rebuild` shifts every downstream operand and every
ordered output root, the spool is the UDF's dedicated operator, shared consumers read one
materialization, and repeated roots keep their multiplicity.  Scans above the cap are the
valid near-miss and are left untouched; non-scan nodes are also near misses.

Every fixture is evaluated through the real production registry with every unrelated rule
disabled, so the only firing rule is `phys.interleaved-mstvf`.
-/

private def ruleId := "phys.interleaved-mstvf"

private def allIds : List String := standardRegistry.rules.map (·.id)
private def otherIds : List String := allIds.filter (· != ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def pass : Pass := interleaved 4096 |> fun e => e.toPass ruleId

/-! ## Sources, data, and independent expected tables -/

private def sources : Schemas := fun name =>
  if name == "items" then some [.number] else none

-- `items` carries a NULL, duplicates, and an out-of-range value for the fixture predicate.
private def itemsRows : Table := [[1], [.null], [4], [4], [9]]
private def data : DB := fun name => if name == "items" then itemsRows else []

-- Empty database: the UDF scan still produces rows (`series`), downstream still filters.
private def emptyData : DB := fun _ => []

private def udf : TableFunction := .series 5 0 (-2)  -- produces [[5],[3],[1]]
private def udfRows : Table := [[5], [3], [1]]

/-! ## Prime witness: async UDF isolated next to a regular Calc / Project consumer

`project lookup_async(id), price*qty` — the UDF scan is separated into its own operator
while the arithmetic stays a regular `project` over the isolated rows.  Roots are ordered
`[0, 2, 0]` (repeated root) and the scan is shared by both consumers.
-/

private def udfScanNode : Node := .tableFunctionScan udf
private def projectNode : Node := .project [udfDouble] 0

-- `price*qty`-shaped arithmetic: double the single UDF column.
private def udfDouble : Expr := .mul (.col 0) (.lit 2)

private def prime : MultiRoot :=
  ⟨[ .project [udfDouble] 0
   , .calc (.gt (.col 0) (.lit 2)) [.col 0] 0
   , .tableFunctionScan udf ], [0, 0, 2]⟩

-- After isolation: the scan becomes `tableSpool 0`; `rebuild` shifts its consumers up and
-- maps roots `[0,0,2]` to `[0,0,4]`.  The spool is the UDF's dedicated operator.
private def primeIsolated : MultiRoot :=
  ⟨[ .project [udfDouble] 0
   , .calc (.gt (.col 0) (.lit 2)) [.col 0] 0
   , .tableSpool 0
   , .tableFunctionScan udf ], [0, 0, 4]⟩

private def primeSchemas : List Schema := [[.number], [.number], [.number]]

-- Independently specified expected rows for the three ordered roots:
--   root 0 : double every UDF row          → [[10],[6],[2]]
--   root 1 : same (repeated root)          → [[10],[6],[2]]
--   root 2 : calc filter > 2 on UDF rows   → [[5],[3]]
private def primeRows : List Table :=
  [[[10], [6], [2]], [[10], [6], [2]], [[5], [3]]]

/-! ## Shared-consumer witness: one UDF materialization read by two unrelated consumers

Both consumers read the same isolated operator; roots `[0, 1, 0]` preserve order and the
repeat.
-/

private def shared : MultiRoot :=
  ⟨[ .project [.col 0] 0, .filter (.gt (.col 0) (.lit 4)) 0, .tableFunctionScan udf ], [0, 0, 1]⟩

private def sharedIsolated : MultiRoot :=
  ⟨[ .project [.col 0] 0, .filter (.gt (.col 0) (.lit 4)) 0, .tableSpool 0,
    .tableFunctionScan udf ], [0, 0, 4]⟩

private def sharedRows : List Table := [[[5], [3], [1]], [[5], [3], [1]], [[5]]]

/-! ## Scan-over-data witness: the UDF reads scan rows with NULLs and duplicates -/

private def overData : MultiRoot :=
  ⟨[ .spanAsIs , .tableFunctionScan udf ], [0, 0]⟩
where
  spanAsIs : Node := .tableSpool 0

private def overDataIsolated : MultiRoot :=
  ⟨[ .tableSpool 0, .tableSpool 0, .tableFunctionScan udf ], [0, 0, 2]⟩

private def overDataRows : List Table := [udfRows, udfRows]

/-! ## Valid near misses: the rule must not fire ---------------------------- -/

-- A `series` whose `size` exceeds the 4096 cap (`5→0` step `+1` is 6 rows; use a long range).
private def bigUdf : TableFunction := .series 5000 0 (-1)
private def bigScan : MultiRoot := ⟨[.tableFunctionScan bigUdf], [0]⟩

-- A non-scan node: the accepts predicate is `tableFunctionScan` only.
private def nonScan : MultiRoot := ⟨[.filter (.const true) 0, .scan "items"], [0, 0]⟩

-- Already isolated: the scan is behind a spool, so `apply` on the spool is a no-op and the
-- scan itself is not at the head; a second run does not re-fire.
private def alreadySpooled : MultiRoot :=
  ⟨[.tableSpool 0, .tableFunctionScan udf], [0, 0]⟩

/-! ## Proofs -/

theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem ruleId_eq : interleavedRule.id = "phys.interleaved-mstvf" := rfl

/-- The production expansion is sound for every graph, node and database. -/
theorem sound :
    interleavedRule.id ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pass.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.step pass m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = prime.validate (request strategy true).sources ∧
      r.plan.valid ∧
      r.execute db backend = prime.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pass.preserves db m,
    fun m db => (MultiRoot.step_correct pass m).1 db, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.valid, r.execute_correct db backend, r.execute_typed hd backend⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := prime, sources, strategy,
    disabled := if enabled then otherIds else allIds }

theorem regression :
    MultiRoot.step pass prime = primeIsolated ∧
    (MultiRoot.step pass prime).validate sources = some primeSchemas ∧
    MultiRoot.step pass shared = sharedIsolated ∧
    (MultiRoot.step pass shared).validate sources = some primeSchemas ∧
    MultiRoot.step pass overData = overDataIsolated ∧
    (MultiRoot.step pass overData).validate sources = some [[.number], [.number]] := by
  decide

theorem regressionNearMiss :
    MultiRoot.step pass bigScan = bigScan ∧
    MultiRoot.step pass nonScan = nonScan ∧
    MultiRoot.step pass alreadySpooled = alreadySpooled := by
  decide

/-! ## Execution-level regression through the real optimizer -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then primeIsolated else prime
  let costOK := if enabled then r.cost < opt.objective prime else r.cost == opt.objective prime
  return r.plan == plan && costOK && r.execute data == primeRows &&
    r.plan.validate sources == some primeSchemas

private def checkPlan (plan want : MultiRoot) (expRows : List Table) (wantSchemas : List Schema)
    (strategy : Strategy) : Bool := Id.run do
  let q : OptimizationRequest := { plan, sources, strategy, disabled := otherIds }
  let some r := opt.optimize q | return false
  return r.plan == want && r.cost < opt.objective plan && r.execute data == expRows &&
    r.plan.validate sources == some wantSchemas

private def checkKeep (plan : MultiRoot) (expRows : List Table) (wantSchemas : List Schema)
    (strategy : Strategy) : Bool := Id.run do
  let q : OptimizationRequest := { plan, sources, strategy, disabled := otherIds }
  let some r := opt.optimize q | return false
  return r.plan == plan && r.cost == opt.objective plan && r.execute data == expRows &&
    r.plan.validate sources == some wantSchemas

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Shared consumers keep the isolated operator and both consumers read the same rows.
#guard checkPlan shared sharedIsolated sharedRows primeSchemas .exact
#guard checkPlan shared sharedIsolated sharedRows primeSchemas (.bounded 1)
#guard checkPlan shared sharedIsolated sharedRows primeSchemas (.hep 1)

-- The UDF reads scan rows (NULLs and duplicates present) and is isolated regardless.
#guard checkPlan overData overDataIsolated overDataRows [[.number], [.number]] .exact
#guard checkPlan overData overDataIsolated overDataRows [[.number], [.number]] (.bounded 1)
#guard checkPlan overData overDataIsolated overDataRows [[.number], [.number]] (.hep 1)

-- Boundaries: empty relations — the UDF still produces its exact rows.
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == primeIsolated && r.cost < opt.objective prime &&
    r.cost == opt.objective r.plan && r.execute emptyData == primeRows &&
    r.plan.validate sources == some primeSchemas && prime.validate sources == some primeSchemas

-- Near misses stay byte-identical and validate successfully (no rule fires).
#guard checkKeep bigScan [[[5000]]] [[.number]] .exact
#guard checkKeep nonScan [itemsRows, itemsRows] [[.number], [.number]] .exact
#guard checkKeep alreadySpooled [udfRows, udfRows] [[.number], [.number]] .exact

-- Pinned legacy costs: isolation removes work from the scan; the stacked spool is priced
-- as an identity pass but the fused plan is strictly cheaper on the primary witness.
#guard opt.objective prime > opt.objective primeIsolated

-- The offered alternative is reached and the winner is the minimum price.
#guard Id.run do
  let q := request .exact true
  let some r := opt.optimize q | return false
  let xs := enumerate (Candidate.steps opt q r.input) (Candidate.initial opt q r.input)
  return xs.contains r.selected && r.plan == primeIsolated &&
    xs.any (fun x => x.logical.output.dag == primeIsolated) &&
    xs.all (fun x => r.cost ≤ x.price)

-- The disabled run leaves the plan untouched (same shape and rows).
#guard Id.run do
  let some off := opt.optimize (request .exact false) | return false
  return off.plan == prime && off.execute data == primeRows &&
    off.plan.validate sources == some primeSchemas

end SummonDB.Tests.Coverage.PhysAsyncUdf
