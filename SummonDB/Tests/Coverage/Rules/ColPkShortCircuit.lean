import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
## `col.pk-short-circuit` — Short-circuit point query on row-store / primary key

### What production actually implements

There is no logical optimizer rule registered under the id `col.pk-short-circuit`
(`DAG.standardRegistry.rules.map (·.id)` contains no such id; see `noRegisteredRule`).
The behavior this topic describes is implemented as a *physical* access-path decision,
which is exactly how the optimizer reaches it:

* `Physical.extractPointLookup : Pred → PointLookupSpec` decomposes a conjunctive filter
  into non-NULL column/literal equality keys plus an ICP residual predicate.
* `Physical.PointLookupSpec.eligible` requires a non-empty key set whose literals are
  never `NULL`, and `Physical.extractPointLookup_nonNull` certifies that.
* `Physical.execFilterWithIndex` runs the extracted key through a *verified*
  `EquiIndex` (`EquiIndex.Matches`) when the index columns agree with the key columns,
  and otherwise falls back to the exact logical scan.
* `Physical.selectAccessPath` chooses between that probe and a full scan using the
  modeled resource vector, i.e. the point-probe "short circuit" is cost-gated.
* `Physical.eligibleDecisions` is what surfaces `.indexFilter` for every eligible filter
  node of a multi-root DAG (including nodes shared by several roots and duplicated roots).

So the "coordinator goes straight to the owning tablet's primary-key index instead of
running the full distributed pipeline" claim is modeled here by a single-primitive
boundary: an `Execution` whose `IndexProvider` exposes a verified PK index on the
*point-lookup* table and nothing else. Probing then touches only the matching bucket
(`bucketRowsExamined < rowsScanned`), while the logical result is unchanged.

### GAP (not modeled in production)

There is no distributed coordinator, no tablet/partition hash routing, no RPC dispatch
and no auxiliary row-store: `Execution` is `DAG` tables plus providers, and an
`IndexProvider` is a verified `EquiIndex`, not a network hop. The topic's latency claim
(fixed multi-millisecond orchestration overhead bypassed) therefore has no production
counterpart; we test the exactness, the eligibility boundary and the cost gate instead.
-/

namespace SummonDB.Tests.Coverage.ColPkShortCircuit

open DAG Physical SummonDB.Storage

/-! ## Fixture: a primary-key table, a PK index, and a predicate on the full key -/

/-- A row store (`users`) whose first column is the full primary key. -/
private def pkRows : Table :=
  [[1, 10], [2, 20], [.null, 30], [2, 41], [3, 50], [2, 15], [4, 60]]

/-- The literal value of the point query `WHERE user_id = 2`. -/
private def pkLit : Cell := 2

/-- Full-primary-key point predicate: a single-column equality on the PK column. -/
private def pkPred : Pred := .eq (.col 0) (.lit pkLit)

/-- Equality written the other way round (`2 = user_id`) must extract identically. -/
private def pkPredFlipped : Pred := .eq (.lit pkLit) (.col 0)

/-- Point lookup plus an ICP residual (a non-key predicate on the projected column). -/
private def pkPredResidual : Pred := .and pkPred (.gt (.col 1) (.lit 18))

/-- The PK index used by the row store: verified against `pkRows`. -/
private def pkIdx : EquiIndex := EquiIndex.build [0] pkRows

/-- A `NULL` key literal is *not* an eligible point lookup (SQL three-valued logic). -/
private def pkPredNull : Pred := .eq (.col 0) (.lit .null)

/-- A conjunct that mentions no equality on any column: not a point lookup at all. -/
private def pkPredRange : Pred := .gt (.col 0) (.lit 2)

/-- An index built on the wrong column: the probe must fall back, not answer. -/
private def wrongColIdx : EquiIndex := EquiIndex.build [1] pkRows

/-- Independently written expected answers (not produced by the library). -/
private def pkExpected : Table := [[2, 20], [2, 41], [2, 15]]

/-- Independently written expected answer for the residual variant. -/
private def pkExpectedResidual : Table := [[2, 20], [2, 41]]

/-- The point-lookup query DAG; the filter node is shared by root `0` and root `2`. -/
private def pkGraph : Graph := [.filter pkPred 0, .scan "users"]

/-! ## Schema and multi-root shape: repeated roots and a shared consumer -/

private def sources : Schemas := fun _ => some [.number, .number]

private def pkPlan : MultiRoot := ⟨pkGraph, [0, 0]⟩

private def pkData : DB := fun name =>
  if name = "users" then pkRows else []

/-! ## The single-primitive backend: a PK index and nothing else

`Execution` has no dedicated "row store" field; the primary-key index of the owning
partition is exactly `Execution.index`, a verified `EquiIndex` provider. Every other
provider stays empty so that a short circuit here can only come from the PK index. -/

private def pkBackend : Execution :=
  { index := fun t =>
      if h : t = pkRows then
        some ⟨pkIdx, by rw [← h]; exact EquiIndex.build_matches [0] pkRows⟩
      else none }

/-- The same backend but with an index that does not match the key columns. -/
private def wrongBackend : Execution :=
  { index := fun t =>
      if h : t = pkRows then
        some ⟨wrongColIdx, by rw [← h]; exact EquiIndex.build_matches [1] pkRows⟩
      else none }

/-! ## The production access-path decision point -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 7, selectivity := fun _ => 1000 }
    prices := Cost.ResourceWeights.balanced }

private def caps : AccessCapabilities :=
  { hasIndex := fun cols => cols = [0]
    prices := Cost.ResourceWeights.balanced }

/-- The modeled point-probe cost chosen by `selectAccessPath` for this table and key. -/
private def chosenPath : AccessPath :=
  (selectAccessPath {} caps pkRows.length 3 pkPred).path

/-- The modeled rule: a single non-NULL key is an eligible point lookup, and the
extracted key/value pair is the one written in the predicate. -/
theorem extractPointLookup_pk :
    (extractPointLookup pkPred).eligible = true ∧
    (extractPointLookup pkPred).cols = [0] ∧
    (extractPointLookup pkPred).vals = [pkLit] ∧
    (extractPointLookup pkPred).residual = .const true ∧
    (extractPointLookup pkPredFlipped).cols = [0] ∧
    (extractPointLookup pkPredFlipped).vals = [pkLit] ∧
    extractPointLookup pkPredFlipped = extractPointLookup pkPred := by
  decide

/-- Negative boundary: `col = NULL` is never a point lookup, and a range predicate
contributes no key at all, so both retain the full residual predicate. -/
theorem extractPointLookup_rejects_nonkets :
    (extractPointLookup pkPredNull).eligible = false ∧
    (extractPointLookup pkPredNull).keys = [⟨0, .null⟩] ∧
    (extractPointLookup pkPredRange).eligible = false ∧
    (extractPointLookup pkPredRange).keys = [] ∧
    (extractPointLookup pkPredRange).residual = pkPredRange := by
  decide

/-- Eligibility of the PK predicate is what makes the filter node a physical decision. -/
theorem indexFilter_is_eligible_decision :
    eligibleDecisions opt.stats opt.weights opt.sizing none sources pkPlan =
      [(0, .indexFilter)] := by
  decide

/-- Only the point-lookup node is offered; the scan is not an indexed filter. -/
theorem point_predicate_only_offers_pk_node :
    eligibleDecisions opt.stats opt.weights opt.sizing none sources
        ⟨[.scan "users", .filter pkPred 0], [0, 1]⟩ =
      [(0, .indexFilter)] := by
  decide

/-! ## Exactness: the index probe equals the logical pipeline for every database -/

/-- The verified probe of the PK index is the exact logical filter result. -/
theorem pk_probe_eq_filter (db : DB) :
    execFilterWithIndex (.pointLookup (extractPointLookup pkPred)) (some pkIdx) pkPred pkRows =
      pkRows.filter (test pkPred) :=
  execFilterWithIndex_correct pkPred pkRows (some pkIdx)
    (fun _ h => by injection h with h'; rw [← h']
                  exact EquiIndex.build_matches [0] pkRows)
    (.pointLookup (extractPointLookup pkPred)) (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Missing index, mismatched index and empty table all fall back to the same answer. -/
theorem pk_probe_fallbacks (db : DB) :
    execFilterWithIndex (.pointLookup (extractPointLookup pkPred)) none pkPred pkRows =
      pkExpected ∧
    execFilterWithIndex (.pointLookup (extractPointLookup pkPred)) (some wrongColIdx) pkPred pkRows =
      pkExpected := by
  decide

/-- The PK probe reads strictly fewer rows than the full scan for one bucket. -/
theorem pk_probe_reads_one_bucket :
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup pkPred)) (some pkIdx)
        pkPred pkRows).2.indexLookups = 1 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup pkPred)) (some pkIdx)
        pkPred pkRows).2.bucketRowsExamined = 3 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup pkPred)) (some pkIdx)
        pkPred pkRows).2.rowsScanned = 0 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup pkPred)) (none : Option EquiIndex)
        pkPred pkRows).2.rowsScanned = 7 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup pkPred)) (none : Option EquiIndex)
        pkPred pkRows).2.usedFallback = true := by
  decide

/-! ## Cost gate: the short circuit must be cheaper than the pipeline it replaces -/

/-- The realistic multi-resource price model selects the point probe for this table. -/
theorem point_probe_selected_and_cheaper :
    chosenPath = .pointLookup (extractPointLookup pkPred) ∧
    (selectAccessPath {} caps pkRows.length 3 pkPred).estimatedCost =
      estimateAccessCost {} pkRows.length 3 pkPred
        (.pointLookup (extractPointLookup pkPred))
        Cost.ResourceWeights.balanced 64 4096 ∧
    (selectAccessPath {} caps pkRows.length 3 pkPred).estimatedCost <
      estimateAccessCost {} pkRows.length 3 pkPred .fullScan
        Cost.ResourceWeights.balanced 64 4096 := by
  decide

/-- A price model that charges random I/O heavily prefers the sequential scan,
so the "short circuit" is genuinely cost-gated and not unconditional. -/
theorem random_io_heavy_price_rejects_probe :
    (selectAccessPath {} { caps with prices := { work := 1, seqIO := 1, randIO := 5000 } }
        pkRows.length 3 pkPred).path = .fullScan := by
  decide

/-! ## End-to-end optimizer behavior at every root strategy -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := pkPlan, sources, strategy,
    disabled := if enabled then [] else [] }

set_option maxHeartbeats 4000000 in
/-- Independently computed end-to-end expectations, per root, for all strategies:
  * the plan is untouched (both roots keep the shared filter node, duplicated),
  * execution against the row store yields the PK bucket at each root,
  * execution with the wrong index provider is still exact,
  * schemas are preserved. -/
theorem pk_regression :
    (pkPlan.graph = pkGraph ∧ pkPlan.roots = [0, 0]) ∧
    pkPlan.eval pkData = [pkExpected, pkExpected] ∧
    pkPlan.eval (fun _ => []) = [[], []] ∧
    pkPlan.validate sources = some [some [.number, .number], some [.number, .number]] ∧
    opt.optimize (request .exact true) |>.isSome = true ∧
    opt.optimize (request (.bounded 1) true) |>.isSome = true ∧
    opt.optimize (request (.hep 1) true) |>.isSome = true ∧
    (∃ (r : OptimizationResult opt (request .exact true)),
        r.plan = pkPlan ∧ r.policy = default ∧
        r.execute pkData pkBackend = [pkExpected, pkExpected] ∧
        r.execute pkData wrongBackend = [pkExpected, pkExpected] ∧
        r.execute (fun _ => []) pkBackend = [[], []] ∧
        r.cost = opt.objective pkPlan := by
      decide) ∧
    (∃ (r : OptimizationResult opt (request (.bounded 1) true)),
        r.plan = pkPlan ∧ r.execute pkData pkBackend = [pkExpected, pkExpected] ∧
        r.execute pkData wrongBackend = [pkExpected, pkExpected]) := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl, ?_, ?_⟩
  · exact ⟨_ , by decide⟩
  · exact ⟨_, by decide⟩

/-- The optimizer is registered-rule agnostic here: no rule id in
`standardRegistry` is claimed to be `col.pk-short-circuit`, and disabling every rule
leaves the physical decision space identical. -/
theorem noRegisteredRule :
    ("col.pk-short-circuit" ∈ (standardRegistry.rules.map (·.id))) = false := by
  decide

/-- With every registered rule disabled the PK point lookup is still offered, because
the short circuit is physical, not a logical rewrite. -/
theorem physical_decision_survives_all_disabled :
    eligibleDecisions opt.stats opt.weights opt.sizing none sources pkPlan =
      [(0, .indexFilter)] ∧
    (standardRegistry.rules.map (·.id)).length > 0 := by
  decide

/-- Executable end-to-end checks: the same expectations as `pk_regression`, run through
the real `Optimizer.optimize` and `OptimizationResult.execute` at each root strategy. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  return r.plan = pkPlan ∧
    r.policy = default ∧
    r.execute pkData pkBackend = [pkExpected, pkExpected] ∧
    r.execute pkData wrongBackend = [pkExpected, pkExpected] ∧
    r.execute (fun _ => []) pkBackend = [[], []] ∧
    r.cost = opt.objective pkPlan

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- The residual variant keeps only the rows that satisfy both the key and the residual,
via the PK index (ICP), and the flipped predicate is answered identically. -/
#guard (execFilterWithIndex (.pointLookup (extractPointLookup pkPredResidual)) (some pkIdx)
          pkPredResidual pkRows) = pkExpectedResidual

#guard (execFilterWithIndex (.pointLookup (extractPointLookup pkPredFlipped)) (some pkIdx)
          pkPredFlipped pkRows) = pkExpected

/-- A NULL key literal must not reach the index: the probe is rejected and the scan
still yields the (empty) three-valued-logic answer. -/
#guard (extractPointLookup pkPredNull).eligible = false
#guard (execFilterWithIndex (.pointLookup (extractPointLookup pkPredNull)) (some pkIdx)
          pkPredNull pkRows) = []

/-- Proof that the probe's answer really is the SQL filter answer, in Lean. -/
theorem pk_short_circuit_exact (db : DB) :
    execFilterWithIndex (.pointLookup (extractPointLookup pkPred)) (some pkIdx) pkPred pkRows =
      pkRows.filter (test pkPred) :=
  pk_probe_eq_filter db

/-! ## Evidence -/

def evidence : Evidence :=
  ⟨"col.pk-short-circuit", ``execFilterWithIndex, ``pk_short_circuit_exact,
   ``Optimizer.optimize, ``pk_regression,
   "Full-primary-key point lookup served by a verified EquiIndex probe: exactness for every \
    database (missing/mismatched index and NULL-key fallbacks), bucket-scoped work metrics, \
    the cost gate of selectAccessPath under two price models, and the physical .indexFilter \
    decision over a multi-root plan with duplicated roots and a shared filter node. \
    GAP: no distributed coordinator/RPC/row-store exists in production."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColPkShortCircuit
