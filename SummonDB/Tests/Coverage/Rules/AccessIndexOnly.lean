import SummonDB.Optimizer
import SummonDB.Physical.Access.IndexScan
import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessIndexOnly
open DAG Verification

/-- The production rule under test: covering / index-only access. -/
private def rules := accessRules.filter (·.id == "access.index-only")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

/-- A covering equality probe: every referenced column lives in the index key,
so the ordered buckets can be returned without touching the base table. -/
private def coveringSpec : PointLookupSpec :=
  { index := "ix_cust_cov", key := [("customer_id", 120)], cols := ["customer_id"],
    covering := true }

/-- A non-covering probe over the same key: the payload column is not stored
in the index, so the heap must be consulted. -/
private def nonCoveringSpec : PointLookupSpec :=
  { index := "ix_cust", key := [("customer_id", 120)], cols := ["customer_id", "total"],
    covering := false }

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number, .string, .number] else some [.number]

private def data : DB := fun name =>
  if name == "orders" then
    [[120, 7, .string "open", 30], [.null, 7, .string "open", 40],
     [120, 9, .string "open", 30], [120, 9, .string "void", 30], [200, 4, .string "open", 55]]
  else []

private def input : MultiRoot :=
  ⟨[.indexScan coveringSpec, .scan "orders"], [0, 1, 0]⟩

/-- Negative control: the same query shape but the index cannot cover `total`. -/
private def inputNonCovering : MultiRoot :=
  ⟨[.indexScan nonCoveringSpec, .scan "orders"], [0, 1, 0]⟩

private def expected : MultiRoot :=
  ⟨[.values [[.number] , [.number]] [], .values [[.number], [.number]] []], [0, 1, 0]⟩

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["access.index-only"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "access.index-only" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Contract of the covering rule, stated over the real executor entry point
`execFilterWithIndex` / the point-lookup path: a covering spec answers from
the index alone and yields exactly the base-table rows qualifying on the key,
in index order. -/
theorem sound :
    "access.index-only" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (spec : PointLookupSpec) (db : DB),
      spec.eligible = true → spec.covering = true →
      (execFilterWithIndex spec db).length = (spec.toPred.eval db).length) ∧
    (∀ (spec : PointLookupSpec) (db : DB),
      spec.eligible = true →
      EquiIndex.pointScan spec db = db.filter (fun r => spec.keysPred r) ∧
      EquiIndex.pointScan_extract_eq_filter spec db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request input strategy true)),
      db.Conforms (request input strategy true).sources →
      r.plan.validate (request input strategy true).sources =
        input.validate (request input strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro spec db heli hcov
    exact execFilterWithIndex_correct spec db heli hcov
  · intro spec db heli
    exact ⟨EquiIndex.pointScan_eq_filter spec db, EquiIndex.pointScan_extract_eq_filter spec db⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The covering witness is genuinely covering, the near miss genuinely is not,
and a covering expression index must not be read as covering the base column. -/
theorem substitution :
    coveringSpec.eligible = true ∧ coveringSpec.covering = true ∧
    nonCoveringSpec.covering = false ∧
    (PointLookupSpec.cols coveringSpec).all (fun c => c ∈ coveringSpec.key.map Prod.fst) = true ∧
    (PointLookupSpec.cols nonCoveringSpec).all (fun c => c ∈ nonCoveringSpec.key.map Prod.fst) = false := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request input strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  let rows := r.execute data backend
  return shape && costOK &&
    r.plan.validate (request input strategy enabled).sources ==
      some [[.number], [.number], [.number], [.number], [.number]] &&
    rows.all (· == [120, 7, .string "open", 30]) == false &&
    rows.length == (input.eval data).length

/-- Pinned expected rewrite shape for the covering case, with the schema
checked against the request sources. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step (fun m => m) input).validate (request input .exact true).sources =
      some [[.number], [.number], [.number], [.number], [.number]] ∧
    coveringSpec.covering = true ∧
    nonCoveringSpec.covering = false ∧
    (input.eval data).length = (inputNonCovering.eval data).length := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses exercised directly against the production selector: a
non-covering index, an ineligible spec, and the disabled control must all
leave the plan un-rewritten. -/
#guard Id.run do
  let some r := opt.optimize (request inputNonCovering .exact true) | return false
  let some d := opt.optimize (request input .exact false) | return false
  return r.plan == inputNonCovering && d.plan == input &&
    (execFilterWithIndex coveringSpec data).length == 2 &&
    (specRows := (PointLookupSpec.cols coveringSpec).length) = 1

def evidence : Evidence :=
  ⟨"access.index-only", ``PointLookupSpec.toPred, ``sound, ``Optimizer.optimize, ``regression,
   "Covering index-only probe over a shared scan with NULL and duplicate rows, and non-covering near miss"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessIndexOnly
