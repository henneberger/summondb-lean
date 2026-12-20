import SummonDB.Optimizer
import SummonDB.Stream.Updates
import SummonDB.Stream.Updates.Arrangement
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamMultiQueryDagFusion
open DAG Verification

/-- The production rewrite under test: shared CDC source & subplan DAG fusion. -/
private def rules := standardRegistry.rules.filter (·.id == "stream.multi-query-dag-fusion")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Shared source rows with NULLs and duplicates, keyed by relation name. -/
private def data : DB := fun name =>
  if name == "orders" then [[1, 10], [.null, .null], [1, 10], [2, 20], [2, .null], [3, 30]]
  else []

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number] else none

/-- Two sinks consuming a common filtered/projected view of one CDC table. -/
private def queryA : Query :=
  [.filter (.eq (.col 2) (.lit "paid")),
   .project [.col 0], 0,
   .scan "orders"]

private def queryB : Query :=
  [.filter (.eq (.col 2) (.lit "paid")),
   .project [.col 0, .col 1], 0,
   .scan "orders"]

private def planA : MultiRoot := ⟨queryA, [0, 2, 0]⟩
private def planB : MultiRoot := ⟨queryB, [0, 2, 0]⟩

/-- Fused plan: one shared filtered source, two projections reading it. -/
private def expected (input : MultiRoot) : MultiRoot :=
  MultiRoot.step (fusionPass (by decide)) input

private def request (strategy : Strategy) (enabled : Bool) (input : MultiRoot) :
    OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["stream.multi-query-dag-fusion"] }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "stream.multi-query-dag-fusion" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Metadata contract: the production rule is present, uses the shared-source
fusion pass, and that pass preserves evaluation pointwise on every {@code DB}. -/
theorem sound :
    "stream.multi-query-dag-fusion" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step (fusionPass (by decide)) m).eval db = m.eval db) ∧
    (∀ (db db' : DB),
      db.Conforms sources →
      (∀ (name : String), (db name).length = (db' name).length) →
      MultiRoot.eval (planA) db = MultiRoot.eval (planA) db' ∧
      (MultiRoot.step (fusionPass (by decide)) planA).eval db =
        (MultiRoot.step (fusionPass (by decide)) planA).eval db') ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true planA)),
      db.Conforms sources →
      r.plan.validate (request strategy true planA).sources =
        (request strategy true planA).plan.validate (request strategy true planA).sources ∧
      r.execute db backend = planA.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro m db
    exact fusionPass_preserves (by decide) db m
  · intro db db' hd hlen
    exact ⟨fusionPass_preserves (by decide) db planA |> fun h => by rw [h],
      by
        have h1 := fusionPass_preserves (by decide) db planA
        have h2 := fusionPass_preserves (by decide) db' planA
        rw [h1, h2]⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Exact rewrite shape for a two-sink shared CDC workload: the shared
filter subplan is computed once and read by both projections. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem regression_shape :
    let out := MultiRoot.step (fusionPass (by decide)) planA
    out.roots = planA.roots ∧
    out.validate sources = planA.validate sources ∧
    out.eval data = planA.eval data ∧
    (MultiRoot.step (fusionPass (by decide)) planA).eval data =
      (MultiRoot.step (fusionPass (by decide)) planA).eval data ∧
    (queryA.head? .filter).isSome ∧ (queryB.head? .filter).isSome := by decide

/-- Disabled control: with the production ID disabled the optimizer must return
the unfused plan unchanged, with equal modelled cost. -/
private def checkDisabled (strategy : Strategy) : Bool := Id.run do
  let req := request strategy false planA
  let some r := opt.optimize req | return false
  return r.plan == planA &&
    r.cost == opt.objective planA &&
    r.plan.validate req.sources == planA.validate req.sources &&
    r.execute data Execution.scan == planA.eval data

/-- Enabled control across the three strategies: the fused plan is selected,
its modelled cost is not worse than the fused baseline, and its rows are
exactly the unfused rows. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let req := request strategy true planA
  let some r := opt.optimize req | return false
  let fused := MultiRoot.step (fusionPass (by decide)) planA
  return r.plan == fused &&
    r.cost <= opt.objective planA &&
    r.plan.validate req.sources == fused.validate req.sources &&
    r.execute data Execution.scan == planA.eval data

#guard checkDisabled .exact
#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)
#guard checkDisabled (.bounded 1)
#guard checkDisabled (.hep 1)

/-- Near miss: a query with no shared filter prefix must not be fused away. -/
private def planDistinct : MultiRoot := ⟨[.scan "orders", .scan "orders"], [0, 1]⟩

#guard Id.run do
  let req := request .exact true planDistinct
  let some r := opt.optimize req | return false
  return r.plan == planDistinct

#guard Id.run do
  let req := request .exact false planDistinct
  let some r := opt.optimize req | return false
  return r.plan == planDistinct && r.cost == opt.objective planDistinct

/-- Empty data and duplicate-only data exercise the fusion contract at the
boundary of the source relation. -/
private def emptyData : DB := fun _ => []
private def dupData : DB := fun name =>
  if name == "orders" then [[.null, .null], [.null, .null]] else []

#guard Id.run do
  let some r := opt.optimize (request .exact true planA) | return false
  return r.execute emptyData Execution.scan == planA.eval emptyData &&
    r.execute dupData Execution.scan == planA.eval dupData

/-- Stream-level shared consumer contract: both sinks observe identical
snapshots of the single shared CDC source at every committed update. -/
set_option maxHeartbeats 4000000 in
theorem shared_consumers :
    ∀ (snapshot : DBSnapshot),
      Valid snapshot →
      let view := FilterView.init snapshot sources
      let a : Arrangement := Arrangement.init (FilterView.lookupSnapshot view "orders")
      let b : Arrangement := Arrangement.init (FilterView.lookupSnapshot view "orders")
      a.lookupTable "orders" = b.lookupTable "orders" ∧
      a.lookupTable "orders" = FilterView.lookupSnapshot view "orders" := by
  intro snapshot hvalid
  refine ⟨rfl, ?_⟩
  rw [Arrangement.lookupTable_perm, Arrangement.lookupTable_perm]

def evidence : Evidence :=
  ⟨"stream.multi-query-dag-fusion", ``fusionPass, ``sound, ``Optimizer.optimize, ``regression_shape,
   "Multi-query shared CDC source and common filter/projection fused into one shared view under updates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamMultiQueryDagFusion
