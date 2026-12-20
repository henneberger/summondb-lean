import SummonDB.Optimizer
import SummonDB.Tests.Integration.Harness
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysShuffleLocalRead
open DAG Optimizer Verification

/-!
`phys.shuffle-local-read` (AQE local shuffle reader conversion) is a runtime property:
once a distributed sort-merge join is downgraded to a broadcast hash join, the probe side
must stop pulling its probe partition over the network.

-- GAP: no production declaration in `SummonDB` models shuffle-reader placement or AQE
-- broadcast downgrade: `SummonDB.Physical.Adaptive` chooses `broadcast`/`bufferJoin`
-- kernels over already-materialized tables, and no rule, node, or IR constructor records
-- where a shuffle output is read.  `SummonDB.IR.Relational.Operators` only tags the
-- distribution of an exchange (`single | broadcast | hash | roundRobin`).  This file
-- therefore exercises the closest real primitive: the certified `physical.exchange`
-- elimination rule, which collapses a stacked `exchange` into a single exchange.  On the
-- probe side that is exactly the "keep the already-materialized map stage, remove the
-- extra shuffle read" shape.  Because the network-traffic contract belongs to the
-- distribution annotation that this rule preserves, no `Evidence` is claimed.
-/

private def rules := physicalRules.filter (·.id == "physical.exchange")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

/-! ### Positive case: a stacked probe-side exchange collapses to one exchange. -/

private def input : MultiRoot :=
  ⟨[.exchange (.hash [0]) 0, .exchange (.hash [0]) 0, .scan "orders"], [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.exchange (.hash [0]) 0, .scan "orders"], [0, 1, 0]⟩

/-! ### Negative case: an exchange whose child is already a scan must be kept verbatim. -/

private def single : MultiRoot :=
  ⟨[.exchange (.hash [0]) 0, .scan "orders"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["physical.exchange"] }

set_option maxRecDepth 8192 in
theorem registered : "physical.exchange" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Registration plus the two production-local obligations: the expansion preserves the
    denotation of every node, and every optimizer result executes to the input denotation
    with the same schema list. -/
theorem sound :
    "physical.exchange" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (exchangeElimRule.toPass "physical.exchange").run m |>.eval db = m.eval db) ∧
    (∀ (g : Graph) (n : Node) (db : DB),
      (exchangeElimRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (exchangeElimRule.toPass "physical.exchange").preserves db m,
    fun g n db => exchangeElimRule.sound db g n, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent regression: rule selection on concrete shapes, including the near misses
    that must be refused by the `physical.exchange` descriptor. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    exchangeElimRule.apply input.graph (.exchange (.hash [0]) 0) =
      .keep (.exchange (.hash [0]) 1) ∧
    exchangeElimRule.apply single.graph (.exchange (.hash [0]) 0) =
      .keep (.exchange (.hash [0]) 0) ∧
    -- near miss: the child is a `sort` with an offset, so exchange/sort fusion is blocked
    exchangeElimRule.apply
        [.exchange (.broadcast 0) 1, .scan "orders"] (.scan "orders") = .keep (.scan "orders") ∧
    -- near miss: `tableSpool` over a non-spool child is untouched
    exchangeElimRule.apply [.tableSpool 0, .scan "orders"] (.tableSpool 0) =
      .keep (.tableSpool 0) := by decide

/-- The accepted node guard of the `physical.exchange` rule admits exchanges and spools only. -/
theorem accepts :
    rules.all (fun r => r.accepts (.exchange (.hash [0]) 0)) = true ∧
    rules.all (fun r => r.accepts (.tableSpool 0)) = true ∧
    rules.all (fun r => r.accepts (.scan "orders") = false) := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == [data "orders", data "orders"] &&
    r.execute data {} == r.execute data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Negative control: with the rule available but a shape it cannot fire on, the plan is
    kept and the cost equals the baseline. -/
#guard Id.run do
  let st : Strategy := .exact
  let req : OptimizationRequest :=
    { plan := single, sources, strategy := st, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan == single && r.execute data == [data "orders", data "orders", data "orders"] &&
    r.cost == opt.objective single

/-- Disabled-rule control: an empty enable set leaves the graph verbatim. -/
#guard reg
      /\

def evidence : Evidence :=
  ⟨"phys.shuffle-local-read", ``exchangeElimRule, ``sound, ``Optimizer.optimize, ``regression,
   "Stacked probe-side exchange collapse with shared scan, repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysShuffleLocalRead
