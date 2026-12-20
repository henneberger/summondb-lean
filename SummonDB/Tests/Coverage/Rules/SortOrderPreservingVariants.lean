import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortOrderPreservingVariants
open DAG Verification

private def rules := explorationRules.filter (·.id == "sort.order-preserving-variants")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def key : SortKey := ⟨0, .asc⟩

private def input : MultiRoot :=
  ⟨[.sort [key] 0 none 0, .exchange .single 0, .scan "events"], [0]}⟩

private def expected : MultiRoot :=
  ⟨[.sortExchange .single [key] 0, .scan "events"], [0]}⟩

private def data : DB := fun _ => [[3], [.null], [1], [1], [2]]

private def expectedRows : Table := [[1], [1], [2], [3], [.null]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["sort.order-preserving-variants"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "sort.order-preserving-variants" ∈ standardRegistry.rules.map (·.id) := by decide

theorem candidate_substitution :
    sortPreservingExchangeRule.apply (fun _ => some (.exchange .single 0)) 0 =
      .keep (.sortExchange .single [key] 0) ∧
    sortPreservingExchangeRule.apply (fun _ => some (.exchange (.hash [0]) 0)) 0 =
      .keep (.sortExchange (.hash [0]) [key] 0) ∧
    sortPreservingExchangeRule.apply (fun _ => some (.scan "events")) 0 =
      .keep (.sort [key] 0 none 0) ∧
    sortPreservingExchangeRule.apply (fun _ => some (.sort [key] 1 none 0)) 0 =
      .keep (.sort [key] 0 none 0) := by decide

theorem sound :
    "sort.order-preserving-variants" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (d : DB) (g : Graph) (n : Node),
      Node.exec d (sortPreservingExchangeRule.apply g n) = Node.exec d n) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro d g n
    exact sortPreservingExchangeRule.sound d g n
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step sortPreservingExchangeRule input = expected ∧
    expected.validate (request .exact true).sources = some [[.number]] ∧
    expected.eval data = [expectedRows] ∧
    MultiRoot.step sortPreservingExchangeRule input |> MultiRoot.eval data = [expectedRows] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expectedRows] &&
    r.plan.validate (request strategy enabled).sources == some [[.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.cost < opt.objective input

#guard (sortPreservingExchangeRule.apply (fun _ => some (.exchange (.hash [0]) 0)) 0) ==
  .keep (.sortExchange (.hash [0]) [key] 0)

def evidence : Evidence :=
  ⟨"sort.order-preserving-variants", ``sortPreservingExchangeRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "SortExchange substitution for a full ordering over an exchange with repeated roots, a shared scan, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortOrderPreservingVariants
