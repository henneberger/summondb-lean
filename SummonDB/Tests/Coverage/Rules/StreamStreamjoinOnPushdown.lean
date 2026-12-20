import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamStreamjoinOnPushdown
open DAG Verification

private def rules := streamCandidateRules.filter (·.id == "stream.streamjoin-on-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def pGt4 : Pred := .gt (.col 0) (.lit 4)
private def pEq01 : Pred := .eq (.col 0) (.col 1)

private def joinSeed : Node := .scan "vendors"

private def input : MultiRoot :=
  ⟨[.join .inner (.and pGt4 pEq01) 0 1, joinSeed, .scan "items"], [0, 2, 0]⟩

private def pushed : MultiRoot :=
  ⟨[.join .inner pEq01 0 1, .filter pGt4 0, joinSeed, .scan "items"], [0, 3, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4], [5], [6]] else [[1], [4], [6]]

private def expectedRows (strategy : Strategy) (enabled : Bool) : List Table :=
  if enabled then
    [ [[1], [4], [6]], [[1], [.null], [4], [4], [5], [6]] ]
  else
    [ [[1], [4], [4], [6]], [[1], [.null], [4], [4], [5], [6]] ]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources,
    strategy := strategy,
    disabled := if enabled then [] else ["stream.streamjoin-on-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "stream.streamjoin-on-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem substitution :
    (match input.nodes with
     | .join .inner (.and p q) i j => p = pGt4 ∧ q = pEq01 ∧ i = 0 ∧ j = 1
     | _ => False) ∧
    (match pushed.nodes with
     | .filter p 0 :: .join .inner q 0 1 :: _ => p = pGt4 ∧ q = pEq01
     | _ => False) := by decide

theorem sound :
    "stream.streamjoin-on-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (onPushRule.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => onPushRule.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step onPushRule input = ⟨pushed.nodes, input.roots⟩ ∧
    (MultiRoot.step onPushRule input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape :=
    if enabled then r.plan == pushed else r.plan == input
  let rows := expectedRows strategy enabled
  let costOK :=
    if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == rows &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false

#guard onPushRule.apply [.join .inner (.and pGt4 pEq01) 0 1, joinSeed, .scan "items"] 0 =
  ⟨[.join .inner pEq01 0 1, .filter pGt4 0], 0⟩

#guard onPushRule.apply [.join .inner (.and pEq01 pGt4) 0 1, joinSeed, .scan "items"] 0 =
  ⟨[.join .inner pGt4 0 1, .filter pEq01 0], 0⟩

#guard onPushRule.apply [.join .inner (.and pGt4 pEq01) 0 1, joinSeed, .scan "items"] 1 =
  .keep (.join .inner (.and pGt4 pEq01) 0 1)

#guard Id.run do
  let data' : DB := fun _ => []
  let some r := opt.optimize (request .exact true)
    | return false
  return r.execute data' == [[], []] && r.plan == pushed

#guard Id.run do
  let data' : DB := fun name =>
    if name == "items" then [[.null], [.null], [1]] else [[.null], [1]]
  let some r := opt.optimize (request (.bounded 1) true)
    | return false
  return r.execute data' == [[[.null], [1]], [[.null], [.null], [1]]]

#guard Id.run do
  let some r := opt.optimize (request .hep 1 false) | return false
  return r.plan == input

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan.validate sources == some [[.number], [.number], [.number]]

def evidence : Evidence :=
  ⟨"stream.streamjoin-on-pushdown", ``onPushRule, ``sound, ``Optimizer.optimize, ``regression,
   "Streaming inner join ON conjunct pushed onto the left input with repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamStreamjoinOnPushdown
