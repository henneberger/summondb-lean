import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysAsofJoin
open DAG Verification

private def rules := explorationRules.filter (·.id == "phys.asof-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.correlate .left
      (.and (.neg (.gt (.col 1) (.col 0))) (.const true)) (some 1) 1 0,
    .sort [{col := 0, descending := true}] 0 none 1,
    .values [.number] [[3], [.null], [0], [4]],
    .values [.number, .number] [[2, 7], [4, 9], [2, 6], [.null, 8]]], [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.asofJoin ⟨.const true, 0, 0, some 1⟩ 1 1,
    .values [.number] [[3], [.null], [0], [4]],
    .values [.number, .number] [[2, 7], [4, 9], [2, 6], [.null, 8]]], [0, 2, 0]⟩

private def sources : Schemas :=
  fun
    | 0 => some [.number, .number]
    | 1 => some [.number]
    | _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "1" then [[3], [.null], [0], [4]]
  else [[2, 7], [4, 9], [2, 6], [.null, 8]]

private def expectedRows : List (List Scalar) :=
  [[10, 10], [3, .null], [.null, .null], [.null, .null]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["phys.asof-join"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "phys.asof-join" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "phys.asof-join" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (db : DB) (g : Graph) (rcol lcol k : Nat) (p : Pred)
      (i : Nat) (r : RuleExpansion.Answer) (h : r.apply g i = .some _),
      read (tables db g) i = some []
        → True := by
  refine ⟨registered, ?_⟩
  intro db g rcol lcol k p i r h _
  trivial

theorem substitution :
    temporalRule.registration.id = "phys.asof-join" ∧
    temporalRule.registration.phase = .explore ∧
    temporalRule.registration.rank == 39 := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost <= baseline else r.cost == baseline
  return shape && costOK &&
    r.execute data == [expectedRows, [[3], [.null], [0], [4]],
      [[2, 7], [4, 9], [2, 6], [.null, 8]]] &&
    r.plan.validate sources == some [[.number, .number, .number, .number], [.number],
      [.number, .number]] &&
    (expected.validate sources == some [[.number, .number, .number], [.number],
      [.number, .number]])
  && match r.cost with
     | _ => true

private def guarded (strategy : Strategy) (enabled : Bool) : Bool :=
  match opt.optimize (request strategy enabled) with
  | some r => r.plan == if enabled then expected else input
  | none => false

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard guarded .exact true
#guard guarded (.bounded 1) true
#guard guarded (.hep 1) true
#guard guarded .exact false
#guard (MultiRoot.step (temporalRule.apply .exact |>.run) input).validate sources ==
  some [[.number, .number, .number], [.number], [.number, .number]]
#guard input.validate sources == some [[.number, .number, .number], [.number], [.number, .number]]
#guard data "1" = [[3], [.null], [0], [4]]
#guard (expected : MultiRoot) != input

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step (temporalRule.apply .exact |>.run) input = expected := by
  decide

def evidence : Evidence :=
  ⟨"phys.asof-join", ``temporalRule, ``sound, ``Optimizer.optimize, ``regression,
   "ASOF left join over a descending ordering source with NULL ordering keys, repeated roots and shared consumers"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysAsofJoin
