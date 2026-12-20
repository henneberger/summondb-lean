import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinPrune
open DAG Verification

private def rules := normalizationRules.filter (·.id == "predicate.empty") ++
  joinRules.filter (·.id == "join.reduce")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4]] else [[1], [4], [.null]]

private def input (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[.join kind p 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def outputSchema (kind : JoinKind) : Schema :=
  if kind == .inner then [.number, .number] else [.number]

private def expected (kind : JoinKind) : MultiRoot :=
  if kind == .anti then ⟨[.scan "lhs", .scan "rhs"], [0, 1, 0]⟩
  else ⟨[.values (outputSchema kind) [], .values [] [], .scan "rhs"], [0, 2, 0]⟩

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind p, sources, strategy,
    disabled := if enabled then [] else ["predicate.empty", "join.reduce"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ["predicate.empty", "join.reduce"].all
    (standardRegistry.rules.map (·.id)).contains = true := by decide

theorem sound :
    ["predicate.empty", "join.reduce"].all (standardRegistry.rules.map (·.id)).contains = true ∧
    (∀ (m : MultiRoot) (db : DB), (joinReduce.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), ((typedEmpty sources).run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => joinReduce.preserves db m,
    fun m db => (typedEmpty sources).preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def casesToPrune : List (JoinKind × Pred) :=
  [.inner, .semi, .anti].flatMap fun k => [(k, .const false), (k, .unknown)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : casesToPrune.all (fun (k, p) =>
    let pass := if k == .anti then joinReduce else typedEmpty sources
    let out := MultiRoot.step pass (input k p)
    out == expected k && out.validate sources == some [outputSchema k, [.number], outputSchema k]) =
    true := by decide

private def check (strategy : Strategy) (enabled : Bool) (k : JoinKind) (p : Pred) : Bool := Id.run do
  let some r := opt.optimize (request k p strategy enabled) | return false
  let rows := if k == .anti then data "lhs" else []
  let plan := if enabled then expected k else input k p
  let baseline := opt.objective (input k p)
  return r.plan == plan && r.execute data == [rows, data "rhs", rows] &&
    r.plan.validate sources == some [outputSchema k, [.number], outputSchema k] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard casesToPrune.all fun (k, p) => check .exact true k p
#guard casesToPrune.all fun (k, p) => check (.bounded 1) true k p
#guard casesToPrune.all fun (k, p) => check (.hep 1) true k p
#guard casesToPrune.all fun (k, p) => check .exact false k p
#guard Id.run do
  let some r := opt.optimize (request .anti (.const true) .exact true) | return false
  return r.plan == input .anti (.const true) && r.execute data == [[], data "rhs", []]

def evidence : Evidence :=
  ⟨"join.empty-prune", ``joinReduceRule, ``sound, ``Optimizer.optimize, ``regression,
   "FALSE and UNKNOWN inner, semi and anti joins over shared scans with repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinPrune
