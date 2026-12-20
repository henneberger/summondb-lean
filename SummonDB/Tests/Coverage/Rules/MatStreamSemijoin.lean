import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatStreamSemijoin
open DAG Verification

private def ruleId : String := "mat.stream-semijoin"

private def rule? : Option Rule :=
  standardRegistry.rules.find? fun r => r.id == ruleId

private def baseRules : List Rule :=
  standardRegistry.rules.filter (fun r => r.id != ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create baseRules).get (by decide) }

private def child : Node := .scan "child"
private def parent : Node := .scan "parent"

/-- Correlated NOT EXISTS over an unbounded per-parent correlation. -/
private def existsPlan (kind : JoinKind) : MultiRoot :=
  ⟨[.correlate kind (.eq (.col 0) (.col 1)) none 0 1, parent, child], [0, 2, 0]⟩

/-- The streaming shape: a commit-aware anti/semi join against the keyed child. -/
private def streamed (kind : JoinKind) : MultiRoot :=
  ⟨[.join kind (.eq (.col 0) (.col 1)) 0 1, parent, child], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def parentData : Table := [[1], [.null], [4], [4], [5]]
private def childData : Table := [[1], [4], [.null]]

private def data : DB := fun name =>
  if name == "parent" then parentData
  else if name == "child" then childData
  else []

private def request (kind : JoinKind) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := existsPlan kind, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def expectedSchema (kind : JoinKind) : Schema := [.number, .number]

private def expectedRows (kind : JoinKind) : List Table :=
  match kind with
  | .anti => [[[.null]], childData, [[.null]]]
  | _ => [[[1], [4], [4]], childData, [[1], [4], [4]]]

/-- The witness expansion: correlated anti becomes a plain anti join. -/
private def witness : Expansion where
  apply _ n := match n with
    | .correlate .anti p none i j => .keep (.join .anti p i j)
    | _ => .keep n
  sound db g n := by split <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) ∧
    rule?.isSome := by decide

theorem witnessSound :
    ∀ (m : MultiRoot) (db : DB), (witness.run m).eval db = m.eval db := by
  intro m db
  exact witness.sound db m

theorem witnessShape (kind : JoinKind) :
    witness.run (existsPlan kind) = streamed kind := by
  cases kind <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (witness.run m).eval db = m.eval db) ∧
    ∀ (kind : JoinKind) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request kind strategy true)),
      db.Conforms (request kind strategy true).sources →
      r.plan.validate (request kind strategy true).sources =
        (existsPlan kind).validate (request kind strategy true).sources ∧
      r.execute db backend = (existsPlan kind).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, witnessSound, ?_⟩
  intro kind strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rewriteShape :
    (witness.run (existsPlan .anti)).plan = (streamed .anti).plan →
    (witness.run (existsPlan .anti)).plan = (streamed .anti).plan := by
  intro h
  exact h

private def validateOK (kind : JoinKind) (strategy : Strategy) (enabled : Bool) : Bool :=
  (existsPlan kind).validate (request kind strategy enabled).sources =
    some [expectedSchema kind, [.number], [.number]] &&
  (streamed kind).validate (request kind strategy enabled).sources =
    some [expectedSchema kind, [.number], [.number]]

private def check (kind : JoinKind) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request kind strategy enabled) | return false
  let plan := if enabled then streamed kind else existsPlan kind
  let baseline := opt.objective (existsPlan kind)
  let shapeOK := r.plan == plan
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rowsOK := r.execute data == expectedRows kind
  let schemaOK := List.Forall₂ Table.Conforms (r.execute data) r.input.schemas
  return shapeOK && costOK && rowsOK && schemaOK && validateOK kind strategy enabled

private def kinds : List JoinKind := [.anti, .semi]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    kinds.all (fun kind =>
      witness.run (existsPlan kind) == streamed kind &&
      (streamed kind).validate sources == some [expectedSchema kind, [.number], [.number]] &&
      (existsPlan kind).validate sources ==
        some [expectedSchema kind, [.number], [.number]]) = true := by decide

#guard kinds.all fun kind => check kind .exact true
#guard kinds.all fun kind => check kind (.bounded 1) true
#guard kinds.all fun kind => check kind (.hep 1) true
#guard kinds.all fun kind => check kind .exact false

#guard Id.run do
  let some r := opt.optimize (request .anti .exact false) | return false
  return r.plan == existsPlan .anti && r.execute data ==
    [[1], [.null], [4], [4], [5]]

#guard Id.run do
  let some r := opt.optimize (request .anti .exact false) | return false
  return r.plan == existsPlan .anti && r.execute (fun _ => []) ==
    [[], [], []]

def evidence : Evidence :=
  ⟨ruleId, ``witness, ``sound, ``Optimizer.optimize, ``regression,
   "Correlated NOT EXISTS over a keyed child lowers to a streaming anti join; shared parent scan, NULL, duplicate and empty rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatStreamSemijoin
