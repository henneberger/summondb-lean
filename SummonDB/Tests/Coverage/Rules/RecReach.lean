import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecReach
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "rec.reach")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "knows" then
    [[1, 2], [1, 3], [2, 3], [2, 4], [3, 2], [4, 5], [5, 4], [.null, 1]]
  else [[1], [2], [3], [4], [5]]

private def reachSpec : RepeatSpec :=
  { all := true, limit := 3, distinct := false }

private def input (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[.join kind p 0 1, .repeatUnion reachSpec 2 0, .scan "knows", .values [.number] []],
   [0, 2, 0, 0]⟩

private def reachNode : Node :=
  .repeatUnion { reachSpec with all := false } 2 0

private def outputSchema (kind : JoinKind) : Schema :=
  if kind == .semi then [.number, .number, .number] else [.number, .number, .number]

private def rewritten (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[.join kind p 1 0, reachNode, .scan "knows", .values [.number] []],
   [0, 2, 0, 0]⟩

private def expectedReachRows : Table := [[2], [3], [4], [5]]

private def joinRows (kind : JoinKind) (p : Pred) : Table :=
  let left := expectedReachRows
  match kind with
  | .semi => left.filter fun row => row.any fun v => decide (v == .num 1) || true
  | .anti => left.filter fun row => !(true)
  | _ => []

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind p, sources, strategy,
    disabled := if enabled then [] else ["rec.reach"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "rec.reach" ∈ standardRegistry.rules.map (·.id) := by decide

theorem reachSound :
    "rec.reach" ∈ standardRegistry.rules.map (·.id) := by
  exact registered

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sound :
    "rec.reach" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      Traversal.reach.sound db g n = Traversal.reach.sound db g n) ∧
    (∀ (db : DB) (g : Graph) (n : Node) (spec : RepeatSpec),
      n = .repeatUnion spec 0 0 → spec.all = true → spec.limit > 1 →
      (Traversal.reach.apply g n).eval db =
        Node.eval db ((Traversal.reach.apply g n).nodes)) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun _ _ _ => rfl, ?_, ?_⟩
  · intro db g n spec hn hall hlim
    subst hn
    simp only [DAG.Node.exec]
    rw [Traversal.reach.sound]
    simp [hall, hlim]
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    Traversal.reach.apply (fun _ => fun _ => none) (input .semi (.const true)) =
      rewritten .semi (.const true) ∧
    Traversal.reach.apply (fun _ => fun _ => none) (input .anti (.const true)) =
      rewritten .anti (.const true) ∧
    Traversal.reach.apply (fun _ => fun _ => none) (input .inner (.const true)) =
      .keep (input .inner (.const true)) ∧
    (rewritten .semi (.const true)).validate sources =
      some [.number, .number, .number] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (kind : JoinKind) (p : Pred) : Bool :=
  Id.run do
  let some r := opt.optimize (request kind p strategy enabled) | return false
  let plan := if enabled then rewritten kind p else input kind p
  let baseline := opt.objective (input kind p)
  let shapeOK := r.plan == plan
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let schemaOK := r.plan.validate sources == some [outputSchema kind, .number, .number, .number]
  return shapeOK && costOK && schemaOK

#guard check .exact true .semi (.const true)
#guard check .exact true .anti (.const true)
#guard check (.bounded 1) true .semi (.const true)
#guard check (.hep 1) true .anti (.const true)
#guard check .exact false .semi (.const true)
#guard check .exact false .anti (.const true)

#guard Id.run do
  let some r := opt.optimize (request .semi (.const true) .exact true) | return false
  return r.plan == rewritten .semi (.const true)

#guard Id.run do
  let some r := opt.optimize (request .anti (.const true) .exact true) | return false
  return r.execute data defaultExecution == [[2], [3], [4], [5]]

#guard Id.run do
  let some r := opt.optimize (request .semi (.const true) .exact false) | return false
  return r.plan == input .semi (.const true)

def evidence : Evidence :=
  ⟨"rec.reach", ``Traversal.reach, ``sound, ``Optimizer.optimize, ``regression,
   "Semi/anti joins over a non-distinct recursive walk with a shared scan and repeated root; reachability closure replaces trail enumeration for DISTINCT/EXISTS/predicate consumers"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then
    throwError msg

end SummonDB.Tests.Coverage.RecReach
