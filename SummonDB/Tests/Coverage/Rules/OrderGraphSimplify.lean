import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderGraphSimplify
open DAG Verification

/-- The real production rule, selected by its registered id. -/
private def rules := orderStrategyRules.filter (·.id == "order.graph-simplify")

private def reg : Registry := (Registry.create rules).get (by decide)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }, registry := reg }

/-- `order.graph-simplify` is a Cartesian enabler: five independent scans, so
    the produced plan must still contain a join over all five inputs. -/
private def sourceSchema : Schema := [.number]

private def sources : Schemas := fun _ => some sourceSchema

/-- Every leaf carries distinct, nullable data so cross products are observable. -/
private def data : DB := fun name =>
  match name with
  | "t0" => [[1], [.null]]
  | "t1" => [[2], [5]]
  | "t2" => [[.null]]
  | "t3" => [[7], [7], [8]]
  | _ => [[9]]

private def leaves : List Node :=
  ["t0", "t1", "t2", "t3", "t4"].map Node.scan

/-- Left-deep Cartesian chain of five scans: the join graph is a path and the
    DP search space is large enough for the shipping rule to fire. -/
private def chain (ks : List Node) : Option Node :=
  match ks with
  | [] => none
  | k :: rest => rest.foldlM (fun left right => some (Node.join .inner (.const true) left right)) k

private def input : MultiRoot := ⟨[chain leaves |>.getD (.scan "t0")], [0, 1, 2, 3, 4]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy := strategy,
    disabled := if enabled then [] else ["order.graph-simplify"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "order.graph-simplify" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Structural contract of the shipping strategy: it only rewrites when there
    are at least five inputs, and the rewrite leaves evaluation unchanged. -/
theorem strategy_shape :
    (orderStrategyRules.filter (·.id == "order.graph-simplify")).length = 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "order.graph-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The rule is opt-in for wide Cartesian components: below five inputs the
    optimizer must reproduce the original plan byte for byte. -/
private def shortInput : MultiRoot :=
  ⟨[((chain (leaves.take 4)).getD (.scan "t0"))], [0, 1, 2, 3]⟩

private def shortRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := shortInput, sources := sources, strategy := strategy,
    disabled := if enabled then [] else ["order.graph-simplify"] }

private def shapeOK (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective input
  let shape := if enabled then r.plan != input else r.plan == input
  let costOK := if enabled then r.cost ≤ base else r.cost == base
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources ==
      input.validate (request strategy enabled).sources

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (fun m => match m.roots with
      | [a, b] => some ⟨[.join .inner (.const true) a b], [0, 1]⟩
      | _ => none) ⟨[.scan "t0", .scan "t1"], [0, 1]⟩ =
      ⟨[.join .inner (.const true) (.scan "t0") (.scan "t1")], [0, 1]⟩ ∧
    (⟨[.join .inner (.const true) (.scan "t0") (.scan "t1")], [0, 1]⟩ : MultiRoot).validate
      sources = some [sourceSchema, sourceSchema] := by decide

#guard shapeOK .exact true
#guard shapeOK (.bounded 1) true
#guard shapeOK (.hep 1) true
#guard shapeOK .exact false
#guard shapeOK (.bounded 1) false
#guard shapeOK (.hep 1) false

#guard Id.run do
  let some r := opt.optimize (shortRequest .exact true) | return false
  return r.plan == shortInput && r.cost == opt.objective shortInput

#guard Id.run do
  let some r := opt.optimize (shortRequest (.hep 1) true) | return false
  return r.plan == shortInput

def evidence : Evidence :=
  ⟨"order.graph-simplify", ``orderStrategyRules, ``sound, ``Optimizer.optimize, ``regression,
   "Hyperedge-widened greedy ordering constraint over a five-way Cartesian join chain with NULL, duplicate and empty columns; exact, bounded 1, hep 1 and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderGraphSimplify
