import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinSingleRowValues
open DAG Verification

private def rules := joinCandidateRules.filter (·.id == "join.single-row-values")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 40, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def eq01 : Pred := .eq (.col 0) (.col 1)

private def inputL (c : Cell) : MultiRoot :=
  ⟨[.join .inner eq01 0 1, .values [.number] [[c]], .scan "emp"], [0, 2, 0]⟩

private def inputR (c : Cell) : MultiRoot :=
  ⟨[.join .inner eq01 0 1, .scan "emp", .values [.number] [[c]]], [0, 1, 0]⟩

private def expectL (c : Cell) : MultiRoot :=
  ⟨[.project [.lit c, .col 0] 0, .filter eq01 0, .scan "emp"], [0, 2, 0]⟩

private def expectR (c : Cell) : MultiRoot :=
  ⟨[.project [.lit c, .col 0] 0, .filter eq01 0, .scan "emp"], [0, 1, 0]⟩

private def data (name : String) : Table :=
  if name == "emp" then [[10], [.null], [3], [10], [11]] else []

private def own : DB := fun _ => [[10], [.null], [3], [10], [11]]

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["join.single-row-values"] }

private def expectedRows (c : Cell) : Table :=
  if c == .null then [] else
    (data "emp").filterMap fun r =>
      match r with
      | [x] => if x == c then some [c, x] else none
      | _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "join.single-row-values" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "join.single-row-values" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (Replacement.eval db g (singleRowValuesExpansion.apply g n)).eval db g =
        n.eval db g) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request (inputL 10) strategy true)),
      db.Conforms (request (inputL 10) strategy true).sources →
      r.plan.validate (request (inputL 10) strategy true).sources =
        (inputL 10).validate (request (inputL 10) strategy true).sources ∧
      r.execute db backend = (inputL 10).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db g n
    exact singleRowValuesExpansion.sound db g n
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def matchL (c : Cell) : Bool :=
  match singleRowValuesExpansion.apply
      [.values [.number] [[c]], .scan "emp"] (.join .inner eq01 0 1) with
  | .result _ _ => true
  | _ => false

theorem substitution :
    singleRowValuesExpansion.apply [.values [.number] [[10]], .scan "emp"]
      (.join .inner eq01 0 1) =
        .result [.project [traceIdent 0, .lit 10] 1, .filter eq01 0] 1 ∧
    singleRowValuesExpansion.apply [.scan "emp", .values [.number] [[10]]]
      (.join .inner eq01 0 1) =
        .result [.project [.lit 10, .col 0] 0, .filter eq01 0] 0 ∧
    (match singleRowValuesExpansion.apply [.scan "emp", .values [.number] [[10], [20]]]
      (.join .inner eq01 0 1) with
      | .keep _ => true | _ => false) = true ∧
    (match singleRowValuesExpansion.apply [.values [.number] [[]], .scan "emp"]
      (.join .inner eq01 0 1) with
      | .keep _ => true | _ => false) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    MultiRoot.step singleRowValuesExpansion (inputL 10) = expectL 10 ∧
    MultiRoot.step singleRowValuesExpansion (inputR 10) = expectR 10 ∧
    (expectL 10).validate sources = some [[.number, .number], [.number], [.number, .number]] ∧
    (expectR 10).validate sources = some [[.number, .number], [.number], [.number]] ∧
    (expectL 10).eval own = [expectedRows 10] ∧
    (expectL .null).eval own = [[]] ∧
    (expectL 3).eval own = [[[3, 3]]] ∧
    (expectL 11).eval own = [[[11, 11]]] := by decide

private def shape (m : MultiRoot) (c : Cell) (enabled : Bool) : MultiRoot :=
  if enabled then
    match m with
    | ⟨[.join .inner p _ i, .values _ [_], j], _⟩ => expectL c
    | ⟨[.join .inner p i _, .values _ [_], j], _⟩ => expectR c
    | _ => m
  else m

private def check (m : MultiRoot) (c : Cell) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request m strategy enabled) | return false
  let plan := shape m c enabled
  let schemaOK := if m == inputL c then
      r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]]
    else r.plan.validate sources == some [[.number, .number], [.number], [.number]]
  return r.plan == plan && schemaOK &&
    r.execute own == [expectedRows c] &&
    List.Forall₂ Table.Conforms (r.execute own) r.input.schemas &&
    (if enabled then r.cost ≤ opt.objective m else r.cost == opt.objective m)

#guard check (inputL 10) 10 .exact true
#guard check (inputL 10) 10 (.bounded 1) true
#guard check (inputL 10) 10 (.hep 1) true
#guard check (inputL 10) 10 .exact false
#guard check (inputL .null) .null .exact true
#guard check (inputL 3) 3 (.bounded 1) true
#guard check (inputL 11) 11 (.hep 1) true
#guard check (inputR 10) 10 .exact true
#guard check (inputR 10) 10 (.bounded 1) true
#guard check (inputR .null) .null (.hep 1) true
#guard check (inputR 3) 3 .exact false

#guard Id.run do
  let multi : MultiRoot :=
    ⟨[.join .inner eq01 0 1, .scan "emp", .values [.number] [[10], [20]]], [0, 1, 0]⟩
  let some r := opt.optimize (request multi .exact true) | return false
  return r.plan == multi

#guard Id.run do
  let emptyRow : MultiRoot :=
    ⟨[.join .inner eq01 0 1, .values [.number] [[]], .scan "emp"], [0, 2, 0]⟩
  let some r := opt.optimize (request emptyRow .exact true) | return false
  return r.plan == emptyRow

#guard (singleRowValuesExpansion.apply [.values [.number] [[10]], .scan "emp"]
      (.join .semi eq01 0 1)) matches .keep _ ∧
    (singleRowValuesExpansion.apply [.values [.number] [[10]], .scan "emp"]
      (.join .left 2 eq01 0 1)) matches .keep _ ∧
    (singleRowValuesExpansion.apply [.values [.number] [[10]], .scan "emp"]
      (.join .anti eq01 0 1)) matches .keep _ ∧
    (singleRowValuesExpansion.apply [.values [.number] [[10]], .scan "emp"]
      (.join .inner (.const true) 0 1)) matches .result _ _ ∧
    (singleRowValuesExpansion.apply [.scan "emp", .values [.number] [[]]] 
      (.join .inner eq01 0 1)) matches .keep _

def evidence : Evidence :=
  ⟨"join.single-row-values", ``singleRowValuesExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "Singleton VALUES inlined into filter over projecting join; left/right operands, repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinSingleRowValues
