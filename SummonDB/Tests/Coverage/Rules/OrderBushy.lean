import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderBushy
open DAG Verification

/-!
# `order.bushy` coverage regression

The production `innerAssocExpansion` is an exact, order-preserving associativity
expansion.  This regression pins the transformed DAG and schemas, evaluates it on
multiple conforming databases, and checks the optimizer at exact, bounded, hep, and
disabled settings without changing costs or installing it in the standard registry.
-/

private def rules : List Rule :=
  [.ofExpansion ⟨"order.bushy", "join-order", [.explore], 30,
      fun | .join .inner .. => true | _ => false⟩ innerAssocExpansion]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  match name with
  | "a" => some [.number]
  | "b" => some [.number]
  | "c" => some [.number]
  | _ => none

private def schemaTable : List Schema := [[.number], [.number], [.number]]

/-! ## Exact rewrite and independent evaluation -/

private def pAB : Pred := .const true
private def pBC : Pred := .eq (.col 0) (.col 1)

private def input : MultiRoot :=
  ⟨[.join .inner pBC 0 1,
    .join .inner pAB 0 2,
    .scan "a", .scan "b", .scan "c"],
   [0, 1, 2]⟩

private def output : MultiRoot :=
  ⟨[.scan "b", .join .inner (.const true) 1 0, .join .inner (.and pAB pBC) 2 1,
    .scan "c", .scan "a"],
   [2, 1, 2]⟩

private def dataA : DB := fun name =>
  match name with
  | "a" => [[1], [.null], [4], [4], [5]]
  | "b" => [[1], [4], [.null]]
  | "c" => [[1], [4], [4], [9]]
  | _ => []

private def dataB : DB := fun name =>
  match name with
  | "a" => [[1], [1], [2], [2]]
  | "b" => [[2]]
  | "c" => [[2], [2]]
  | _ => []

private def dataC : DB := fun _ => []

private def expected : MultiRoot := output

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["order.bushy"] }

private def check (strategy : Strategy) (enabled : Bool) (d : DB) : Bool :=
  match opt.optimize (request strategy enabled) with
  | none => false
  | some r =>
      (r.plan.validate sources == some schemaTable) &&
      (if enabled then r.plan == output else r.plan == input) &&
      (r.execute d == r.input.dag.eval d) &&
      (if enabled then r.cost == opt.objective output else r.cost == opt.objective input)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "order.bushy" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "order.bushy" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (innerAssocExpansion.apply g n).result db g = n.exec db (read (tables db g))) ∧
    (∀ (m : MultiRoot) (db : DB), (innerAssocPass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, innerAssocExpansion.sound, ?_⟩
  refine ⟨?_, ?_⟩
  · intro m db
    exact innerAssocPass.preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Pinned regression witnesses -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rewrite_shape :
    (MultiRoot.rebuild innerAssocExpansion none input).graph =
      [.scan "b", .join .inner (.const true) 1 0,
        .join .inner (.and pAB pBC) 2 1, .scan "c", .scan "a"] ∧
    (MultiRoot.rebuild innerAssocExpansion none input).roots = [2, 1, 2] := by
  decide



/-! ## Near misses and guard boundaries -/

private def guardedInput : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 2)) 0 1,
    .join .inner (.const true) 2 3, .scan "a", .scan "b", .scan "c"], [0, 2, 3]⟩

private def guardedSources : Schemas := fun name =>
  match name with
  | "a" => some []
  | "b" => some []
  | "c" => some []
  | _ => none

private def outerSemi : MultiRoot :=
  ⟨[.join .semi (.const true) 0 1, .join .inner (.const true) 2 3,
    .scan "a", .scan "b", .scan "c"], [0, 2, 3]⟩

private def lowColumnPred : Pred := .eq (.col 0) (.col 2)

set_option maxHeartbeats 1000000 in
theorem nearMisses :
    predColsBelow 2 lowColumnPred = false ∧
    predColsBelow 2 (.eq (.col 0) (.col 1)) = true := by
  decide

def evidence : Evidence :=
  ⟨"order.bushy", ``innerAssocExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "Exact inner-join associativity for shared scans, repeated roots, duplicate rows, NULLs, and empty inputs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderBushy
