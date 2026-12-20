import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderBushy
open DAG Verification

/-!
# `order.bushy` coverage regression

`order.bushy` is the registered exact inner-join associativity expansion
`innerAssocExpansion`: `(A ⋈_p B) ⋈_q C → A ⋈_{p ∧ q} (B ⋈_true C)` whenever `A` and `B`
carry certified uniform row widths and `p` only references columns of `A ⋈ B`.

The rule is located in `standardRegistry` by ID (contributed by `joinOrderCandidateRules`),
isolated by disabling every other registered rule, and exercised through the real
`Optimizer.optimize` at `.exact`, `.hep 1` and disabled. The transformed
DAG, roots and schemas are pinned against an independent explicit expected table for
shared scans, repeated roots, duplicate rows, NULLs and empty data, and the exact
optimizer's cost is compared against the input's cost.
-/

/-! ## Registry isolation -/

/-- Every registered rule except `order.bushy` is disabled. -/
private def disabled : List String :=
  (standardRegistry.rules.map (·.id)).filter (· != "order.bushy")

private def opt : Optimizer :=
  { stats := { rows := fun name =>
      match name with
      | "a" => 10
      | "b" => 4
      | "c" => 4
      | _ => 1 },
    registry := standardRegistry }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "order.bushy" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Concrete ternary-join regression -/

/-- Cross product of projected `a` (width 1) with projected `b` (width 1), joined to `c`
with predicate `a.0 = b.0`. Wrapping `a` and `b` in `.project [.col 0]` gives them
certified uniform row width 1 for `rowWidthProperty`. -/
private def input : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 5,
    .join .inner (.const true) 0 2,
    .project [.col 0] 0, .scan "a",
    .project [.col 0] 0, .scan "b",
    .scan "c"],
   [0, 3, 0, 1]⟩

/-- Expected associativity shape `a ⋈_{true ∧ a.0 = b.0} (b ⋈_true c)`, with root offsets
re-preserving order, count and the duplicate root. -/
private def output : MultiRoot :=
  ⟨[.join .inner (.and (.const true) (.eq (.col 0) (.col 1))) 2 0,
    .join .inner (.const true) 3 5,
    .join .inner (.const true) 0 2,
    .project [.col 0] 0, .scan "a",
    .project [.col 0] 0, .scan "b",
    .scan "c"],
   [0, 4, 0, 2]⟩

private def sources : Schemas := fun name =>
  match name with
  | "a" => some [.number]
  | "b" => some [.number]
  | "c" => some [.number]
  | _ => none

private def schemaTable : List Schema :=
  [[.number, .number, .number], [.number], [.number, .number, .number], [.number, .number]]

private def data : DB := fun name =>
  match name with
  | "a" => [[1], [2], [.null], [2]]
  | "b" => [[1], [2], [.null]]
  | "c" => [[1], [2], [2]]
  | _ => []

/-- Independent hand-computed output including the repeated third root. -/
private def expected : List Table :=
  [[[1, 1, 1], [1, 1, 2], [1, 1, 2],
    [2, 2, 1], [2, 2, 2], [2, 2, 2],
    [2, 2, 1], [2, 2, 2], [2, 2, 2]],
   [[1], [2], [.null], [2]],
   [[1, 1, 1], [1, 1, 2], [1, 1, 2],
    [2, 2, 1], [2, 2, 2], [2, 2, 2],
    [2, 2, 1], [2, 2, 2], [2, 2, 2]],
   [[1, 1], [1, 2], [1, .null],
    [2, 1], [2, 2], [2, .null],
    [.null, 1], [.null, 2], [.null, .null],
    [2, 1], [2, 2], [2, .null]]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then disabled else "order.bushy" :: disabled }

/-- The optimizer must produce exactly `output` when enabled and the original plan when
disabled, while always evaluating to the independently computed table, always reporting the
schema table, and never costing more than the input plan. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let planOK := if enabled then r.plan == output else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return planOK && costOK &&
    r.execute data == expected &&
    r.plan.validate sources == some schemaTable &&
    r.plan.roots.length == input.roots.length

/-! ## Near misses and guard boundaries -/

/-- The left join predicate reads a column at or beyond `wl + wm = 2`, so
`innerAssocExpansion` must decline the rewrite. -/
private def widePred : MultiRoot :=
  ⟨[.join .inner (.const true) 0 5,
    .join .inner (.eq (.col 0) (.col 2)) 0 2,
    .project [.col 0] 0, .scan "a",
    .project [.col 0] 0, .scan "b",
    .scan "c"],
   [0, 3, 0]⟩

/-- The left input is a `semi` join, not an `inner` join, so the pattern does not match. -/
private def semiLeft : MultiRoot :=
  ⟨[.join .inner (.const true) 0 5,
    .join .semi (.const true) 0 2,
    .project [.col 0] 0, .scan "a",
    .project [.col 0] 0, .scan "b",
    .scan "c"],
   [0, 3, 0]⟩

set_option maxHeartbeats 1000000 in
/-- A `keep` replacement still reproduces the node exactly. -/
theorem guard_boundaries :
    predColsBelow 2 (.eq (.col 0) (.col 1)) = true ∧
    predColsBelow 2 (.eq (.col 0) (.col 2)) = false ∧
    (innerAssocExpansion.apply
      [.join .inner (.const true) 0 2, .project [.col 0] 0, .scan "a",
       .project [.col 0] 0, .scan "b"]
      (.join .inner (.const true) 0 2)).output = 0 ∧
    (MultiRoot.rebuild innerAssocExpansion none widePred).graph = widePred.graph ∧
    (MultiRoot.rebuild innerAssocExpansion none semiLeft).graph = semiLeft.graph := by
  decide

/-! ## Production declarations pinned -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rewrite_shape :
    (MultiRoot.rebuild innerAssocExpansion none input).graph = output.graph ∧
    (MultiRoot.rebuild innerAssocExpansion none input).roots = output.roots ∧
    (MultiRoot.rebuild innerAssocExpansion none input).validate sources = some schemaTable := by
  decide

theorem sound :
    "order.bushy" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (innerAssocExpansion.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (m : MultiRoot) (db : DB), (innerAssocPass.run m).eval db = m.eval db := by
  refine ⟨registered, innerAssocExpansion.sound, ?_⟩
  intro m db
  exact innerAssocPass.preserves db m

theorem optimizer_contract (strategy : Strategy) (db : DB) (backend : Execution)
    (r : OptimizationResult opt (request strategy true))
    (hd : db.Conforms (request strategy true).sources) :
    r.plan.validate (request strategy true).sources =
      (request strategy true).plan.validate (request strategy true).sources ∧
    r.execute db backend = (request strategy true).plan.eval db ∧
    r.cost ≤ opt.objective (request strategy true).plan ∧
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas :=
  ⟨r.typed, r.execute_correct db backend, r.cost_le, r.execute_typed hd backend⟩

#guard check .exact true
#guard check (.hep 1) true
#guard check .exact false

/-- Empty databases keep the exact shape and produce empty results at every root. -/
private def checkEmpty (strategy : Strategy) : Bool := Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request strategy true) | return false
  return r.plan == output && r.execute empty == [[], [], [], []] && r.cost < opt.objective input

#guard checkEmpty .exact
#guard checkEmpty (.hep 1)

/-- A NULL-only database yields no joined rows for root 0/2, preserves NULL rows in `a`,
and yields the 1×1 cross product for root 3. -/
private def checkNull (strategy : Strategy) : Bool := Id.run do
  let db : DB := fun _ => [[.null]]
  let some r := opt.optimize (request strategy true) | return false
  return r.plan == output &&
    r.execute db == [[], [[.null]], [], [[.null, .null]]] &&
    r.cost < opt.objective input

#guard checkNull .exact
#guard checkNull (.hep 1)

/-- Near misses are left untouched by the optimizer even when the rule is enabled. -/
private def checkNearMiss (m : MultiRoot) (strategy : Strategy) : Bool := Id.run do
  let q : OptimizationRequest := { plan := m, sources, strategy, disabled := disabled }
  let some r := opt.optimize q | return false
  return r.plan == m && r.plan.roots == m.roots && r.cost == opt.objective m

#guard (opt.optimize { plan := widePred, sources, strategy := .exact, disabled }).isNone
#guard (opt.optimize { plan := widePred, sources, strategy := .bounded 1, disabled }).isNone
#guard checkNearMiss semiLeft .exact

def evidence : Evidence :=
  ⟨"order.bushy", ``innerAssocExpansion, ``sound, ``Optimizer.optimize, ``rewrite_shape,
   "Exact inner-join associativity isolated from standardRegistry: shared scan, repeated roots, duplicate rows, NULLs and empty inputs, with predColsBelow guard near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderBushy
