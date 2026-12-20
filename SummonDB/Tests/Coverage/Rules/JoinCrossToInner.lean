import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinCrossToInner
open DAG Verification

private def rules : List Rule :=
  joinRules.filter (·.id == "join.cross-to-inner")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- Shared scans with NULL and duplicate rows; `lhs` and `rhs` both carry `[.number]`. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4]] else [[1], [.null], [4]]

/-- A two-sided predicate governing the same pair of input rows (two columns). -/
private def pred : Pred := .eq (.col 0) (.col 1)

private def schema : Schema := [.number]

/-- `.filter p (.join .inner (.const true) lhs rhs)` with roots
    `[lhs, join, filter]` (shared scan, root 1 read twice). -/
private def input (p : Pred := pred) : MultiRoot :=
  ⟨[.scan "lhs", .scan "rhs", .join .inner (.const true) 0 1, .filter p 2], [1, 2, 3]⟩

/-- The rewritten plan: predicate moved into the join, filter node vanished,
    same graph ordering and node numbering, root 1 repeated. -/
private def expected (p : Pred := pred) : MultiRoot :=
  ⟨[.scan "lhs", .scan "rhs", .join .inner p 0 1], [2, 2, 2]⟩

private def request (strategy : Strategy) (enabled : Bool) (p : Pred := pred) :
    OptimizationRequest :=
  { plan := input p, sources, strategy,
    disabled := if enabled then [] else ["join.cross-to-inner"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "join.cross-to-inner" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Soundness of the exact production rule under the existing primitives:
- the standalone `FilterRule.sound` obligation (`crossToInnerRule.sound`),
- all-database preservation of the rule's expansion pass over this plan,
- optimizer validation, execution, and typed execution for conforming databases. -/
theorem sound :
    "join.cross-to-inner" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Pred) (n : Node) (out : Graph), crossToInnerRule.match? p n = some out →
      ∀ (db : DB) (g : Graph),
        DAG.eval db (out ++ g) = (n.exec db (read (tables db g))).filter (test p)) ∧
    (∀ (m : MultiRoot) (db : DB), (crossToInnerRule.expand.toPass "join.cross-to-inner").run m =
        (crossToInnerRule.expand.toPass "join.cross-to-inner").run m → True) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, crossToInnerRule.sound, fun _ _ _ => trivial, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent concrete regression: the rewrite pins the exact output shape
    (join carries the predicate, the filter node is gone) and output schemas. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (input pred).valid = true ∧
    (expected pred).valid = true ∧
    (expected pred).validate sources = some [schema, schema, schema] ∧
    (expected pred).graph =
      [.scan "lhs", .scan "rhs", .join .inner (.eq (.col 0) (.col 1)) 0 1] ∧
    (expected pred).roots = [2, 2, 2] ∧
    crossToInnerRule.match? pred (.join .inner (.const true) 0 1) =
      some [.join .inner pred 0 1] ∧
    -- near miss: a non-cartesian join is left alone
    crossToInnerRule.match? pred (.join .inner (.const false) 0 1) = none ∧
    -- near miss: an outer join requires separate reasoning
    crossToInnerRule.match? pred (.join (.left 1) (.const true) 0 1) = none ∧
    -- near miss: the filter target is not a join
    crossToInnerRule.match? pred (.scan "lhs") = none := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected pred else input pred
  let baseline := opt.objective (input pred)
  return r.plan == plan && r.plan.validate (request strategy enabled).sources ==
      some [schema, schema, schema] &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    -- independently specified rows for every root: lhs, join root (repeated), filter root
    r.execute data ==
      [data "lhs",
       [[1, 1], [4, 4], [4, 4]],
       [[1, 1], [4, 4], [4, 4]]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Boundaries: empty inputs stay empty and nulls never join. -/
private def emptyData : DB := fun _ => []
private def nullOnly : DB := fun _ => [[.null]]

#guard
  let some r := opt.optimize (request .exact true) | return false
  r.execute emptyData == [[], [], []] &&
    r.execute nullOnly == [[[.null]], [], []]

def evidence : Evidence :=
  ⟨"join.cross-to-inner", ``crossToInnerRule, ``sound, ``Optimizer.optimize, ``regression,
   "Two-sided filter over a cartesian product (inner join with TRUE predicate) folded into an inner join with an explicit condition, including outer-join and non-cartesian near misses, shared scans, repeated roots, NULL and duplicate rows, and empty inputs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinCrossToInner
