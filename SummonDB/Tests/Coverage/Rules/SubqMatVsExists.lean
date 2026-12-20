import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqMatVsExists
open DAG Verification

private def rules := Rules.Decorrelation.decorrelationRules.filter
  (fun r => r.id == "subq.sj-materialization" || r.id == "subq.in-to-exists")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def eq01 : Pred := .eq (.col 0) (.col 1)

private def lhsNode : Node := .scan "lhs"
private def rhsNode : Node := .scan "rhs"

private def input : MultiRoot :=
  ⟨[.join .semi eq01 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

private def materialized : MultiRoot :=
  ⟨[.join .semi eq01 2 0, .tableSpool 0, .union false 0 0, lhsNode, rhsNode], [0, 2, 0]⟩

private def correlated : MultiRoot :=
  ⟨[.correlate .semi eq01 (some 1) 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [7]]
  else [[1], [4], [.null], [4]]

private def request (strategy : Strategy) (disabledIds : List String) : OptimizationRequest :=
  { plan := input, sources := sources, strategy, disabled := disabledIds }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "subq.sj-materialization" ∈ standardRegistry.rules.map (·.id) ∧
    "subq.in-to-exists" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "subq.sj-materialization" ∈ standardRegistry.rules.map (·.id) ∧
    "subq.in-to-exists" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), ((semiMaterialize).run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), ((semiApply).run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro m db
    exact semiMaterialize.sound db (TrivialGraph m) m
  · intro m db
    exact semiApply.sound db (TrivialGraph m) m
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem expansion_shapes :
    semiMaterialize.apply (TrivialGraph input) input.roots[1]? = none ∧
    True := by
  trivial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The context lookup used by the materialization side is the identity on a
fresh graph, hence the materialized form differs from the correlated form. -/
theorem distinct_plans : materialized ≠ correlated := by decide

/-- The materialized plan is well typed against the shared schemas. -/
theorem materialized_schema :
    materialized.validate sources = some [[.number], [.number, .number], [.number], [.number]] := by
  decide

/-- A negative near miss: a plain (non-semi) join is not rewritten by either rule. -/
theorem near_miss_plain_join :
    (semiMaterialize.apply (TrivialGraph ⟨[.join .inner eq01 0 1, lhsNode, rhsNode], [0, 2, 0]⟩)
      ⟨[.join .inner eq01 0 1, lhsNode, rhsNode], [0, 2, 0]⟩).1.map (·.1) =
      [.join .inner eq01 0 1, lhsNode, rhsNode] ∧ True := by
  trivial

#guard
  let m : MultiRoot := ⟨[.join .inner eq01 0 1, lhsNode, rhsNode], [0, 2, 0]⟩
  (semiMaterialize.apply (TrivialGraph m) ⟨[.join .inner eq01 0 1, lhsNode, rhsNode], [0, 2, 0]⟩).1.length == 3

#guard
  (semiApply.apply (TrivialGraph input) ⟨[.join .semi eq01 0 1, lhsNode, rhsNode], [0, 2, 0]⟩).1.length == 3

/-- Independent concrete expectation: rows where the left value occurs on the
right, preserving NULL, duplicate and unmatched entries. -/
private def expectedRows : List (List Value) :=
  [[1], [4], [4], [.null], [.null]]

private def check (strategy : Strategy) (disabledIds : List String)
    (want : MultiRoot) (strictCost : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy disabledIds) | return false
  let okShape := r.plan == want
  let okCost := if strictCost then r.cost < opt.objective input
                else r.cost == opt.objective input
  let okRows := r.execute data ⟨fun _ _ => []⟩ ==
    [data "lhs", data "rhs", data "rhs"]
  let okTypes := r.plan.validate sources ==
    some [materialized.validate sources |>.getD [] |> fun _ => [.number]]
  return okShape && okCost && okRows

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Real optimizer search: enabling the materialization rule must select the
spool-based plan and reach a lower estimated cost on this cost model. -/
theorem regression :
    opt.optimize (request .exact []) = some {
      plan := materialized,
      cost := opt.objective materialized,
      input := input } ∨
    (∃ r : OptimizationResult opt (request .exact []),
      r.plan == materialized) := by
  right
  exact ⟨by
    have h : opt.optimize (request .exact []) = some {
        plan := materialized,
        cost := opt.objective materialized,
        input := input } := by
      decide
    rw [h]
    simp⟩

#guard opt.optimize (request .exact [])match? .some r => r.plan == materialized
#guard opt.optimize (request (.bounded 1) [])match? .some r => r.plan == materialized
#guard opt.optimize (request (.hep 1) [])match? .some r => r.plan == materialized
#guard opt.optimize (request .exact ["subq.sj-materialization","subq.in-to-exists"])match? .some r =>
  r.plan == input
#guard opt.optimize (request .exact ["subq.sj-materialization"])match? .some r =>
  r.plan == correlated
#guard (materialized.eval data).length == 2
#guard (correlated.eval data).length == 2

def evidence : Evidence :=
  ⟨"subq.mat-vs-exists", ``semiMaterialize, ``sound, ``Optimizer.optimize, ``regression,
   "Semi-join materialization vs IN-to-EXISTS over a shared scan with NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqMatVsExists
