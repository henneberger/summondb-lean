import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqUncorrelatedOnce
open DAG Verification

/-- The single production rule under test, isolated from the standard registry. -/
private def rules := Rules.Decorrelation.decorrelationRules.filter
  (·.id == "subq.uncorrelated-once")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- `lhs` is the single-column (`number`) outer side; `rhs` is the single-column inner
relation. Both contain NULLs and duplicate rows. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1], [1], [Cell.null], [4], [4], [7], [Cell.null]]
  else [[1], [4], [4], [Cell.null]]

/-- Outer `project [col 0] (scan "lhs")` at node 1 (giving certified row width `1`), the
filtered `rhs` at node 3 (scanning `rhs` at node 4), and the correlate on top (node 0).
Every predicate below reads only right-hand columns (offset `1` and above), so the filtered
`rhs` yields the same table for every outer row: the subquery is uncorrelated. Roots are
`[0, 3]`, and node 3 is a shared consumer of the filtered `rhs`. -/
private def input (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[.correlate kind p none 0 2, Node.project [.col 0] 0, Node.scan "lhs",
    Node.filter (.gt (.col 0) (.lit 2)) 0, Node.scan "rhs"], [0, 3]⟩

/-- Expected expansion of the production rule for unshifted inner predicate `q`. -/
private def output (kind : JoinKind) (q : Pred) : MultiRoot :=
  ⟨[.correlate kind (.const true) none 2 0, Node.sort [] 0 (some 1) 0, Node.filter q 2,
    Node.project [.col 0] 0, Node.scan "lhs",
    Node.filter (.gt (.col 0) (.lit 2)) 0, Node.scan "rhs"], [0, 5]⟩

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind p, sources, strategy,
    disabled := if enabled then [] else ["subq.uncorrelated-once"] }

-- Registration is proved against the real production registry list, not against `rules`.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.uncorrelated-once" ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem sound :
    "subq.uncorrelated-once" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((Rules.Decorrelation.existsOnceRule.toPass
        "subq.uncorrelated-once").run m) = MultiRoot.eval db m) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact (Rules.Decorrelation.existsOnceRule.toPass "subq.uncorrelated-once").preserves db m
  · intro q r db backend hd
    exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-- Positive predicates that reference no outer column: `predUnshiftCols` at the certified
left-hand width `1` succeeds, producing a right-only predicate. -/
private def cases : List (Pred × Pred) :=
  [(.gt (.col 1) (.lit 2), .gt (.col 0) (.lit 2)),
   (.isNull (.col 1), .isNull (.col 0)),
   (.notDistinct (.col 1) (.lit 4), .notDistinct (.col 0) (.lit 4)),
   (.gt (.col 1) (.col 1), .gt (.col 0) (.col 0)),
   (.and (.gt (.col 1) (.lit 2)) (.or (.isNull (.col 1)) (.gt (.col 1) (.col 1))),
    .and (.gt (.col 0) (.lit 2)) (.or (.isNull (.col 0)) (.gt (.col 0) (.col 0))))]

private def kinds : List JoinKind := [.semi, .anti]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression : kinds.all (fun k => cases.all (fun (p, q) =>
    let out := MultiRoot.step (Rules.Decorrelation.existsOnceRule.toPass
      "subq.uncorrelated-once") (input k p)
    out == output k q && (out.validate sources).isSome)) = true := by decide

/-- Concrete expected tables for the `semi`/`gt col1 2` witness. The shared filtered `rhs`
node yields `[[4], [4]]`; the semi correlate keeps all outer rows since `rhs` has a row `> 2`. -/
theorem witness_semi :
    (input .semi (.gt (.col 1) (.lit 2))).eval data =
      [[[1], [1], [Cell.null], [4], [4], [7], [Cell.null]], [[4], [4]]] ∧
    (output .semi (.gt (.col 0) (.lit 2))).eval data =
      [[[1], [1], [Cell.null], [4], [4], [7], [Cell.null]], [[4], [4]]] := by decide

/-- Concrete expected tables for the `anti` witness. Since `rhs` has a row `> 2`, no outer row
passes the anti correlate; the shared `rhs` root is unchanged. -/
theorem witness_anti :
    (input .anti (.gt (.col 1) (.lit 2))).eval data = [[], [[4], [4]]] ∧
    (output .anti (.gt (.col 0) (.lit 2))).eval data = [[], [[4], [4]]] := by decide

/-- One fully-checked optimizer run: the selected plan is the expected expansion, the
validated schema list matches the input, and the cost is strictly below the baseline for the
enabled run and equal to it for the disabled run. -/
private def check (strategy : Strategy) (enabled : Bool) (k : JoinKind) (p q : Pred) : Bool :=
  Id.run do
    let req := request k p strategy enabled
    let some r := opt.optimize req | return false
    let plan := if enabled then output k q else input k p
    let baseline := opt.objective req.plan
    let rows := r.execute data
    return r.plan == plan &&
      r.plan.validate sources == req.plan.validate sources &&
      (r.plan.validate sources).isSome &&
      (if enabled then r.cost < baseline else r.cost == baseline) &&
      rows == req.plan.eval data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
#guard kinds.all fun k => cases.all fun (p, q) => check .exact true k p q
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
#guard kinds.all fun k => cases.all fun (p, q) => check (.bounded 1) true k p q
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
#guard kinds.all fun k => cases.all fun (p, q) => check (.hep 1) true k p q
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
#guard kinds.all fun k => cases.all fun (p, q) => check .exact false k p q

-- Negative boundary: a predicate that reads an outer column (`col 0` is the left-hand column,
-- below the certified width `1`) fails `predUnshiftCols`, so the rule keeps the node and the
-- optimizer leaves the plan unchanged.
#guard
  let req := request .semi (.gt (.col 0) (.lit 2)) .exact true
  match opt.optimize req with
  | none => false
  | some r => r.plan == input .semi (.gt (.col 0) (.lit 2)) &&
      r.execute data == (input .semi (.gt (.col 0) (.lit 2))).eval data

-- `const true` is the rule's fixed point: the correlate is already normalized so the plan is
-- unchanged.
#guard
  let req := request .semi (.const true) .exact true
  match opt.optimize req with
  | none => false
  | some r => r.plan == input .semi (.const true)

def evidence : Evidence :=
  ⟨"subq.uncorrelated-once", ``Rules.Decorrelation.existsOnceRule, ``sound, ``Optimizer.optimize,
   ``witness_semi,
   "Uncorrelated semi/anti correlate rewritten to a single bounded inner side with a true predicate; \
exact, bounded 1, hep 1 and disabled runs checked with NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqUncorrelatedOnce
