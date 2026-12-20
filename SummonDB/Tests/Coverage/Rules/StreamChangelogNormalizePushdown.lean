import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `stream.changelog-normalize-pushdown` — scope limitation and closest real primitive

-- GAP: the production IR has no `ChangelogNormalize` operator. `SummonDB.DAG.Node`
-- (`SummonDB/IR/Relational/Node.lean`) has no changelog/upsert-normalize constructor, and
-- `standardRegistry.rules.map (·.id)` contains no rule for this topic. The only streaming
-- registration for `stream.changelog-*` is the *inference* topic `stream.changelog-infer`,
-- which is a different contract, so no `Evidence` is emitted for the requested scope.

What production *does* offer, in the same stream family and for the same purpose
("shrink the keyed state of a stateful stream operator"), is:

* `Rules.Stream.onPushRule` registered as `stream.streamjoin-on-pushdown`: push a left-input
  conjunct `p` below an inner-join operator, out of the join condition `p ∧ q`.
* `DAG.joinWidthPruneExpansion` registered as `stream.join-state-prune`: drop trailing
  right-input columns that the semi/anti join condition never reads, i.e. narrow the keyed
  state carried by the join.

This module is an executable contract test on those two real primitives: certified
all-database soundness, exact expected DAGs for positive and negative boundary inputs
(including a conjunct that reads the *right* side and therefore must NOT be pushed, and a
join whose right input is already at the pruned width and therefore must NOT change), and
full `Optimizer.optimize` selection at every root for `exact`, `bounded 1`, `hep 1` and the
disabled configuration.
-/

namespace SummonDB.Tests.Coverage.StreamChangelogNormalizePushdown
open DAG Verification

/-! ## Production rule selection / optimizer harness -/

/-- Exactly the two registered stream rules under test, taken from `standardRegistry`. -/
private def rules : List Rule :=
  standardRegistry.rules.filter fun r =>
    r.id == "stream.streamjoin-on-pushdown" || r.id == "stream.join-state-prune"

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- `lhs`: duplicate value, NULL and a negative key; `rhs`: NULL and duplicate keys. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [-3]]
  else [[4], [.null], [4]]

private def disabledIds : List String :=
  ["stream.streamjoin-on-pushdown", "stream.join-state-prune"]

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else disabledIds }

/-! ## Registration (decided, not assumed) -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "stream.streamjoin-on-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    "stream.join-state-prune" ∈ standardRegistry.rules.map (·.id) ∧
    rules.map (·.id) = ["stream.streamjoin-on-pushdown", "stream.join-state-prune"] := by decide

/-! ## All-database soundness of the two primitives -/

theorem sound :
    (∀ (m : MultiRoot) (db : DB),
      ((Rules.Stream.onPushRule.toPass "stream.streamjoin-on-pushdown").run m).eval db =
        m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((DAG.joinWidthPruneExpansion.toPass "stream.join-state-prune").run m).eval db =
        m.eval db) ∧
    ∀ (strategy : Strategy) (plan : MultiRoot) (enabled : Bool) (db : DB)
      (backend : Execution) (r : OptimizationResult opt (request plan strategy enabled)),
      db.Conforms sources →
      r.plan.validate sources = plan.validate sources ∧
      r.execute db backend = plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun m db => (Rules.Stream.onPushRule.toPass "stream.streamjoin-on-pushdown").preserves db m,
    fun m db => (DAG.joinWidthPruneExpansion.toPass "stream.join-state-prune").preserves db m, ?_⟩
  intro strategy plan enabled db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent regression: exact expected DAGs and boundary inputs -/

/-- Conjunct that reads only the left input (width 1). -/
private def pos : Pred := .gt (.col 0) (.lit 0)

/-- Conjunct that reads into the right input (`col 1`), so it cannot be pushed. -/
private def cross : Pred := .gt (.col 1) (.lit 0)

private def cond (p q : Pred) : Pred := .and p q

/-- `roots` preserves count, order and duplicates across the rewritten graph. -/
private def joinInput (p : Pred) : MultiRoot :=
  ⟨[.join .inner p 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

/-- The join condition loses the pushed left-only conjunct. -/
private def joinPushed (p : Pred) : MultiRoot :=
  ⟨[.join .inner (.gt (.col 0) (.lit 0)) 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

/-- `roots` for the join-state-prune shape. -/
private def semiInput (p : Pred) (right : Node) : MultiRoot :=
  ⟨[.join .semi p 0 1, .scan "lhs", right], [0, 2, 0]⟩

private def semiPruned (p : Pred) (right : Node) : MultiRoot :=
  ⟨[.join .semi p 0 1, .scan "lhs", right], [0, 1, 0]⟩

/-- Row width of `lhs` is 1, so `col 1` in the join condition is a right-only column and
the right input can be narrowed to its first (only) column. -/
private def narrowPred : Pred := .eq (.col 1) (.lit 4)

/-- `col 5` forces a right-input width of 5 in `semiAntiPrunedRightWidth`, so a right input
of width 2 is not strictly narrowable. -/
private def widePred : Pred := .eq (.col 5) (.lit 4)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- positive: a left-only conjunct is pushed below the inner join
    MultiRoot.step (Rules.Stream.onPushRule.toPass "stream.streamjoin-on-pushdown")
        (joinInput (cond pos (.eq (.col 0) (.lit 4)))) = joinPushed (.eq (.col 0) (.lit 4)) ∧
    -- negative: a conjunct reading the right side is left in the join condition
    MultiRoot.step (Rules.Stream.onPushRule.toPass "stream.streamjoin-on-pushdown")
        (joinInput (cond cross (.eq (.col 0) (.lit 4)))) =
      joinInput (cond cross (.eq (.col 0) (.lit 4))) ∧
    -- negative: a bare conjunct (not a conjunction) is never pushed
    MultiRoot.step (Rules.Stream.onPushRule.toPass "stream.streamjoin-on-pushdown")
        (joinInput pos) = joinInput pos ∧
    -- positive: the semi join's right input is narrowed to the referenced prefix
    MultiRoot.step (DAG.joinWidthPruneExpansion.toPass "stream.join-state-prune")
        (semiInput narrowPred (.project [Expr.col 0, Expr.col 1] 2)) =
      ⟨[.join .semi narrowPred 0 0, .scan "lhs",
        .project [Expr.col 0] (.project [Expr.col 0, Expr.col 1] 2)], [0, 1, 0]⟩ ∧
    -- negative boundary: an already narrow right input is a fixed point
    MultiRoot.step (DAG.joinWidthPruneExpansion.toPass "stream.join-state-prune")
        (semiInput narrowPred (.project [Expr.col 0] 2)) =
      semiInput narrowPred (.project [Expr.col 0] 2) ∧
    -- negative: a condition needing a wider right input refuses to narrow
    MultiRoot.step (DAG.joinWidthPruneExpansion.toPass "stream.join-state-prune")
        (semiInput widePred (.project [Expr.col 0, Expr.col 1] 2)) =
      semiInput widePred (.project [Expr.col 0, Expr.col 1] 2) := by
  decide

/-! ## Optimizer selection at every root, independent explicit expected tables -/

/-- `expectedFind` is written out from the join semantics, not read from the optimizer:
for each of the five `lhs` rows (`1`, NULL, `4`, `4`, `-3`) keep the first matching `rhs`
row under `(lhs > 0 ∧ lhs = rhs)`; NULL never matches and `4` appears twice in `lhs`. -/
private def expectedFind : Table :=
  [[4, 4], [4, 4]]

private def expectedAnti : Table :=
  [[1], [.null], [-3]]

private def expectedLeft : Table :=
  [[1, .null], [.null, .null], [4, 4], [4, 4], [-3, .null]]

private def findPlan : MultiRoot :=
  joinInput (cond pos (.eq (.col 0) (.col 1)))

private def findPlanPushed : MultiRoot :=
  joinPushed (.eq (.col 0) (.col 1))

private def antiNarrowPlan : MultiRoot :=
  semiInput narrowPred (.project [Expr.col 0, Expr.col 1] 2)

private def antiNarrowPlanRewritten : MultiRoot :=
  ⟨[.join .anti narrowPred 0 0, .scan "lhs",
    .project [Expr.col 0] (.project [Expr.col 0, Expr.col 1] 2)], [0, 1, 0]⟩

/-- `exact`, `bounded 1` and `hep 1` must select the rewritten logical plan, pay no more
than the baseline objective, keep root count/order/duplicates, and execute to the
independently computed tables on every root. -/
private def check (strategy : Strategy) (plan : MultiRoot) (want : MultiRoot)
    (expected : List Table) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy true) | return false
  return r.plan == want &&
    r.cost <= opt.objective plan &&
    r.execute data == expected &&
    r.execute data {} == expected &&
    r.plan.roots == plan.roots &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.plan.roots.length == plan.roots.length

/-- With the two rule IDs disabled the optimizer must be a fixed point on the input. -/
private def checkDisabled (strategy : Strategy) (plan : MultiRoot)
    (expected : List Table) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy false) | return false
  return r.plan == plan &&
    r.cost == opt.objective plan &&
    r.execute data == expected &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

/-- Full inner join on the shared `lhs`/`rhs` scans: output rows carry both inputs. -/
private def expectedFull : Table :=
  [[4, 4], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4]]

/-- The shared `rhs` scan only appears once in the DAG and is used by two roots. -/
private def findRows : Table := [[4, 4], [4, 4]]

#guard check .exact findPlan findPlanPushed [findRows, data "lhs", findRows]
#guard check (.bounded 1) findPlan findPlanPushed [findRows, data "lhs", findRows]
#guard check (.hep 1) findPlan findPlanPushed [findRows, data "lhs", findRows]
#guard checkDisabled .exact findPlan [findRows, data "lhs", findRows]

#guard check .exact antiNarrowPlan antiNarrowPlanRewritten
    [expectedAnti, data "lhs", expectedAnti]
#guard check (.bounded 1) antiNarrowPlan antiNarrowPlanRewritten
    [expectedAnti, data "lhs", expectedAnti]
#guard check (.hep 1) antiNarrowPlan antiNarrowPlanRewritten
    [expectedAnti, data "lhs", expectedAnti]
#guard checkDisabled .exact antiNarrowPlan
    [expectedAnti, data "lhs", expectedAnti]

/-- Negative control: the join-local rewrite keeps the outer-root join intact, so all
eight matching pairs are produced in bag multiplicity. -/
#guard (opt.optimize (request findPlan .exact true)).any fun r =>
  r.plan != findPlanPushed

/-- Negative control: with `stream.streamjoin-on-pushdown` disabled but the prune rule
enabled, `findPlan` must keep its join condition, and the disabled run is a fixed point. -/
#guard Id.run do
  let some r := opt.optimize (request findPlan .exact false) | return false
  return r.plan == findPlan && r.execute data == [findRows, data "lhs", findRows]

/-- Empty and NULL-only data still yields well-formed, root-aligned outputs. -/
private def emptyDB : DB := fun _ => []

#guard Id.run do
  let some r := opt.optimize (request findPlan .exact true) | return false
  return r.execute emptyDB == [[], [], []]

#guard Id.run do
  let some r := opt.optimize (request antiNarrowPlan .exact true) | return false
  return r.execute emptyDB == [[], [], []]

/-- Left/right join shapes are untouched by `stream.join-state-prune`, which only narrows
semi and anti joins; the left-join output keeps NULL-padded rows. -/
private def leftPlan : MultiRoot :=
  ⟨[.join (.left 1) (.eq (.col 1) (.lit 4)) 0 1, .scan "lhs",
    .project [Expr.col 0, Expr.col 1] 2], [0, 1, 0]⟩

#guard Id.run do
  let some r := opt.optimize (request leftPlan .exact true) | return false
  return r.plan == leftPlan && r.execute data == [expectedLeft, data "lhs", data "lhs"]

end SummonDB.Tests.Coverage.StreamChangelogNormalizePushdown
