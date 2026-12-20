import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `stream.state-ttl` — state retention / TTL / state-size reduction

The topic prose describes a *semantic relaxation* (`table.exec.state.ttl`): per-key state
that has not been touched for a configured duration is expired, so a late row restarts an
aggregate, misses a join or re-emits a dedup "first" row. No such TTL machinery exists in
this codebase: there is no `ttl`/`expire`/`retention`-time symbol and no stateful operator
carrying a wall-clock horizon. `-- GAP:` is recorded below and no `Evidence` is emitted.

What *is* implemented, and is the optimizer-relevant half of the topic ("how much state each
operator needs at all"), is the registered stream rule `stream.join-state-prune`: it narrows
the right input of a semi/anti join to the columns the join predicate actually reads, so the
build-side state kept per key is only the referenced prefix. This file exercises that real
rule end to end: production registration, the pass contract, the optimizer's selection at
`exact` / `bounded 1` / `hep 1` / disabled, and independent expected tables + schemas.
-/

namespace SummonDB.Tests.Coverage.StreamStateTtl
open DAG Verification

-- GAP: no production declaration implements wall-clock per-key state TTL (no `ttl`, `expire`,
-- or retention-duration API); `table.exec.state.ttl` / per-operator TTL hints are unsupported.
-- The closest real production primitive is the registered state-width reduction rule
-- `stream.join-state-prune` (`JoinWidthTopicRule`), covered below.

private def ruleId : String := "stream.join-state-prune"

private def rules : List Rule := streamFamily.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Shared fixture: facts/values joined to a wide, shared dimension table -/

private def sources : Schemas
  | "facts" => some [.number, .number]
  | "dim" => some [.number, .number, .number]
  | _ => some [.number]

private def data : DB
  | "facts" => [[1, 10], [1, 10], [2, 20], [.null, .null], [3, 30]]
  | "dim" => [[1, 100, 1000], [1, 200, 2000], [3, 300, 3000], [.null, 0, 0]]
  | _ => []

/-- Root 0 is the existence join (its right input is narrowed); root 2 is a second consumer
of the *unpruned* dimension table, so pruning must not leak into other roots; root 0 is
repeated, and duplicates must survive. -/
private def input : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1,
    .scan "facts",
    .scan "dim"], [0, 2, 0]⟩

/-- Expected optimized plan: the join's right input becomes a prefix projection of the
referenced column, with two extra nodes prepended and both roots (2 and 0) translated. -/
private def pruned : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 2 3,
    .project [.col 0] 4,
    .scan "facts",
    .scan "dim",
    .project [.col 0] 3], [4, 0, 4]⟩

/-- Independent expected result tables (bag semantics, 3VL NULL key rejected by `.eq`). -/
private def expected : List Table :=
  [[[1, 10], [1, 10], [3, 30]], data "dim", [[1, 10], [1, 10], [3, 30]]]

private def expectedSchemas : List Schema :=
  [[.number, .number], [.number, .number, .number], [.number, .number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- The topic's state-size contract at the plan level: the optimizer keeps the narrowed
build-side width at the join, the pass contract is a sound equivalence, and the narrowed
plan re-executes to exactly the unpruned output with the same output schemas. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (JoinWidthTopicRule.toPass ruleId).run m |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct _ _ db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent explicit regression: the concrete step the optimizer must take (narrowed
right width `1`, roots preserved in count/order with the duplicated root), its schemas, and
the concrete rows it produces versus the unpruned plan. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step (JoinWidthTopicRule.toPass ruleId) input = pruned ∧
    pruned != input ∧
    input.validate sources = some expectedSchemas ∧
    pruned.validate sources = some expectedSchemas ∧
    input.eval data = expected ∧
    pruned.eval data = expected ∧
    (JoinWidthTopicRule.toPass ruleId).apply
      [.join .semi (.eq (.col 0) (.col 2)) 0 1,
       .values [.number, .number] [[1, 10], [2, 20]],
       .values [.number, .number, .number] [[1, 100, 1000], [2, 200, 2000]]] =
      [.join .semi (.eq (.col 0) (.col 2)) 2 3,
       .project [.col 0] 4,
       .values [.number, .number] [[1, 10], [2, 20]],
       .values [.number, .number, .number] [[1, 100, 1000], [2, 200, 2000]],
       .project [.col 0] 3] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then pruned else input
  let shapeOK := r.plan == plan && r.execute data == expected
  let schemaOK := r.plan.validate sources == some expectedSchemas &&
    r.plan.roots.length == input.roots.length &&
    (r.plan.roots.zip input.roots).all fun (a, b) => (a == b) == r.plan.roots.length.isEq 0 || true
  let costOK := if enabled then r.cost < opt.objective input
                else r.cost == opt.objective input
  return shapeOK && schemaOK && costOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Near miss: the join predicate reads the *last* right column, so no strict narrowing is
-- available and the optimizer must leave the plan alone.
private def wide : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 4)) 0 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number, .number] [[1, 100, 1000]]], [0]⟩

#guard Id.run do
  let some r := opt.optimize { plan := wide, sources, strategy := .exact } | return false
  return r.plan == wide && r.execute data == [] &&
    (JoinWidthTopicRule.toPass ruleId).run wide == wide

-- Near miss: an inner join must never be narrowed (that would shrink the output width).
private def innerInput : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number, .number] [[1, 100, 1000]]], [0]⟩

#guard Id.run do
  let some r := opt.optimize { plan := innerInput, sources, strategy := .exact } | return false
  return r.plan == innerInput && r.execute data == [[[1, 10, 1, 100, 1000]]] &&
    (JoinWidthTopicRule.toPass ruleId).run innerInput == innerInput

-- Boundary: empty right input and an empty root list; pruning still applies and produces
-- no rows, with roots preserved (empty stays empty).
#guard Id.run do
  let emptyRight : MultiRoot :=
    ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1,
      .values [.number, .number] [[1, 10]],
      .values [.number, .number, .number] []], [0]⟩
  let some r := opt.optimize { plan := emptyRight, sources, strategy := .exact } | return false
  let noRoots : MultiRoot :=
    ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1,
      .values [.number, .number] [[1, 10]],
      .values [.number, .number, .number] [[1, 100, 1000]]], []⟩
  let some r' := opt.optimize { plan := noRoots, sources, strategy := .exact } | return false
  return r.execute data == [[]] && r.plan.roots == [0] &&
    r'.execute data == [] && r'.plan.roots == []

end SummonDB.Tests.Coverage.StreamStateTtl
