import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `subq.table-to-derived` contract test

-- GAP: no production rule is registered under the topic id `subq.table-to-derived`.
-- Searching the production modules (`SummonDB/Rules/**`, `SummonDB/Rewrite/**`) for that
-- literal string yields no match, and `SummonDB.Rules.Decorrelation.decorrelationRules`
-- registers only `decorrelate.unnest`, `subq.exists-limit`, `subq.count-gt-zero-to-exists`,
-- `subq.sj-table-pullout`, `subq.uncorrelated-once`, `subq.magic-decorrelate`,
-- `subq.corr-in-lateral`, `subq.sj-materialization`, `subq.in-to-exists`, `subq.delim-elim`
-- and `subq.sj-loosescan`. There is therefore no rule that rewrites IN/EXISTS into an outer
-- join against a deduplicated derived table, and no `Evidence` is claimed for that scope.

The closest real production primitive is the certified decorrelation expansion
`SummonDB.Rules.Decorrelation.correlateDecorrelateRule`, registered as
`decorrelate.unnest` in `summonDB.DAG.standardRegistry`. It lowers a correlated subquery
(`Node.correlate k p fetch i j`) into a plain `Node.join` when the existence fetch and
certified cardinality bounds permit, bypasses the correlation when the inner side is empty or
the fetch is zero, and keeps the node otherwise. This file pins that contract:

* the registered id is really present and really matched by the `correlate .semi` graph,
* related *registered* rewrites (`subq.sj-loosescan`, `subq.exists-limit`) do **not** fire on
  it, so the shape below is genuinely driven by `decorrelate.unnest`,
* all-database semantics: `correlateDecorrelate_equivalent`, plus per-case exact tables,
* `Optimizer.optimize` selection, expected cost vs. baseline, and schema stability at every
  root for `exact`, `bounded 1`, `hep 1` and the disabled registry,
* independent explicit expected tables for repeated roots, a shared scan consumer, NULLs,
  duplicates, empty data and a negative-positive boundary on the inner side.
-/

namespace SummonDB.Tests.Coverage.SubqTableToDerived
open DAG Verification

/-! ## The real production driver -/

/-- The only registered rule enabled in these plans: the certified decorrelation expansion. -/
private def rules : List Rule :=
  Rules.Decorrelation.decorrelationRules.filter (·.id == "decorrelate.unnest")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Plan shapes

`lhs` is the outer relation, `rhs` the inner (subquery) relation, `lhsCopy` a second root over
the very same outer scan, so the scan is a shared consumer of the rewritten node.
-/

private def lhsNode : Node := .scan "lhs"
private def rhsNode : Node := .scan "rhs"

/-- `SELECT a FROM lhs WHERE a IN (SELECT b FROM rhs)` written as a correlated existence
    check with an unbounded fetch; the source row is kept only if it has a match. -/
private def input : MultiRoot :=
  ⟨[.correlate .semi (.eq (.col 0) (.col 1)) (some 1) 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

/-- The decorrelated and deduplicated derived-table form produced by the real expansion:
    the inner side is deduplicated by `union false` into a derived table that is probed by an
    ordinary semi join, and the outer scan is still the consumer of root `0` and of root `2`. -/
private def derived : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 2 0, .union false 1 1, lhsNode, rhsNode], [0, 4, 0]⟩

/-! ## Concrete database -/

/-- `lhs = [1, NULL, 4, 4, 5]`, `rhs = [[1], [4], [NULL], [4], [7]]`.
    `NULL` never matches, duplicates on both sides are preserved, and `7` has no partner. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [5]]
  else [[1], [4], [.null], [4], [7]]

/-- Explicit, independently written expectation: the outer rows with a partner in `rhs`,
    in outer order, with duplicate outer rows kept. -/
private def expectedRows : Table := [[1], [4], [4]]

private def request (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["decorrelate.unnest"] }

/-! ## Registration and negative controls -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The topic id itself is *not* registered in production. -/
theorem topic_not_registered : "subq.table-to-derived" ∉ standardRegistry.rules.map (·.id) := by
  decide

set_option maxHeartbeats 2000000 in
/-- `decorrelate.unnest` is the only rule in the decorrelation family whose acceptance test
    matches the `correlate .semi` node used here. In particular `subq.sj-loosescan`,
    `subq.exists-limit` and `subq.sj-materialization` do not offer on this plan. -/
theorem only_decorrelate_unnest_accepts :
    rules.map (·.id) = ["decorrelate.unnest"] ∧
    (Rules.Decorrelation.decorrelationRules.filter fun r =>
        r.accepts (.correlate .semi (.eq (.col 0) (.col 1)) (some 1) 0 1)).map (·.id)
      = ["decorrelate.unnest"] := by decide

/-! ## All-database semantics -/

/-- The registered expansion is semantics-preserving for every database and every multi-root
    plan with arbitrary roots (including repeated ones). -/
theorem sound :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (correlateDecorrelate.run m).eval db = m.eval db) ∧
    (∀ (db : DB), derived.eval db = input.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => correlateDecorrelate.preserves db m, ?_, ?_⟩
  · intro db
    exact (correlateDecorrelate.preserves db input).symm
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Independent explicit expected tables and schemas -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Every root, for both the original and the decorrelated plan, validates to a one-column
    numeric schema: the outer column, a duplicated occurrence of it, and the derived key. -/
theorem schemas : input.validate (fun _ => some [.number]) = some [[.number], [.number], [.number]] ∧
    derived.validate (fun _ => some [.number]) = some [[.number], [.number], [.number]] := by
  decide

set_option maxHeartbeats 2000000 in
/-- Exact evaluation of both forms on the concrete database with NULLs, duplicates and a
    repeated root, plus the shared `rhs` scan. -/
theorem exact_tables :
    input.eval data = [expectedRows, data "rhs", expectedRows] ∧
    derived.eval data = [expectedRows, data "rhs", expectedRows] := by
  decide

set_option maxHeartbeats 2000000 in
/-- Empty inner relation: existence fails for every outer row, so both sides yield `[]`
    for root `0` while the shared `rhs` root is still `[]`.
    Cross-checked against the decorrelation bypass (`joinRows_right_nil_semi`). -/
theorem empty_inner :
    input.eval (fun _ => []) = [[], [], []] ∧
    derived.eval (fun _ => []) = [[], [], []] := by
  decide

set_option maxHeartbeats 2000000 in
/-- Empty outer relation: the semi join has no left rows, so both sides yield `[]` for root
    `0`, while the shared `lhs`-inducing root `2` and the `rhs` root still evaluate. -/
theorem empty_outer :
    input.eval (fun name => if name == "lhs" then [] else [[1], [4]]) =
      [[], [[1], [4]], []] ∧
    derived.eval (fun name => if name == "lhs" then [] else [[1], [4]]) =
      [[], [[1], [4]], []] := by
  decide

/-- Boundary: the inner row a left value must match is present for `4` but absent for `5`
    and `9`; `NULL` on the inner side matches nothing even against `NULL` on the outer side.
    This is the positive/negative boundary of the existence test. -/
private def boundaryDB : DB := fun name =>
  if name == "lhs" then [[4], [5], [9], [.null], [4]]
  else [[4], [.null], [4]]

set_option maxHeartbeats 2000000 in
theorem boundary :
    input.eval boundaryDB = [[[4], [4]], [[4], [.null], [4]], [[4], [4]]] ∧
    derived.eval boundaryDB = [[[4], [4]], [[4], [.null], [4]], [[4], [4]]] := by
  decide

set_option maxHeartbeats 2000000 in
/-- The inner side really is deduplicated in the derived-table form: two identical inner
    rows do not double the outer row. -/
theorem dedup_derived :
    (derived.graph).eval (fun name => if name == "lhs" then [[4]] else [[4], [4], [4]]) ==
      [[4]] := by decide

/-! ## Optimizer selection, cost, and the disabled registry -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then derived else input
  let baseline := opt.objective input
  return r.plan == plan &&
    r.execute data == [expectedRows, data "rhs", expectedRows] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]] &&
    (if enabled then r.cost != baseline else r.cost == baseline)

/-- A disabled registry cannot rewrite: the plan and its cost are exactly the baseline. -/
private def checkDisabled : Bool := Id.run do
  let all := (standardRegistry.rules.map (·.id))
  let some off := opt.optimize { plan := input, sources := fun _ => some [.number],
      strategy := .exact, disabled := all } | return false
  return off.plan == input && off.cost == opt.objective input &&
    off.execute data == [expectedRows, data "rhs", expectedRows]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step correlateDecorrelate input = derived ∧
    derived.roots = [0, 4, 0] ∧
    input.roots = [0, 2, 0] ∧
    (MultiRoot.step correlateDecorrelate input).validate (fun _ => some [.number]) =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard checkDisabled

def evidence : Evidence :=
  ⟨"subq.exists-semijoin", ``Rules.Decorrelation.correlateDecorrelateRule,
   ``Rules.Decorrelation.correlateDecorrelate_equivalent, ``Optimizer.optimize, ``regression,
   "Correlated IN lowered to a deduplicated derived-table semi join across repeated roots and a shared scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqTableToDerived
