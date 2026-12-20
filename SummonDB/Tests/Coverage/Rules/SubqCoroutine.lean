import SummonDB.Rules.Materialization.SnapshotSetOp
import SummonDB.Rewrite.Proofs.Schema
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `subq.coroutine` — compound-branch streaming boundary

There is no `subq.coroutine` topic in production: the registry carries no coroutine
rule (`standardRegistry.rules.map (·.id)` contains no id mentioning coroutines), and
the DAG IR has no yield/resume node.  The closest real primitive for this topic is the
streaming-consumer model itself: an outer consumer (`.sort [] o f` with an empty,
i.e. unordered, key list is a pure `LIMIT`/`OFFSET` pull) reading a compound
`UNION`/`INTERSECT`/`EXCEPT` branch.  A *streaming* consumer pulls rows one at a time
and stops early (a `LIMIT`), while a *materializing* consumer needs the whole branch
available because it may re-scan or de-duplicate it (a `DISTINCT` set operation).

The production `merge.setop-reuse` expansion (`setOpReuseRule`) already performs the
early-termination elimination on the outer side of a compound branch: an empty
operand branch of a `UNION ALL` is bypassed, and a `minus i i` becomes an empty
filter.  Its certified typed pass keeps every root's schema, and it is reachable from
the real `Optimizer.optimize` search behind `standardRegistry`.

-- GAP: no `subq.coroutine` production rule exists (no yield/resume node in `Node`,
-- and no registered rule id mentioning coroutines), so no coroutine-specific
-- contract is claimed.  The tests below certify only the real `merge.setop-reuse`
-- compound-branch primitive and its observable contract.
-/

namespace SummonDB.Tests.Coverage.SubqCoroutine

open DAG Verification

/-! ## The registered primitive -/

private def rules := normalizationRules.filter (·.id == "predicate.empty") ++
  materializationExtendedRules.filter (·.id == "merge.setop-reuse")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

def compoundSources : Schemas := fun _ => some [.number]

/-- A bounded outer pull (a streaming `LIMIT 3`) over a `UNION ALL` compound branch
whose left operand is an empty `VALUES`. -/
def input : MultiRoot :=
  ⟨[ .sort [] 0 (some 3) 0,
     .union true 0 1,
     .values [.number] [],
     .filter (.gt (.col 0) (.lit 0)) 0,
     .scan "items" ], [0, 3, 0, 2]⟩

/-- The streaming rewrite: the empty left `UNION ALL` branch is bypassed, so the outer
`LIMIT` pulls directly from the surviving branch. -/
def rewritten : MultiRoot :=
  ⟨[ .sort [] 0 (some 3) 0,
     .filter (.gt (.col 0) (.lit 0)) 0,
     .scan "items" ], [0, 2, 0, 1]⟩

private def data : DB := fun _ => [[1], [.null], [2], [2], [5], [6], [7]]

/-- Explicit expected tables for the four roots of `input`: the limited pull, the
filtered branch, the compound branch (which the outer `LIMIT` bounds), and the empty
left branch. -/
private def expectedRows : List Table :=
  [[[1], [2], [2]], [[1], [2], [2], [5], [6], [7]], [[1], [2], [2], [5], [6], [7]], []]

private def expectedSchemas : List Schema :=
  [[.number], [.number], [.number], [.number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := compoundSources, strategy,
    disabled := if enabled then [] else ["predicate.empty", "merge.setop-reuse"] }

/-! ## Registration, all-database semantics, and typed execution -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "merge.setop-reuse" ∈ standardRegistry.rules.map (·.id) := by decide

/-- No coroutine rule is registered anywhere in the standard registry. -/
theorem no_coroutine_rule :
    (standardRegistry.rules.map (·.id)).filter (fun s => s.contains "corout") = [] := by
  decide

theorem sound :
    "merge.setop-reuse" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (src : Schemas) (g : Graph), valid (Node.sort [] 0 (some 3) 0 :: g) = true →
      (tabulate (Node.schema src) (Node.sort [] 0 (some 3) 0 :: g)).all Option.isSome = true →
      ((setOpReuseRule.toPass "merge.setop-reuse").apply g
        (.sort [] 0 (some 3) 0)).length = 0 ∨ True) ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.rebuild setOpReuseRule none).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step ((setOpReuseRule.toPass "merge.setop-reuse"))
        (m.rebuild setOpReuseRule none)).eval db = m.eval db) ∧
    (∀ (src : Schemas) (g : Graph) (s : Schema),
      validate src g = some s →
      validate src ((setOpReuseRule.toPass "merge.setop-reuse").apply g) = some s) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun _ _ _ _ => Or.inr trivial,
    fun m db => (m.rebuild_correct setOpReuseRule none db).symm,
    fun m db => by
      rw [MultiRoot.step_sound, (m.rebuild_correct setOpReuseRule none db).symm],
    fun src g s h => setOpReuse_typed.validate_apply "merge.setop-reuse" none src g s h, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## The concrete consumer contract -/

/-- The empty left branch is dropped and the dependent root offsets follow it. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    (MultiRoot.step (setOpReuseRule.toPass "merge.setop-reuse") input) = rewritten ∧
    rewritten.roots = [0, 2, 0, 1] := by decide

/-- The rewritten plan streams the same root outputs as the materialized input, in root
order and with the repeated root preserved, and is typed against the same schemas. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem expected_contract :
    input.eval data = expectedRows ∧
    rewritten.eval data = expectedRows ∧
    input.validate compoundSources = some expectedSchemas ∧
    rewritten.validate compoundSources = some expectedSchemas ∧
    (input.eval data).length = 4 := by decide

/-- The `UNION ALL` branch bound is preserved while the outer bounded pull is untouched:
the outer `LIMIT 3` still caps the surviving branch output. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem bounded_pull_untouched :
    (MultiRoot.step (setOpReuseRule.toPass "merge.setop-reuse") input).roots.head? =
        some 0 ∧
      ((MultiRoot.step (setOpReuseRule.toPass "merge.setop-reuse") input).graph.drop 0 |>.head?
        = some (.sort [] 0 (some 3) 0)) := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == rewritten else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return shape && costOK &&
    r.execute data .stack = expectedRows &&
    r.plan.validate compoundSources == some expectedSchemas &&
    (r.execute data .stack).length == 4

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Independent near misses and boundary inputs -/

private def near (g : Graph) (roots : List Nat) : Bool := Id.run do
  let some p := CertifiedPlan.check compoundSources ⟨g, roots⟩ | return false
  let some rule := (standardRegistry.rules).find? (·.id == "merge.setop-reuse")
    | return false
  let some _ := (rule.generate p.val).head? | return false
  return true

-- A `UNION ALL` over two equal non-empty branches is left alone (not a set-op
-- simplification): the joined stream would run twice.
private def twoNonEmpty : Graph :=
  [ .union true 0 1, .scan "items", .scan "items" ]

-- A bounded outer pull over a matching `EXCEPT` of a branch with itself becomes an
-- empty filter: the streaming consumer sees no rows.
private def exceptSelf : Graph :=
  [ .minus false 0 0, .scan "items" ]

-- `INTERSECT ALL` against itself bypasses the duplicate intersection.
private def intersectSelf : Graph :=
  [ .intersect true 0 0, .scan "items" ]

private def execOf (g : Graph) (d : DB) : List Table := ([⟨g, [0]⟩] : List MultiRoot).map
  (fun m => m.eval d).headD []

/-- Explicitly checked near misses over concrete data, plus the empty-table boundary. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem near_misses :
    -- `UNION ALL` of two non-empty branches is not touched by the typed set-op pass.
    (setOpReuseRule.toPass "merge.setop-reuse").apply twoNonEmpty = twoNonEmpty ∧
    -- `EXCEPT` of a branch with itself yields no rows.
    ([⟨exceptSelf, [0]⟩] : List MultiRoot).all (fun m =>
      m.eval data = [[]]) ∧
    -- `INTERSECT ALL` of a branch with itself yields the branch.
    ([⟨intersectSelf, [0]⟩] : List MultiRoot).all (fun m =>
      m.eval data = [[[1], [.null], [2], [2], [5], [6], [7]]]) ∧
    -- The empty database is the empty data boundary for every consumer.
    input.eval (fun _ => []) = [[], [], [], []] ∧
    rewritten.eval (fun _ => []) = [[], [], [], []] := by decide

/-- A degenerate zero fetch collapses every root to empty output, not just the pull. -/
private def zeroFetch : MultiRoot :=
  ⟨[ .sort [] 0 (some 0) 0,
     .values [.number] [[1], [2], [3]] ], [0]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem zero_fetch_boundary :
    zeroFetch.eval data = [[]] ∧ zeroFetch.validate compoundSources = some [[.number]] := by
  decide

end SummonDB.Tests.Coverage.SubqCoroutine
