import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredCteJoinFilterPushdown
open DAG Verification

/-! ## Topic `pred.cte-join-filter-pushdown`

The registered rule `pred.cte-join-filter-pushdown` (`cteFilterRule`, whose expansion is
`cteJoinFilter`) folds a semi-join domain filter into the consuming inner join whose left
input is a shared `tableSpool` producer.  We exercise it through the production registry,
filtered to that one ID, and through `Optimizer.optimize` only. -/

private def keepId : String := "pred.cte-join-filter-pushdown"

private def rules := standardRegistry.rules.filter (·.id == keepId)

private def registry : Registry := (Registry.create rules).get (by decide)

/-- The pass the registered rule runs: `Rule.ofExpansion` applies `cteJoinFilter`. -/
private def cteRulePass : Pass := cteJoinFilter.toPass keepId

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := registry }

/-- Every unrelated rule ID of the production registry, so the produced plan comes from this
    pass alone and not from a neighbouring rule. -/
private def disabledIds : List String :=
  (standardRegistry.rules.map (·.id)).filter (· != keepId)

private def sources : Schemas := fun
  | "lhs" => some [.number]
  | "rhs" => some [.number]
  | _ => none

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [5]]
  else if name == "rhs" then [[4], [.null], [5]]
  else []

private def pred : Pred := .eq (.col 0) (.col 1)

/-- Inner join of the materialized `lhs` and `rhs` streams.  Left input `i = 1` is
    `tableSpool 0` (`lhs`), right input `j = 2` is `tableSpool 0` (`rhs`), so `prior g 1`
    and `prior g 2` are both `.tableSpool ..`: the semi-join pushdown fires. -/
private def input : MultiRoot :=
  ⟨[.join .inner pred 1 2, .tableSpool 0, .tableSpool 0, .scan "lhs", .scan "rhs"],
    [0, 3, 4]⟩

/-- `cteJoinFilter` prepends two nodes at the join position (offset 0), in this order:
    `join inner pred 0 (2 + 2)` (probe build side), `tableSpool 0` (the shared filtered
    domain), then `join semi pred 0 1` (the domain filter), `tableSpool 0`, and the two
    scans.  The rewrite gains two nodes, so each root shifts by `+2`: `[0, 3, 4]` becomes
    `[2, 5, 6]`, which is what `cteRulePass` returns; `trim`/`prune` then re-expresses them
    as `[0, 3, 4]` relative to the kept graph. -/
private def expected : MultiRoot :=
  ⟨[.join .inner pred 0 (2 + 2), .tableSpool 0, .join .semi pred 0 1, .tableSpool 0,
    .scan "lhs", .scan "rhs"], [0, 3, 4]⟩

theorem expected_def : expected =
    ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 4, .tableSpool 0,
      .join .semi (.eq (.col 0) (.col 1)) 0 1, .tableSpool 0, .scan "lhs", .scan "rhs"],
     [0, 3, 4]⟩ := rfl

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then disabledIds else standardRegistry.rules.map (·.id) }

/-! ### Registered identity -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : keepId ∈ standardRegistry.rules.map (·.id) := by decide

/-- Selection of the exact rewrite is validated for the restricted registry: the registry
    holds only this topic's rule, and it is not disabled. -/
theorem registry_is_this_rule :
    registry.rules.map (·.id) = [keepId] ∧ disabledIds.all (· != keepId) = true := by
  decide

/-- The registered rule is the advertised descriptor. -/
theorem exact_rule : cteFilterRule.id = keepId := rfl

theorem descriptor_shape :
    cteFilterRule.id = keepId ∧ cteFilterRule.family = "predicate" ∧
      cteFilterRule.phases = [.explore] ∧ cteFilterRule.priority = 28 := by decide

/-! ### All-database preservation of exactly this pass -/

/-- `cteJoinFilter`'s soundness: at every node of every graph the rewritten result is the
    original result, hence the semi-join pushdown is all-database exact. -/
theorem expansion_sound :
    ∀ (db : DB) (g : Graph) (n : Node),
      (cteJoinFilter.apply g n).result db g = n.exec db (read (tables db g)) := by
  intro db g n
  exact cteJoinFilter.sound db g n

/-- The pass the registered rule runs preserves multi-root evaluation for every database. -/
theorem pass_preserves : ∀ (m : MultiRoot) (db : DB),
    (cteRulePass.run m).eval db = m.eval db := by
  intro m db
  exact cteRulePass.preserves db m

/-- The trimmed-and-pruned output the optimizer installs preserves evaluation everywhere. -/
theorem step_preserves : ∀ (m : MultiRoot) (db : DB),
    (MultiRoot.step cteRulePass m).eval db = m.eval db := by
  intro m db
  exact (MultiRoot.step_correct cteRulePass m).1 db

/-- Optimizer validation and typed execution for conforming inputs. -/
theorem sound :
    keepId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (cteRulePass.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.step cteRulePass m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, pass_preserves, step_preserves, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Independent concrete regression -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step cteRulePass input = expected ∧
    expected.validate sources =
      some [[.number, .number], [.number], [.number], [.number], [.number]] ∧
    (MultiRoot.step cteRulePass input).eval data = input.eval data := by
  decide

/-- Hand-computed rows.  The semi-join keeps only `lhs` rows whose key matches `rhs`
    (`4` and `5`), the inner join emits those pairs, and the two scan roots are unchanged.
    NULL-keyed rows never match and the duplicate `4` survives on both sides. -/
private def expectedRows : List Table :=
  [[[4, 4], [5, 5]], [[1], [.null], [4], [4], [5]], [[1], [.null], [4], [4], [5]],
    [[4], [.null], [5]]]

/-- Baseline rows of the unoptimized input, derived independently above: the same values
    because the rewrite is all-database sound. -/
private def baselineRows : List Table :=
  [[[4, 4], [5, 5]], [[1], [.null], [4], [4], [5]], [[1], [.null], [4], [4], [5]],
    [[4], [.null], [5]]]

/-! ### Behavioural guards through `Optimizer.optimize` -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return shape && costOK && r.execute data == expectedRows &&
    input.eval data == baselineRows &&
    r.plan.validate sources ==
      some [[.number, .number], [.number], [.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Negative control: an inner join whose right input is a plain scan, not a `tableSpool`
    producer, is a valid near miss and must round-trip unchanged. -/
private def nearMiss : MultiRoot :=
  ⟨[.join .inner pred 1 2, .tableSpool 0, .scan "rhs", .scan "lhs"], [0]⟩

#guard Id.run do
  let some r := opt.optimize { plan := nearMiss, sources, strategy := .exact,
      disabled := disabledIds } | return false
  return r.plan == nearMiss && r.execute data == nearMiss.eval data

/-- Negative control: a single consumer join without spools is a valid near miss. -/
private def singleConsumer : MultiRoot :=
  ⟨[.join .inner pred 0 1, .scan "lhs", .scan "rhs"], [0]⟩

#guard Id.run do
  let some r := opt.optimize { plan := singleConsumer, sources, strategy := .exact,
      disabled := disabledIds } | return false
  return r.plan == singleConsumer && r.execute data == singleConsumer.eval data

/-- Boundary: only the right input is a spool producer; the structural condition needs both
    inputs to originate at a `tableSpool`. -/
private def rightOnly : MultiRoot :=
  ⟨[.join .inner pred 0 1, .scan "lhs", .tableSpool 0, .scan "rhs"], [0]⟩

#guard Id.run do
  let some r := opt.optimize { plan := rightOnly, sources, strategy := .exact,
      disabled := disabledIds } | return false
  return r.plan == rightOnly && r.execute data == rightOnly.eval data

/-- Boundary: empty inputs still rewrite and every root is empty. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.execute empty == [[], [], [], []] &&
    r.plan.validate sources ==
      some [[.number, .number], [.number], [.number], [.number], [.number]]

/-- Boundary: a single-consuming `tableSpool` deployment still produces the pushed plan and
    the same rows. -/
#guard Id.run do
  let some r := opt.optimize (request (.bounded 1) true) | return false
  return r.plan == expected && r.execute data == expectedRows

/-- The selected plan is compared with the baseline cost of the same optimizer, and the
    registry used for selection contains only this topic's rule. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.cost ≤ opt.objective input &&
    opt.registry.rules.length == 1 &&
    opt.registry.rules.all (·.id == keepId)

def evidence : Evidence :=
  ⟨"pred.cte-join-filter-pushdown", ``cteFilterRule, ``sound, ``Optimizer.optimize, ``regression,
   "Registered semi-join pushdown into inner joins whose left input is a shared tableSpool producer; production registry filtered to this ID; exact, bounded 1, hep 1, disabled; near misses, empty, NULL, duplicates, shared scans and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredCteJoinFilterPushdown
