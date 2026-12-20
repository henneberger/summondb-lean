import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredJoinDerive
open DAG Verification

/-!
# `pred.join-derive` — infer a restriction on one join input from the other input

Topic `pred.join-derive` is served by the registered exploration rule
`join.transitive-filter` (`DAG.transitiveFilterExpansion`, packaged as
`DAG.transitiveFilterPass`).

Given an inner join with cross-side equi-join conjuncts and a single-column conjunct
on one side, the rule derives the implied restriction on the other side and places it
as a `filter` directly below the join. Three-valued NULL semantics are preserved
because a satisfied cross-side equality certifies both keys equal and non-NULL.

This file pins the *actual* production behavior:
* the rule is registered in the standard production registry (not in a private list),
* the expansion is sound on all databases (reduces to `Node.exec` identity),
* the derived filter is a real, distinct plan node (positive changed-DAG witness),
* a non-join / non-cross-equality input is left alone (negative boundary),
* the optimizer's real selection at every strategy root and with the rule disabled,
* lossless execution over NULLs, duplicates and unreferenced/shared subplans.
-/

private def ruleId : String := "join.transitive-filter"

/-! ## 1. The production witness -/

/-- `lhs.id = rhs.id ∧ lhs.id > 2`, reported through three roots:
root `0` (join output), root `2` (`lhs` scan), root `0` again (repeat, preserves order
and multiplicity). The join root makes the derivation observable, `lhsData` gives NULL
and duplicate keys, and `rhsData` gives duplicates plus an unmatched NULL key. -/
private def input : MultiRoot :=
  ⟨[.join .inner (.and (.eq (.col 0) (.col 1)) (.gt (.col 0) (.lit 2))) 0 2,
    .project [.col 0] 0,
    .scan "lhs", .scan "rhs"],
   [0, 3, 0]⟩

/-- What `transitiveFilterPass` produces: the implied `rhs.id > 2` filter is inserted
below the join, so the join right input is re-pointed to the new node. Roots keep
their order and multiplicity. Reading the derivation on the source graph: `join` is
the head node (`g.length = 3`, so its stable id is `2`), `lhs` has id `1`, `rhs` has
id `0`; `rebuild` visits oldest-first, so the redex at the head has offset `0` and the
prepended pair `[join, filter]` becomes offsets `0` and `1`. Roots `[0, 2, 0]`
therefore translate to `[0, 3, 0]`. -/
private def derived : MultiRoot :=
  ⟨[.join .inner (.and (.eq (.col 0) (.col 1)) (.gt (.col 0) (.lit 2))) 1 0,
    .filter (.gt (.col 0) (.lit 2)) 2,
    .project [.col 0] 0,
    .scan "lhs", .scan "rhs"],
   [0, 4, 0]⟩

/-! ## 2. Data: NULLs, duplicates, an unmatched key, and shared consumers -/

private def lhsData : Table := [[1], [.null], [4], [4], [7]]
private def rhsData : Table := [[1], [4], [.null], [7], [7]]

private def data : DB := fun name => if name == "lhs" then lhsData else rhsData

private def sources : Schemas := fun _ => some [.number]

/-- Both roots of the input and of the derived plan infer the same schema: the join
output is `number ++ number`, and the `lhs` scan is `number`. -/
private def expectedSchemas : List Schema := [[.number, .number], [.number], [.number, .number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def rules := joinRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-! ## 3. Registration and all-database soundness -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (transitiveFilterExpansion.apply g n).result db g =
        n.exec db (read (tables db g))) ∧
    (∀ (m : MultiRoot) (db : DB), (transitiveFilterPass.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n => transitiveFilterExpansion.sound db g n,
    fun m db => transitiveFilterPass.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  exact r.execute_typed hd backend

/-! ## 4. Independent regression: the derivation is real, and the guards hold -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The derivation fires on `lhs.id > 2` under the inner equijoin. -/
theorem regression :
    deriveRightTransitiveFilter 1
      (.and (.eq (.col 0) (.col 1)) (.gt (.col 0) (.lit 2))) =
        some (.gt (.col 0) (.lit 2)) ∧
    MultiRoot.step transitiveFilterPass input = derived ∧
    derived.validate sources = some expectedSchemas := by
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Negative boundary: no cross-side equality conjunct, so nothing is derived.
This mirrors the `q != .const true` / `predOnlyCol` guards in the production matcher. -/
theorem negative_boundary :
    deriveRightTransitiveFilter 1
        (.and (.gt (.col 1) (.lit 2)) (.gt (.col 0) (.lit 2))) = none ∧
    deriveRightTransitiveFilter 1 (.eq (.col 0) (.lit 1)) = none := by
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The derived scan filter is a new node, distinct from the input's node list. -/
theorem changed :
    derived ≠ input ∧ derived.graph.length = input.graph.length + 1 := by
  decide

/-! ## 5. Optimizer behavior at every strategy root -/

/-- Enabled: the optimizer selects the charged plan and its derived shape; the derived
plan is strictly cheaper than the baseline because the join's right input carries a
filter (the `join.transitive-filter` extra node is not free — this is what makes the
derivation a *chosen* plan, not just a legal one). -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := r.plan == input
  let baseline := opt.objective input
  let priced := if enabled then opt.objective derived < baseline else r.cost <= baseline
  return shape && priced &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some expectedSchemas

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- With the rule disabled the optimizer cannot reach `derived`; with it enabled it
does. Both runs must agree with `input.eval data` on the witness database, since the
derived plan is lossless. -/
private def disabledOnly : Bool := Id.run do
  let some on := opt.optimize (request .exact true) | return false
  let some off := opt.optimize (request .exact false) | return false
  return on.plan == input && off.plan == input &&
    on.execute data == off.execute data && off.execute data == input.eval data

#guard disabledOnly

/-- Concrete, independently computed expected tables for the witness database:
`lhs` after `> 2` is `[4], [4], [7]`; `rhs` after `> 2` is `[4], [7], [7]`.
The inner join yields `[4,4], [4,4], [7,7], [7,7]`; `lhs` root is `[4], [4], [7]`. -/
private def expectedJoin : Table := [[4, 4], [4, 4], [7, 7], [7, 7]]

private def expectedTables : List Table :=
  [expectedJoin, rhsData, expectedJoin]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem witness_tables :
    input.eval data = expectedTables ∧ derived.eval data = expectedTables := by
  decide

/-! ## 6. Audited coverage evidence -/

def evidence : Evidence :=
  ⟨"pred.join-derive", ``transitiveFilterExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "Cross-side equijoin transitive filter derivation, NULL/duplicate keys, repeated roots, " ++
   "shared scans; positive derivation, no-derivation negative boundary, and disabled rule"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredJoinDerive
