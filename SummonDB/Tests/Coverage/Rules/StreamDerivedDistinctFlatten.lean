import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage contract for `stream.derived-distinct-flatten`

-- GAP: the topic's production feature is absent from this build. There is no production
-- declaration named `flattenDerivedDistinctSelect` or `distinct_flatMap_distinct_mem`, and no
-- rule id `stream.derived-distinct-flatten` (nor any `stream.`-prefixed rule id) is registered
-- in `standardRegistry.rules`. No `Evidence` is emitted for that topic. The assertions below
-- are a focused executable contract on the closest REAL production primitive: the registered
-- `setop.distinct-absorption` rule (`DAG.setOpDistinctAbsorptionRule`), whose rewrite is
-- `setRows false` (`Table.eraseDups`) absorption through a nested `UNION DISTINCT`.
-/

namespace SummonDB.Tests.Coverage.StreamDerivedDistinctFlatten

open DAG Verification

/-! ## The production rule under test: `setop.distinct-absorption` -/

private def rules : List Rule :=
  setOperationFamily.filter (·.id == "setop.distinct-absorption")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 10000 },
    registry := (Registry.create rules).get (by decide) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "setop.distinct-absorption" ∈ standardRegistry.rules.map (·.id) := by decide

private theorem registered_singleton :
    rules.map (·.id) = ["setop.distinct-absorption"] := by decide

/-! ## Shape of the rewrite

`union false i j` is `SELECT DISTINCT` over the concatenation of its inputs. When one input is
itself a `union false` block (a derived `SELECT DISTINCT` block), the outer dedup subsumes the
inner one, so re-expressing the inner block as `union true` (UNION ALL) is membership-exact
under the outer deduplication: `setRows false (setRows false (a ++ b) ++ c)` equals
`setRows false (setRows true (a ++ b) ++ c)`.

Nodes are listed head-first (offset 0 = head). `prior g i` views the node at offset `i`
relative to the current position; a `union false a b` at offset `i` appears in `prior` as
`union false (a+1) (b+1)` because each step shifts indices by one.

For `g = [.union false 0 1, .union false 0 1, .scan "t1", .scan "t2", .scan "t3"]`:
* the head `union false 0 1` has `prior g 0 = .union false 1 2` (the nested distinct block);
* the rule rewrites that into `[.union false 0 (1+1), .union true 1 2]`, i.e. the outer
  `union false 0 2` followed by the inner `union true 1 2`. Rebuilding shifts the tail by the
  two inserted nodes, giving the flattened graph below. -/

/-- Outer `SELECT DISTINCT` over a nested derived `SELECT DISTINCT` block and a scan. -/
private def original : Graph :=
  [.union false 0 1, .union false 0 1, .scan "t1", .scan "t2", .scan "t3"]

/-- The flattened plan: the derived block becomes `UNION ALL` under the outer dedup,
with the unreachable inner distinct slot replaced by an empty `.values` node. -/
private def flattened : Graph :=
  [.union false 0 2, .union true 1 2, .values [] [], .scan "t1", .scan "t2", .scan "t3"]

set_option maxHeartbeats 1000000 in
private theorem rewrite_shape :
    setOpDistinctAbsorptionRule.apply
      [.union false 0 1, .scan "t1", .scan "t2", .scan "t3"]
      (.union false 0 1) =
      { nodes := [.union false 0 2, .union true 1 2], output := 0 } := rfl

private def roots : List Nat := [0, 4, 0]

private def input : MultiRoot := ⟨original, roots⟩

private def expectedPlan : MultiRoot := ⟨flattened, [0, 5, 0]⟩

private def sources : Schemas := fun _ => some [.number]

/-- `t1` has duplicates and a NULL; `t2` overlaps `t1`; `t3` overlaps and duplicates. -/
private def data : DB := fun name =>
  if name == "t1" then [[1], [1], [.null], [7]]
  else if name == "t2" then [[1], [9], [9]]
  else [[7], [9], [.null]]

/-- Hand-computed expected table for the deduplicated union of `t1`, `t2`, `t3`. -/
private def expectedTable : Table := [[1], [.null], [7], [9]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["setop.distinct-absorption"] }

/-! ## Soundness and typed execution of the production primitive -/

theorem sound :
    "setop.distinct-absorption" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((setOpDistinctAbsorptionRule.toPass "setop.distinct-absorption").run m).eval db =
        m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact (setOpDistinctAbsorptionRule.toPass "setop.distinct-absorption").preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## The absorption law: membership-exactness under the outer deduplication -/

private theorem absorption_membership :
    ∀ (db : DB), (MultiRoot.eval db input) = (MultiRoot.eval db expectedPlan) := by
  intro db
  exact ((setOpDistinctAbsorptionRule.toPass "setop.distinct-absorption").preserves db input).symm

/-! ## Independent expected tables and schemas at every root -/

set_option maxHeartbeats 1000000 in
private theorem regression :
    MultiRoot.step (setOpDistinctAbsorptionRule.toPass "setop.distinct-absorption") input =
      expectedPlan ∧
    expectedPlan.validate sources = some [[.number], [.number], [.number]] ∧
    input.validate sources = some [[.number], [.number], [.number]] := by decide

set_option maxHeartbeats 1000000 in
private theorem expected_evaluation :
    MultiRoot.eval data input = [expectedTable, data "t3", expectedTable] ∧
    MultiRoot.eval data expectedPlan = [expectedTable, data "t3", expectedTable] := by decide

/-! ## The optimizer selects the flattened plan at the expected cost -/

private def checkEnabled (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  let baseline := opt.objective input
  return r.plan == expectedPlan &&
    r.execute data == [expectedTable, data "t3", expectedTable] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.cost < baseline

private def checkDisabled (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy false) | return false
  let baseline := opt.objective input
  return r.plan == input &&
    r.execute data == [expectedTable, data "t3", expectedTable] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.cost == baseline

#guard checkEnabled .exact
#guard checkEnabled (.bounded 1)
#guard checkEnabled (.hep 1)
#guard checkDisabled .exact

/-! ## Valid near misses: the rule must not fire on non-dedup or non-set-op nodes -/

set_option maxHeartbeats 1000000 in
private theorem near_miss_union_all_outer :
    setOpDistinctAbsorptionRule.apply
      [.union false 0 1, .scan "t1", .scan "t2", .scan "t3"]
      (.union true 0 1) =
      .keep (.union true 0 1) := rfl

set_option maxHeartbeats 1000000 in
private theorem near_miss_plain_union_distinct :
    setOpDistinctAbsorptionRule.apply
      [.scan "t1", .scan "t2"]
      (.union false 0 1) =
      .keep (.union false 0 1) := rfl

set_option maxHeartbeats 1000000 in
private theorem near_miss_filter :
    setOpDistinctAbsorptionRule.apply
      [.scan "t1"]
      (.filter (.gt (.col 0) (.lit 0)) 0) =
      .keep (.filter (.gt (.col 0) (.lit 0)) 0) := rfl

/-! ## Boundary data: empty relations and duplicate-only relations -/

private def emptyDB : DB := fun _ => []

private def dupDB : DB := fun _ => [[5], [5], [5]]

set_option maxHeartbeats 1000000 in
private theorem empty_data :
    MultiRoot.eval emptyDB input = [[], [], []] ∧
    MultiRoot.eval emptyDB expectedPlan = [[], [], []] := by decide

set_option maxHeartbeats 1000000 in
private theorem dup_only_data :
    MultiRoot.eval dupDB input = [[[5]], [[5], [5], [5]], [[5]]] ∧
    MultiRoot.eval dupDB expectedPlan = [[[5]], [[5], [5], [5]], [[5]]] := by decide

/-- The outer deduplication is idempotent on values: re-deduplicating an already deduplicated
table leaves the membership set unchanged (the reason absorbing the inner dedup is exact). -/
private theorem dedup_idempotent_set (t : Table) :
    SetEq t.eraseDups.eraseDups t.eraseDups :=
  SetEq.eraseDups_congr (SetEq.eraseDups_self t)

end SummonDB.Tests.Coverage.StreamDerivedDistinctFlatten
