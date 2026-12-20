import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColPrewhereStage
open DAG Verification

/-!
## Staged multi-column filter ordering (PREWHERE) — real production primitive

The catalog entry "staged multi-column filter ordering (PREWHERE) by I/O cost and
selectivity" is realised in production by the static columnar I/O rank `prewhereRank`
and the reordering expansion `prewhereOrderRule`:

* `SummonDB.DAG.prewhereRank : Pred → Nat` — static I/O + selectivity priority
  (`0` constants, `1` single-column `IS NULL`, `2` point equality / `notDistinct`,
  `3` single-column range, `4` negated NULL test, `5` compound/multi-column).
* `SummonDB.DAG.prewhereOrderRule : DAG.Expansion` — rewrites a
  `filter (.and a b) i` node to `filter (.and b a) i` whenever
  `prewhereRank b < prewhereRank a`, so the cheaper, more selective single-column test
  runs first; every other node is kept verbatim.

The rule is **registered** in the real standard registry as `storage.prewhere-order`
(`SummonDB.DAG.storageRules`, family `storage`, `explore` phase, priority 52).
The catalog topic id and the registered rule id deliberately differ.

This module therefore exercises the actual production rule and the actual
`Optimizer.optimize` selection at `exact`, `bounded 1`, `hep 1` and disabled, with:

* root order/multiplicity preserved and independently tabulated per-root schemas,
* an independent expected row table (NULLs, duplicate rows),
* explicit positive and negative boundaries on `prewhereRank`,
* negative boundary guards on conjunctions that must **not** be rewritten,
* duplicate conjunct columns, empty data, and a shared consumer of the filtered root.

-- GAP: production models PREWHERE as a *reordering of the two conjuncts of a single
-- `filter` node* by static I/O rank.  It does not build an explicit row mask, does not
-- skip granules/pages, and does not sequence multiple filter stages.  The statements
-- below therefore only claim the operand commutation and the rank order, never a
-- physical mask/paging behaviour.
--/

/-! ## The production rewrite and rank -/

/-- The implementation named by the registered `storage.prewhere-order` rule. -/
private def prewhere := prewhereOrderRule

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- `prewhereRank` is the static priority the rule compares: positive ordering across the
cheap classes and the costliest compound class, plus the strict inequality the rule uses. -/
theorem rank_table :
    prewhereRank (.const true) = 0 ∧
    prewhereRank .unknown = 0 ∧
    prewhereRank (.isNull (.col 1)) = 1 ∧
    prewhereRank (.eq (.col 0) (.lit 500)) = 2 ∧
    prewhereRank (.eq (.lit 500) (.col 0)) = 2 ∧
    prewhereRank (.notDistinct (.col 0) (.lit 1)) = 2 ∧
    prewhereRank (.gt (.col 0) (.lit 3)) = 3 ∧
    prewhereRank (.neg (.isNull (.col 2))) = 4 ∧
    -- positive boundary: a multi-column/compound predicate is the most expensive rank
    prewhereRank (.eq (.col 1) (.col 1)) = 5 ∧
    prewhereRank (.and (.gt (.col 0) (.lit 1)) (.gt (.col 1) (.lit 2))) = 5 ∧
    -- the strict inequality the rule keys on
    prewhereRank (.eq (.col 0) (.lit 500)) < prewhereRank (.gt (.col 1) (.lit 9)) ∧
    ¬ (prewhereRank (.gt (.col 1) (.lit 9)) < prewhereRank (.eq (.col 0) (.lit 500))) := by
  decide

/-! ## Registration in the real standard registry -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The rule really is registered in `standardRegistry` under `storage.prewhere-order`. -/
theorem registered :
    "storage.prewhere-order" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Exactly one registered rule carries the id, and the catalog topic id is not itself a
registered rule id (topic id ≠ registered rule id). -/
theorem registered_descriptor :
    (standardRegistry.rules.filter (·.id == "storage.prewhere-order")).length = 1 ∧
    (standardRegistry.rules.filter (·.id == "col.prewhere-stage")).length = 0 := by decide

/-! ## Soundness of the real production expansion -/

/-- `prewhereOrderRule` preserves the evaluated table of every node in every graph and
every database: a conjunction of predicates commutes. -/
theorem sound_rule :
    "storage.prewhere-order" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (prewhere.apply g n).result db g = n.exec db (read (tables db g))) := by
  refine ⟨registered, fun db g n => ?_⟩
  exact prewhere.sound db g n

/-- A whole `MultiRoot` keeps its semantics and its root list under the registered
expansion's pass: root order and repeated roots are preserved. -/
theorem sound_pass (db : DB) (m : MultiRoot) :
    (m.rebuild prewhere none).eval db = m.eval db ∧
    (m.rebuild prewhere none).roots.length = m.roots.length :=
  ⟨MultiRoot.rebuild_correct prewhere none db m, by simp [MultiRoot.rebuild]⟩

/-! ## Concrete optimizer fixtures -/

/-- Only the real registered PREWHERE rule is enabled. -/
private def rules := standardRegistry.rules.filter (·.id == "storage.prewhere-order")

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Plan: a shared scan consumed by
`filter (status = 500 ∧ amount > 9)` and by `filter (country = country)`, with root `0`
listed twice and root `1` in the middle and at the end (`[0, 0, 1, 2]`).  The outer
conjunction starts with the cheap integer point equality `status = 500` (`rank 2`) and
ends with the range comparison `amount > 9` (`rank 3`), so PREWHERE swaps the conjuncts. -/
private def input : MultiRoot :=
  ⟨[ .filter (.and (.gt (.col 2) (.lit 9)) (.eq (.col 0) (.lit 500))) 0,
     .filter (.eq (.col 1) (.col 1)) 0,
     .scan "events"], [0, 0, 1, 2]⟩

/-- Expected rewrite: the cheaper point equality becomes the leading conjunct. -/
private def pushed : MultiRoot :=
  ⟨[ .filter (.and (.eq (.col 0) (.lit 500)) (.gt (.col 2) (.lit 9))) 0,
     .filter (.eq (.col 1) (.col 1)) 0,
     .scan "events"], [0, 0, 1, 2]⟩

private def sources : Schemas := fun _ => some [.number, .number, .number]

/-- Independent fixture rows for `(status, country, amount)`: a NULL status, a duplicated
row pair, a row whose status matches but whose range fails, a row whose status fails, and
a row that matches both. -/
private def data : DB := fun name =>
  if name == "events" then
    [[500, 7, 12], [500, 7, 12], [500, 7, 3], [.null, 7, 40], [400, 7, 99], [500, 8, 20]]
  else []

/-- Independent expected table for root `0`: keep `status = 500 ∧ amount > 9`, i.e. row
positions 0, 1 and 5.  Position is preserved and the duplicate pair survives. -/
private def expectedRoot : Table := [[500, 7, 12], [500, 7, 12], [500, 8, 20]]

/-- Independent expected table for root `1` (`country = country`, true for every non-NULL
value): the whole scan. -/
private def expectedCountry : Table :=
  [[500, 7, 12], [500, 7, 12], [500, 7, 3], [.null, 7, 40], [400, 7, 99], [500, 8, 20]]

/-- Independent expected multi-root result: root order `[0, 0, 1, 2]` and the duplicate
root `0` are both preserved; root `2` is the shared raw scan. -/
private def expected : List Table :=
  [expectedRoot, expectedRoot, expectedCountry, data "events"]

/-- Independent explicit per-root schema table. -/
private def schemas : Option (List Schema) :=
  some [[.number, .number, .number], [.number, .number, .number],
        [.number, .number, .number], [.number, .number, .number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["storage.prewhere-order"] }

/-- Full selected-plan contract: validation, exact execution, conforming types at every
root, and measured cost against the baseline objective of the input plan. -/
theorem contract
    (strategy : Strategy) (db : DB) (backend : Execution)
    (r : OptimizationResult opt (request strategy true)) (hd : db.Conforms sources) :
    r.plan.validate (request strategy true).sources = input.validate sources ∧
    r.execute db backend = input.eval db ∧
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas ∧
    r.cost ≤ opt.objective input := by
  refine ⟨by rw [r.typed]; rfl, r.execute_correct db backend, ?_, ?_⟩
  · rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd
  · exact r.cost_le

/-! ## Executable regression witnesses -/

/-- A left-longer conjunction (`rank 1` then `rank 0`) must not be rewritten: the swap
would move the cheaper predicate later. -/
private def keepLeft : MultiRoot :=
  ⟨[.filter (.and (.const true) (.isNull (.col 1))) 0, .scan "events"], [0, 1]⟩

/-- Equal ranks (`2` and `2`) do not trigger the strict inequality. -/
private def keepTie : MultiRoot :=
  ⟨[.filter (.and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 2))) 0,
    .scan "events"], [0, 1]⟩

/-- A disjunction is not a conjunction and is kept verbatim. -/
private def keepOr : MultiRoot :=
  ⟨[.filter (.or (.eq (.col 0) (.lit 1)) (.gt (.col 1) (.lit 2))) 0,
    .scan "events"], [0, 1]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Positive boundary (the production `MultiRoot.step` turns `input` into `pushed`) plus
three negative boundaries, the idempotence of the rewrite, and independent schema tables. -/
theorem regression :
    MultiRoot.rebuild prewhere none input = pushed ∧
    input.validate sources = schemas ∧
    pushed.validate sources = schemas ∧
    MultiRoot.rebuild prewhere none keepLeft = keepLeft ∧
    MultiRoot.rebuild prewhere none keepTie = keepTie ∧
    MultiRoot.rebuild prewhere none keepOr = keepOr ∧
    MultiRoot.rebuild prewhere none pushed = pushed := by
  decide

/-- Duplicate conjunct columns: both conjuncts read column `0`, and the conjunction keeps
`null` rows out. -/
private def dupInput : MultiRoot :=
  ⟨[.filter (.and (.gt (.col 0) (.lit 1)) (.eq (.col 0) (.lit 5))) 0, .scan "dup"],
   [0, 0, 1]⟩
private def dupPushed : MultiRoot :=
  ⟨[.filter (.and (.eq (.col 0) (.lit 5)) (.gt (.col 0) (.lit 1))) 0, .scan "dup"],
   [0, 0, 1]⟩
private def dupData : DB := fun _ => [[5], [.null], [5], [5], [1], [.null], [5]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Duplicate-column conjunction reorders, keeps both copies of root `0`, and keeps exactly
the three `5` rows (NULL and `1` are excluded) with every row position preserved. -/
theorem duplicate_columns :
    MultiRoot.rebuild prewhere none dupInput = dupPushed ∧
    dupInput.validate (fun _ => some [.number]) =
      some [[.number], [.number], [.number]] ∧
    dupPushed.validate (fun _ => some [.number]) =
      some [[.number], [.number], [.number]] ∧
    dupInput.eval dupData = dupPushed.eval dupData ∧
    dupPushed.eval dupData = [[[5], [5], [5], [5]], [[5], [5], [5], [5]], dupData "dup"] := by
  refine ⟨by decide, by decide, by decide, (sound_pass dupData dupInput).1.symm, ?_⟩
  decide

/-- Empty data: both the original and the swapped conjunction evaluate to empty tables on
every root. -/
private def emptyData : DB := fun _ => []

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem empty_data :
    input.eval emptyData = pushed.eval emptyData ∧
    input.eval emptyData = [[], [], [], []] := by
  refine ⟨(sound_pass emptyData input).1.symm, ?_⟩
  decide

/-! ## Executable optimizer rounds (all strategies, enabled and disabled) -/

/-- Run the real `Optimizer.optimize` and check the selected plan against the explicit
expected tables, schema tables, root list and measured objective cost. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushed || r.plan == input else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost <= baseline else r.cost == baseline
  let out := r.execute data {}
  return shape && costOK && out == expected && out.length == 4 &&
    r.plan.validate sources == schemas &&
    -- root order and multiplicity are preserved, including the duplicated root 0
    r.plan.roots == [0, 0, 1, 2] &&
    -- the shared consumer root still observes the whole source table
    out[2]? == some expectedCountry &&
    -- the disabled baseline plan never changes semantics either
    input.eval data == expected

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false

/-! ## Boundary guards on the raw rank, the rule, and the shared consumer -/

#guard prewhereRank (.eq (.col 0) (.lit 500)) < prewhereRank (.gt (.col 2) (.lit 9))
#guard !(prewhereRank (.gt (.col 2) (.lit 9)) < prewhereRank (.eq (.col 0) (.lit 500)))
#guard prewhereRank (.isNull (.col 0)) < prewhereRank (.eq (.col 0) (.lit 1))
#guard prewhereRank (.eq (.col 0) (.lit 1)) < prewhereRank (.gt (.col 0) (.lit 1))
#guard prewhereRank (.gt (.col 0) (.lit 1)) < prewhereRank (.neg (.isNull (.col 0)))
#guard MultiRoot.rebuild prewhere none input == pushed
#guard MultiRoot.rebuild prewhere none pushed == pushed
#guard MultiRoot.rebuild prewhere none keepLeft == keepLeft
#guard MultiRoot.rebuild prewhere none keepTie == keepTie
#guard MultiRoot.rebuild prewhere none keepOr == keepOr
#guard (MultiRoot.rebuild prewhere none input).validate sources == schemas
#guard input.eval emptyData == pushed.eval emptyData
#guard input.eval emptyData == [[], [], [], []]
#guard dupInput.eval dupData == dupPushed.eval dupData
#guard dupPushed.eval dupData == [[[5], [5], [5], [5]], [[5], [5], [5], [5]], dupData "dup"]

-- A second copy of the filtered root and a projection consumer of it: the swap is
-- semantically invisible to any consumer of the shared subgraph.
#guard
  let shared : Graph :=
    [.project [.col 0] 1, .filter (.and (.eq (.col 0) (.lit 500)) (.gt (.col 2) (.lit 9))) 0,
     .scan "events"]
  let m : MultiRoot := ⟨shared, [1, 0, 1, 1]⟩
  (m.rebuild prewhere none).eval data == m.eval data

def evidence : Evidence :=
  ⟨"col.prewhere-stage", ``prewhereOrderRule, ``sound_rule, ``Optimizer.optimize, ``regression,
   "Registered storage.prewhere-order reorders the conjuncts of a filter conjunction by the " ++
     "static columnar I/O rank prewhereRank (cheap point equality before a range test), " ++
     "preserving exact row order, multiplicity, root order and per-root schemas; checked " ++
     "through the real Optimizer.optimize at exact, bounded 1, hep 1 and disabled, with a " ++
     "shared consumer, repeated root, NULLs, duplicate rows, duplicate conjunct columns, " ++
     "empty data and negative boundary conjunctions that must not be rewritten. " ++
     "Limitation: production only commutes the two operands of one filter conjunction by " ++
     "static rank; it does not build row masks or skip granules"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColPrewhereStage
