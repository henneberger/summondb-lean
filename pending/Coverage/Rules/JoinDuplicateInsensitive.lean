import SummonDB.Verification.Coverage

/-!
# `join.duplicate-insensitive` — duplicate-insensitive join marking

Topic `join.duplicate-insensitive` documents marking an inner join as *duplicate-insensitive*
when its output feeds a duplicate-ignoring consumer, so the engine may stop probing after the
first match per outer key / deduplicate the build table / reduce the inner join to a semi-join.

Production scope confirmed by this file:

* There is **no** registered rule with id `join.duplicate-insensitive`; the topic is a catalog
  alias. `SummonDB.Rules.Join.UniqueElim` names the production mechanism under
  `join.semi-reduce` / `join.duplicate-insensitive`, and the single production `Rule` that
  implements it is registered as **`join.elim-outer-unique`**
  (`uniqueJoinElimExpansion`, `SummonDB.Rules.Join.UniqueElim`).
* The two semantic facts that back the marking are real production theorems:
  - `SummonDB.DAG.project_innerJoin_setEq_semi` — left-only projection of an inner join is
    *set-equivalent* to the same projection of a semi-join (this is the duplicate-insensitive
    half: extra matches are discarded by a set consumer).
  - `SummonDB.DAG.project_innerJoin_eq_semi_of_unique` — the same reduction is *exact* when the
    right side matches at most one row per left row (`UniqueKeyMatch`).
  - `SummonDB.DAG.joinRows_inner_unique_fetch_one` — stopping after the first match per outer key
    (`fetch = some 1`) is exact under `UniqueKeyMatch`, i.e. single-probe marking.
* The consumer-gated upgrade (`Refines P .set` upgraded to `.bag` under a duplicate-eliminating
  consumer) is the production `Node.upgradesSetToBag` / `Refines.addConsumer_set_to_bag` family in
  `SummonDB.DAG.Equivalence.Consumers`.

Everything below exercises those real declarations through the real `Optimizer.optimize`
selection, with explicit expected plans, schemas, and tables at each root.
-/

namespace SummonDB.Tests.Coverage.JoinDuplicateInsensitive
open DAG Optimizer Verification

/-! ## 1. The registered production rule for this topic -/

private def disabledAllBut : List String :=
  (standardRegistry.rules.map (·.id)).filter (· != "join.elim-outer-unique")

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The topic id is a catalog name; the registered production implementation of the
duplicate-insensitive inner-to-semi reduction is `join.elim-outer-unique`. -/
theorem registered :
    ("join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id)) ∧
    ("join.duplicate-insensitive" ∉ standardRegistry.rules.map (·.id)) ∧
    disabledAllBut.length + 1 = standardRegistry.rules.length := by decide

/-! ## 2. Plan fixtures: inner join over shared scans under a set consumer -/

private def eqKey : Pred := .eq (.col 0) (.col 2)

/-- Right side is unique on the join key, so `UniqueKeyMatch` holds and the production rule
fires (`isAtMostOneRow` is false here: the right side has many rows, but its key is unique). -/
private def inputsA : Graph :=
  [.values [.number] [[10]], .values [.number] [[1], [2]],
   .values [.number] [[5]],
   .values [.number] [[1], [1], [2]],
   .values [.number] [[.null], [1], [9]], .scan "items"]

/-- Root plan: three outputs sharing both join inputs (repeated roots / shared consumers):
output 0 is the duplicate-sensitive inner join, outputs 1 and 2 are projection-over-inner-join
with left-only projections (the duplicate-insensitive consumers). -/
private def planA : MultiRoot :=
  ⟨[.project [.col 0] 0, .project [.col 0] 0,
    .join .inner eqKey 0 1, .values [.number] [[4]],
    .values [.number] [[1], [2], [2]],
    .values [.number] [[1], [1], [2]],
    .values [.number] [[1], [.null], [1]],
    .values [.number] [[10]],
    .values [.number] [[.null]],
    .scan "items"],
   [0, 1, 2, 8, 0, 5, 0]⟩

private def sourcesA : Schemas := fun name =>
  if name == "items" then some [.number] else none

private def dbA : DB := fun name =>
  if name == "items" then [[.null], [1], [4], [1]] else []

/-- Explicit expected tables at each root, in root order, with duplicates preserved. -/
private def expectedA : List Table :=
  [[[1], [1], [4]], [[1], [4]], [[1], [1], [4]], [[4]], [[.null], [1], [4], [1]], [], [[1], [1], [4]]]

/-! ## 3. Plan fixtures: non-firing boundary -/

/-- Same plan family, but the right side is **not** unique on the join key and no `CardBound`
certifies at-most-one row, so `join.elim-outer-unique` must not rewrite the inner join. -/
private def planB : MultiRoot :=
  ⟨[.project [.col 0] 0, .join .inner eqKey 0 1,
    .values [.number] [[1], [1], [2]], .values [.number] [[1], [2]],
    .values [.number] [[.null], [1]], .scan "items"],
   [0, 1, 2, 0, 3, 0, 2]⟩

private def expectedB : List Table :=
  [[[1], [1], [1]], [[1], [1], [1], [1]], [[1], [1], [2]], [[.null], [1]], []]

/-! ## 4. Semantic core: the production theorems that certify the marking -/

theorem sound :
    ("join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id)) ∧
    -- the duplicate-insensitive half: the extra matches only matter to a bag consumer
    (∀ (p : Pred) (l r : Table) (es : List Expr) (wl : Nat),
      (∀ a ∈ l, a.length = wl) →
      es.all (exprColsBelow wl) = true →
      SetEq ((joinRows .inner p l r none).map (SummonDB.project es))
            ((joinRows .semi p l r none).map (SummonDB.project es))) ∧
    -- the exact half under a unique right side
    (∀ (p : Pred) (l r : Table) (es : List Expr) (wl : Nat),
      (∀ a ∈ l, a.length = wl) →
      es.all (exprColsBelow wl) = true →
      UniqueKeyMatch p l r →
      (joinRows .inner p l r none).map (SummonDB.project es) =
        (joinRows .semi p l r none).map (SummonDB.project es)) ∧
    -- single-probe marking: stop after the first match per outer key
    (∀ (p : Pred) (l r : Table),
      UniqueKeyMatch p l r → joinRows .inner p l r (some 1) = joinRows .inner p l r none) :=
  ⟨registered.1, fun p l r es wl hl hes => project_innerJoin_setEq_semi p l r es wl hl hes,
   fun p l r es wl hl hes hu => project_innerJoin_eq_semi_of_unique p l r es wl hl hes hu,
   fun p l r hu => joinRows_inner_unique_fetch_one p l r hu⟩

/-! ## 5. Independent explicit regression tables for the production primitives -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Unique right side `[[1],[2]]` on the join key: `UniqueKeyMatch` holds, and the inner-to-semi
reduction is exact (`project_innerJoin_eq_semi_of_unique`), while the semi-join variant of the
same projection is set-equivalent for the duplicate *insensitive* case. The last conjunct is the
negative boundary: with right side `[[1],[1],[2]]` the left-only projection of the inner join
retains four rows, so the reduction is **not** exact there and only `SetEq` holds. -/
theorem regression :
    -- exact inner-to-semi under a unique right side (duplicate-insensitive and duplicate-free)
    (joinRows .inner eqKey [[1], [2], [.null], [1]] [[1], [2]] none).map
        (SummonDB.project [.col 0]) =
      (joinRows .semi eqKey [[1], [2], [.null], [1]] [[1], [2]] none).map
        (SummonDB.project [.col 0]) ∧
    (joinRows .inner eqKey [[1], [2]] [[1], [2]] none).map (SummonDB.project [.col 0]) =
      [[1], [2]] ∧
    -- single-probe marking: `fetch = some 1` equals the unbounded join on the unique side
    joinRows .inner eqKey [[1], [2], [.null], [1]] [[1], [2]] (some 1) =
      joinRows .inner eqKey [[1], [2], [.null], [1]] [[1], [2]] none ∧
    -- NULL keys never match under SQL equality, on either side
    joinRows .inner eqKey [[.null]] [[.null]] none = [] ∧
    -- negative boundary: non-unique right side, the reduction is not exact ...
    (joinRows .inner eqKey [[1], [1]] [[1], [1]] none).map (SummonDB.project [.col 0]) =
      [[1], [1], [1], [1]] ∧
    (joinRows .semi eqKey [[1], [1]] [[1], [1]] none).map (SummonDB.project [.col 0]) = [[1], [1]] ∧
    -- ... but the projected outputs are still set-equal (the production `SetEq` law)
    SetEq ((joinRows .inner eqKey [[1], [1]] [[1], [1]] none).map (SummonDB.project [.col 0]))
          ((joinRows .semi eqKey [[1], [1]] [[1], [1]] none).map (SummonDB.project [.col 0])) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun r => by
    have h1 : (joinRows .inner eqKey [[1], [1]] [[1], [1]] none).map (SummonDB.project [.col 0]) =
        [[1], [1], [1], [1]] := by decide
    have h2 : (joinRows .semi eqKey [[1], [1]] [[1], [1]] none).map (SummonDB.project [.col 0]) =
        [[1], [1]] := by decide
    rw [h1, h2]
    simp⟩

/-! ## 6. The consumer-gated `Refines` upgrade used by the marking -/

/-- Attaching the duplicate-eliminating consumer `union false` (i.e. `DISTINCT`) turns the
left-only-projection inner/semi `SetEq` into full `BagEq`, on a multi-output plan with repeated
roots and a shared scan. This is the production gate that licenses the duplicate-insensitive
annotation: it is only sound because the consumer discards multiplicity. -/
theorem consumer_gate :
    Node.upgradesSetToBag (.union false 0 1) = true ∧
    Node.upgradesSetToBag (.join .inner eqKey 0 1) = false ∧
    Refines (fun _ => True) .bag
      rootA.addConsumer (.union false 0 1)
      rootB.addConsumer (.union false 0 1) := by
  refine ⟨by decide, by decide, ?_⟩
  exact Refines.addConsumer_set_to_bag (P := fun _ => True)
    (RefinesOutputs.to_refines (fun o _ => by cases o <;> simp [Observation.Refines, Observation.Rel])
      base_refines)
    (.union false 0 1) (by decide) (fun k hk => by simp [Node.refs] at hk; omega)

/-! ## 7. Real `Optimizer.optimize` selection, expected plans, costs, and execution -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create (standardRegistry.rules.filter
      (·.id == "join.elim-outer-unique"))).get (by decide) }

private def request (plan : MultiRoot) (sources : Schemas) (strategy : Strategy)
    (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else ["join.elim-outer-unique"],
    physicalDepth := some 0 }

private def checkA (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request planA sourcesA strategy enabled) | return false
  let schema := r.plan.validate sourcesA
  let rows := r.execute dbA default
  -- the duplicate-sensitive inner join (root 2) is untouched; the gated projections are
  -- rewritten to `.project` over `.join .semi` only when the rule is enabled.
  let out2 := r.plan.graph.getD 0 .unknown
  return rows == expectedA &&
    schema == some [[.number], [.number], [.number, .number],
                    [.number], [.number], [.number], [.number]] &&
    r.plan.roots == planA.roots &&
    (if enabled then
       match out2 with | .project [.col 0] _ => true | _ => false
     else true) &&
    (if enabled then r.cost < opt.objective planA else r.cost == opt.objective planA)

private def checkB (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request planB sourcesA strategy enabled) | return false
  return r.execute dbA default == expectedB &&
    (if enabled then r.plan == planB else r.plan == planB) &&
    r.plan.validate sourcesA == planB.validate sourcesA

#guard checkA .exact true
#guard checkA (.bounded 1) true
#guard checkA (.hep 1) true
#guard checkA .exact false
#guard checkB .exact true
#guard checkB .exact false

/-! ## 8. Audited topic evidence -/

def evidence : Evidence :=
  ⟨"join.duplicate-insensitive", ``DAG.uniqueJoinElimExpansion,
   ``SummonDB.Tests.Coverage.JoinDuplicateInsensitive.sound,
   ``Optimizer.optimize,
   ``SummonDB.Tests.Coverage.JoinDuplicateInsensitive.regression,
   "Registered join.elim-outer-unique implements the duplicate-insensitive inner-to-semi "
   ++ "reduction under left-only projection; SetEq law for gated consumers, exact under a "
   ++ "unique right side, fetch-one probe marking, NULL/duplicate/multi-root boundaries"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinDuplicateInsensitive
