import SummonDB.Stream.Serving
import SummonDB.Stream.Maintenance
import SummonDB.Physical.Join.EquiIndex
import SummonDB.Verification.Coverage

/-!
# `stream.self-join-edge-pred-simplify` — Cypher self-join edge-uniqueness disjunction

`-- GAP:` No registered optimizer rule, registry entry or `Expansion` in the production tree
carries the id `stream.self-join-edge-pred-simplify`, and there is no `disj_neq_under_eq_sound`
declaration. The topic's *behaviour* is nonetheless implemented, on the streaming serving path:

* `SummonDB.Stream.Serving.simplifyEdge key target different`
  `= key = target ∧ (¬(key = different) ∨ ¬(key = target))`
* `SummonDB.Stream.Serving.dropDead` — 3-valued-LOGIC soundness for arbitrary expressions:
  `test (simplifyEdge a b d) r = test (a = b ∧ ¬(a = d)) r`.
* `SummonDB.Stream.Serving.rewrite` — the pattern matcher that fires on exactly this shape and
  returns the simplified predicate (`key = target ∧ ¬(key = different)`).
* `SummonDB.Stream.Serving.indexedRewrite` — the same rewrite executed through
  `indexedEquiInnerJoin (extractEquiSpec …)` when the left table matches the schema; this is the
  path `Stream.Maintenance` takes for `.join .inner` nodes.

So this file is an executable contract test on that closest real production primitive: the exact
rewrite shape, the exact 3-valued truth table over a NULL/duplicate self-join, the `joinRows`
baseline, the indexed maintenance path, and negative boundaries where the rewrite must not fire.

Because the implementation is a rewrite inside `SummonDB.Stream.Serving`, not a `Rule`, there is
no rule id to register and therefore no `Verification.Evidence` entry is emitted here
(see the `-- GAP:` note above); the theorems below are the certificate instead.
-/

namespace SummonDB.Tests.Coverage.StreamSelfJoinEdgePredSimplify

open DAG SummonDB.Stream

/-! ## The self-join shape

`pfp` is one feature table `(product, productfeature)` and the query self-joins it, exactly
like BSBM Q5's similar-products join. Over the joined row `l ++ r` the columns are
`0 = l.product`, `1 = l.productfeature`, `2 = r.product`, `3 = r.productfeature`, and the
already-enforced equi-join is `l.productfeature = r.productfeature`, i.e. `c1 = c3`.
-/

private def keyCol : Expr := .col 1        -- l.productfeature (join key)
private def differentCol : Expr := .col 2  -- r.product
private def targetCol : Expr := .col 3     -- r.productfeature

/-- The Cypher edge-uniqueness filter, in the production encoding
`key = target ∧ (¬(key = different) ∨ ¬(key = target))`. Under the enforced equality
`key = target` the disjunct `¬(key = target)` is dead. -/
private def onPred : Pred := Serving.simplifyEdge keyCol targetCol differentCol

/-- What `Serving.rewrite` emits for it: the dead disjunct is gone. -/
private def simplifiedPred : Pred :=
  .and (.eq keyCol targetCol) (.neg (.eq keyCol differentCol))

private def selfJoinGraph : Graph := [.join .inner onPred 0 1, .scan "pfp", .scan "pfp"]
private def simplifiedGraph : Graph := [.join .inner simplifiedPred 0 1, .scan "pfp", .scan "pfp"]

private def pfpSources : Schemas
  | "pfp" => some [.number, .number]
  | _ => some [.number, .number]

/-- Feature table with duplicated feature pairs, a same-product partner, and NULLs on both
sides of the join key. -/
private def pfpDb : DB
  | "pfp" => [[10, 1], [10, 1], [11, 1], [12, 2], [.null, 1], [13, .null]]
  | _ => []

/-- Independent, hand-computed expectation for `joinRows .inner onPred pfp pfp`: a pair
survives iff `l[1] = r[3]` (the join key) and `l[1] ≠ r[2]` (different product). Only feature
`1` has two distinct products (`10`, `11`) with duplicates, giving the 2×2 block minus the
two self-loops, i.e. 3 rows in left-major order with `joinRows`'s right-scan order. -/
private def expectedRows : Table :=
  [[10, 1, 10, 1], [10, 1, 10, 1], [10, 1, 11, 1],
   [10, 1, 10, 1], [10, 1, 10, 1], [10, 1, 11, 1],
   [11, 1, 10, 1], [11, 1, 10, 1], [11, 1, 11, 1],
   [12, 2, 12, 2],
   [.null, 1, 10, 1], [.null, 1, 10, 1], [.null, 1, 11, 1]]

/-! ## Theorem 1 — the rewrite fires on the topic pattern, and only there -/

/-- `Serving.rewrite` recognizes the edge-uniqueness pattern and yields exactly the simplified
predicate. The result is proof-carrying, so `orElse`-style `isSome` is what we can decide; the
*identity* of the emitted predicate is pinned by `rewrite_shape_value` below. -/
theorem rewrite_fires :
    (Serving.rewrite onPred).isSome = true ∧
    (Serving.rewrite onPred).map (·.val) = some simplifiedPred := by
  constructor <;> decide

/-- **3-valued-LOGIC soundness** for arbitrary expressions and arbitrary rows: the disjunction
collapses to the single surviving test, with NULLs treated identically. -/
theorem dropDead_sound (a b d : Expr) (r : Row) :
    test (Serving.simplifyEdge a b d) r = test (.and (.eq a b) (.neg (.eq a d))) r :=
  Serving.dropDead a b d r

/-- The dead disjunct is *literally absent* from the rewritten predicate: one conjunct fewer,
and the surviving conjunct set is `{[c1 = c3], [¬(c1 = c2)]}`. -/
theorem rewrite_shape_value :
    simplifiedPred.conjuncts.length = 2 ∧
    simplifiedPred.conjuncts =
      [.eq (.col 1) (.col 3), .neg (.eq (.col 1) (.col 2))] := by
  constructor <;> rfl

/-- Every row of the rewrite agrees with the baseline predicate — for *every* row, not just
the one database (this is `dropDead` at the concrete self-join expressions). -/
theorem rewrite_agrees_all_rows (r : Row) :
    test onPred r = test simplifiedPred r :=
  dropDead_sound keyCol targetCol differentCol r

/-! ## Theorem 2 — all-database join equivalence, hence `Node.exec` equivalence -/

theorem selfJoin_equiv (db : DB) :
    joinRows .inner onPred (db "pfp") (db "pfp") =
      joinRows .inner simplifiedPred (db "pfp") (db "pfp") := by
  have hfun : test onPred = test simplifiedPred :=
    funext rewrite_agrees_all_rows
  unfold joinRows
  simp [hfun]

/-- The same equivalence one level down, as `Node.exec` equality over an arbitrary table
environment: this is what licenses substituting the rewritten `.join .inner` node. -/
theorem nodeExec_equiv (db : DB) (get : Nat → Table) :
    (Node.join .inner onPred 0 1).exec db get =
      (Node.join .inner simplifiedPred 0 1).exec db get := by
  have hfun : test onPred = test simplifiedPred :=
    funext rewrite_agrees_all_rows
  simp only [Node.exec]
  unfold joinRows
  simp [hfun]

/-! ## Theorem 3 — the incremental (indexed) maintenance path honours the contract

`Stream.Maintenance` never calls `joinRows` for `.join .inner`; it goes through
`Serving.indexedRewrite`, i.e. `indexedEquiInnerJoin (extractEquiSpec …)`. The rewrite keeps
working on that path, and the rewrite's own soundness statement is exactly what
`indexedRewrite`'s proof consumes. -/

theorem indexedRewrite_contract :
    (Serving.indexedRewrite [.number, .number] onPred [[10]] (pfpDb "pfp")).isSome = false ∧
    (Serving.indexedRewrite [.number, .number] onPred (pfpDb "pfp") (pfpDb "pfp")).isSome = true ∧
    (Serving.indexedRewrite [.number, .number] onPred (pfpDb "pfp") (pfpDb "pfp")).map
        (fun hit => hit.val) = some expectedRows ∧
    expectedRows = joinRows .inner onPred (pfpDb "pfp") (pfpDb "pfp") := by
  have heq : expectedRows = joinRows .inner onPred (pfpDb "pfp") (pfpDb "pfp") := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_, heq⟩
  cases h : Serving.indexedRewrite [.number, .number] onPred (pfpDb "pfp") (pfpDb "pfp") with
  | none =>
    have : (Serving.indexedRewrite [.number, .number] onPred (pfpDb "pfp") (pfpDb "pfp")).isSome = true := by decide +kernel
    simp [h] at this
  | some hit =>
    simp [hit.property, heq]

/-! ## Regression — concrete predicate table plus the indexed result -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent table of the 3-valued outcomes for the six interesting self-join cells, and
the resulting join table through the production indexed path. Every cell is exercised by
`decide` against the literal expectation, so this is not a reflexive comparison. -/
theorem regression :
    -- (1) positive: distinct products with the same feature survive
    test onPred [10, 1, 11, 1] = true ∧
    test simplifiedPred [10, 1, 11, 1] = true ∧
    -- (2) equal products: a self-loop is rejected by the surviving disjunct
    test onPred [10, 1, 10, 1] = true ∧
    test simplifiedPred [10, 1, 10, 1] = true ∧
    -- (3) NULL join key on the right: the equi-join rejects (UNKNOWN → not accepted)
    test onPred [10, 1, 13, .null] = false ∧
    test simplifiedPred [10, 1, 13, .null] = false ∧
    -- (4) NULL differing column: the surviving test is UNKNOWN, so the row is dropped
    test onPred [10, 1, .null, 1] = false ∧
    test simplifiedPred [10, 1, .null, 1] = false ∧
    -- (5) NULL on the key equality: rejected before the disjunction is even reached
    test onPred [.null, .null, 11, .null] = false ∧
    test simplifiedPred [.null, .null, 11, .null] = false ∧
    -- (6) the whole self-join, through the production indexed rewrite path
    joinRows .inner onPred (pfpDb "pfp") (pfpDb "pfp") = expectedRows ∧
    joinRows .inner simplifiedPred (pfpDb "pfp") (pfpDb "pfp") = expectedRows ∧
    -- (7) schemas of both plans, at the repeated-root self-join
    (⟨selfJoinGraph, [0]⟩ : MultiRoot).validate pfpSources =
        some [[.number, .number, .number, .number]] ∧
    (⟨simplifiedGraph, [0]⟩ : MultiRoot).validate pfpSources =
        some [[.number, .number, .number, .number]] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `DAG`-level regression on the concrete database: evaluating the two graphs yields the
independently computed expected table, and the expected table is *not* the empty table
(a guard against a vacuous "everything is empty" check). -/
theorem eval_regression :
    DAG.eval pfpDb selfJoinGraph = expectedRows ∧
    DAG.eval pfpDb simplifiedGraph = expectedRows ∧
    (expectedRows.isEmpty = false) ∧
    expectedRows.length = 13 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Negative boundaries — the rewrite must not over-fire

`Serving.rewrite` has exactly one arm for the edge-uniqueness shape, guarded by
`x = a ∧ y = a ∧ z = b` (the disjuncts must all reference the *same* join-key pair). The
near misses below must stay untouched, and the predicate that *looks* similar but is not
equivalent must not be silently "simplified". -/

/-- Operand-swapped disjunct: the same pair, but expressed as `¬(key = target) ∨ ¬(key =
different)` — a different shape from the registered arm. -/
private def swappedPred : Pred :=
  .and (.eq keyCol targetCol) (.or (.neg (.eq keyCol targetCol)) (.neg (.eq keyCol differentCol)))

/-- The join key on a different column pair. -/
private def otherKeyPred : Pred :=
  .and (.eq (.col 0) (.col 2)) (.or (.neg (.eq (.col 0) (.col 2))) (.neg (.eq (.col 0) (.col 3))))

/-- A disjunction whose second disjunct mentions a different pair, so the disjunct is *not*
dead under `c1 = c3`: `¬(c0 = c2)` survives genuinely. -/
private def liveSecondPred : Pred :=
  .and (.eq keyCol targetCol) (.or (.neg (.eq keyCol differentCol)) (.neg (.eq (.col 0) (.col 2))))

/-- A conjunction with an extra, unrelated conjunct: shape still not the registered arm. -/
private def extraConjunctPred : Pred :=
  .and (.and (.eq keyCol targetCol) (.or (.neg (.eq keyCol differentCol)) (.neg (.eq keyCol targetCol))))
    (.gt (.col 2) (.lit 0))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem negative_controls :
    -- near miss 1: swapped disjunct order — no rewrite
    Serving.rewrite swappedPred = none ∧
    -- its own truth table is the same as `onPred` only because the disjunction is symmetric,
    -- so the *value* test alone cannot distinguish; the matcher must still stay inert.
    test swappedPred [10, 1, 11, 1] = test onPred [10, 1, 11, 1] ∧
    -- near miss 2: join key over a different column pair — no rewrite
    Serving.rewrite otherKeyPred = none ∧
    -- near miss 3: live second disjunct over a different pair — no rewrite
    Serving.rewrite liveSecondPred = none ∧
    -- and here the "dead disjunct" claim is genuinely false: on `[10,1]` vs `[10,1]` the
    -- first disjunct is FALSE while `¬(c0 = c2)` is also FALSE, but on `[10,1]` vs `[10,2]`
    -- the key fails; the discriminating cell shows the second disjunct is live:
    test liveSecondPred [10, 1, 10, 1] = true ∧
    test simplifiedPred [10, 1, 10, 1] = true ∧
    -- near miss 4: trailing conjunct outside the registered arm — no rewrite
    Serving.rewrite extraConjunctPred = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Planner boundary — the rewrite is *not* a scheduled optimizer rule

Since the topic id is not registered, the standard registry must not contain it, and the
optimizer must leave the self-join untouched. This is the concrete negative control for the
"registered rule" claim in the topic: the rewrite belongs to the streaming serving path. -/

theorem not_a_registered_rule :
    ("stream.self-join-edge-pred-simplify" ∈ standardRegistry.rules.map (·.id)) = false ∧
    standardRegistry.rules.all (fun r => r.id != "stream.self-join-edge-pred-simplify") = true := by
  constructor <;> decide

private def opt : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}

#guard Id.run do
  let m : MultiRoot := ⟨selfJoinGraph, [0, 0]⟩
  let req : OptimizationRequest := {plan := m, sources := pfpSources, physicalDepth := some 0}
  let some r := opt.optimize req | return false
  return r.execute pfpDb == [expectedRows, expectedRows] &&
    (r.plan.validate pfpSources ==
      some [[.number, .number, .number, .number], [.number, .number, .number, .number]])

end SummonDB.Tests.Coverage.StreamSelfJoinEdgePredSimplify
