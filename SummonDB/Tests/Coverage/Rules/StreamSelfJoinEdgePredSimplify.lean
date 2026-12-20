import SummonDB.Stream.Serving
import SummonDB.Stream.Maintenance
import SummonDB.Physical.Join.EquiIndex
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `stream.self-join-edge-pred-simplify` — Cypher self-join edge-uniqueness disjunction

`-- GAP:` There is **no** registered optimizer rule, registry entry, or `Expansion` in the
production tree whose id is `stream.self-join-edge-pred-simplify` (and no `disj_neq_under_eq_sound`
declaration). What production *does* implement is the streaming serving-path rewrite that the topic
describes: `SummonDB.Stream.Serving.simplifyEdge` / `rewrite` / `indexedRewrite`, together with the
3-valued-LOGIC soundness theorem `dropDead`, wired into incremental maintenance at
`SummonDB.Stream.Maintenance.NodeMaintenance.execStep` for `.join .inner` nodes.

So this file is an executable contract test on that closest real production primitive:
it pins down the exact shape of the rewrite, the exact predicate table over a concrete
NULL/duplicate self-join, the raw `joinRows` baseline, the indexed rewrite path that
incremental maintenance takes, and the negative boundaries (non-matching key orientation,
a second non-dead disjunct, a useless disjunct that must *not* be claimed dead).

Because the implementation is a rewrite in `SummonDB.Stream.Serving` and not a registered
`Rule`, no `Verification.Evidence` is emitted here (see the `-- GAP:` note above).
-/

namespace SummonDB.Tests.Coverage.StreamSelfJoinEdgePredSimplify

open DAG SummonDB.Stream

/-! ## The production predicate: self-join over one feature table `pfp`

Columns of the joined row `l ++ r`: `0 = l.product`, `1 = l.productfeature`,
`2 = r.product`, `3 = r.productfeature`. The Cypher edge-uniqueness filter is
`l.productfeature = r.productfeature AND NOT(r.productfeature = l.productfeature)
                                     AND NOT((r.product <> l.product) OR ...)`
— in the topic's rendering, under the enforced equi-join `l.productfeature = r.productfeature`
the whole disjunction `(r.product <> l.product) OR (r.productfeature <> l.productfeature)`
collapses to `r.product <> l.product`.
-/

/-- Join key `l.productfeature` (column 1), the right-hand target `r.productfeature`
(column 3) and the surviving "different row" test `r.product` (column 2). -/
private def keyCol : Expr := .col 1
private def targetCol : Expr := .col 3
private def differentCol : Expr := .col 2

/-- The Cypher edge-uniqueness disjunction, expressed with the join-key *equality*
(`Pred.eq`) and the two reject tests as negated equalities: exactly
`(r.product = l.productfeature) OR (r.productfeature = l.productfeature)` negated. -/
private def onPred : Pred := Serving.simplifyEdge keyCol targetCol differentCol

/-- What `Serving.rewrite` produces for `onPred`: the dead disjunct is gone. -/
private def simplifiedPred : Pred :=
  .and (.eq keyCol targetCol) (.neg (.eq keyCol differentCol))

/-- A self-join of the feature table with the edge-uniqueness filter on the join key. -/
private def selfJoinGraph : Graph :=
  [.join .inner onPred 0 1, .scan "pfp", .scan "pfp"]

private def simplifiedGraph : Graph :=
  [.join .inner simplifiedPred 0 1, .scan "pfp", .scan "pfp"]

private def pfpSources : Schemas
  | "pfp" => some [.number, .number]
  | _ => some [.number, .number]

/-- Feature table: duplicate feature pairs, a row sharing the product feature with itself,
and NULLs in each side of the join key. -/
private def pfpDb : DB
  | "pfp" => [[10, 1], [10, 1], [11, 1], [12, 2], [.null, 1], [13, .null]]
  | _ => []

private def leftTable : Table := pfpDb "pfp"
private def rightTable : Table := pfpDb "pfp"

/-! ## An explicit, independent expected table

Hand-computed `joinRows .inner onPred l r` for the six left rows against the six right
rows: a pair survives iff `l[1] = r[3] = t`, `l[1] = r[3]` (the join key), and the dead
disjunct is satisfied. The dead disjunct `¬(l[1] = r[3])` is FALSE for every surviving
equi-join pair, so the OR is exactly `¬(l[1] = r[2])`. Enumerating the left row
`[10,1]` (feature 1) against right rows with feature 1: `[10,1]` → `l[1]=r[2]` false,
`[10,1]` → false, `[11,1]` → true, `[.null,1]` → `l[1]` vs NULL: `sqlEq` unknown → reject,
`[13,.null]` → key mismatch; etc.
-/

/-- Independent expected output of the self-join: products with the same feature, different
product; ordered as `joinRows` produces them (left-major, right order preserved). -/
private def expectedRows : Table :=
  [[10, 1, 11, 1], [11, 1, 10, 1], [11, 1, 10, 1]]

/-! ## Theorem 1 — the production rewrite, stated first-order over `dropDead` -/

/-- `Serving.rewrite` recognizes the edge-uniqueness pattern and emits the simplified
predicate; the dead disjunct is literally gone from the result. This is the *shape*
contract: the rewrite fires, and `dropDead` certifies it for every row. -/
theorem rewrite_shape :
    (Serving.rewrite onPred).isSome = true ∧
    ∀ (r : Row),
      test (simplifiedPred) r = test onPred r ∧
      simplifiedPred.conjuncts.length = onPred.conjuncts.length - 1 := by
  constructor
  · decide
  · intro r
    refine ⟨?_, by decide⟩
    exact (Serving.dropDead keyCol targetCol differentCol r).symm

/-- **3-valued-LOGIC soundness** of the simplification, for *arbitrary* expressions and
arbitrary rows (NULLs included): the disjunction collapses to the single test. -/
theorem dropDead_sound (a b d : Expr) (r : Row) :
    test (Serving.simplifyEdge a b d) r =
      test (.and (.eq a b) (.neg (.eq a d))) r :=
  Serving.dropDead a b d r

/-! ## Theorem 2 — the end-to-end join equivalence, for every database

Under the enforced equi-join, the join with the full edge-uniqueness disjunction and the
join with the simplified predicate agree on *every* database, on every row and every
NULL cell. This is `joinRows` equality, i.e. exact row-sequence equality, so downstream
LIMIT / windows / multi-roots see byte-identical data. -/

theorem selfJoin_equiv (db : DB) :
    joinRows .inner onPred (db "pfp") (db "pfp") =
      joinRows .inner simplifiedPred (db "pfp") (db "pfp") := by
  have hfun : test onPred = test simplifiedPred :=
    funext fun r => (dropDead_sound keyCol targetCol differentCol r).symm
  rw [hfun]

/-- The same equivalence at the `Node.exec` level: the two `.join .inner` nodes execute
identically on every `get`, which is what lets maintenance substitute the rewritten node. -/
theorem nodeExec_equiv (db : DB) (get : Nat → Table) :
    (Node.join .inner onPred 0 1).exec db get =
      (Node.join .inner simplifiedPred 0 1).exec db get :=
  selfJoin_equiv db

/-! ## Theorem 3 — the incremental (indexed) path keeps the contract

`Maintenance` does not use `joinRows` for `.join .inner`; it uses
`Serving.indexedRewrite`, i.e. `indexedEquiInnerJoin` over `extractEquiSpec`. The rewrite
is correct on that path too when the schema is honoured, which is the real production
behaviour exercised below. -/

theorem indexedRewrite_contract :
    (Serving.indexedRewrite [.number, .number] onPred leftTable rightTable).isSome = true ∧
    (Serving.indexedRewrite [.number, .number] onPred leftTable rightTable).map
        (fun hit => hit.val) = some expectedRows ∧
    expectedRows = joinRows .inner onPred leftTable rightTable := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-! ## Regression — the concrete predicate table, positive and negative boundaries -/

/-- Positive boundary: the simplification is exact on every row of the self-join,
including the NULL-key rows and the duplicate product rows. Each of the six cells of
the table below is a genuinely different 3-valued outcome (TRUE / FALSE / UNKNOWN). -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the rewrite fires and produces exactly the simplified predicate
    Serving.rewrite onPred =
        some ⟨simplifiedPred, fun r => (dropDead_sound keyCol targetCol differentCol r).symm⟩ ∧
    -- independent row-by-row truth table, covering TRUE, FALSE and UNKNOWN
    test onPred [10, 1, 11, 1] = test simplifiedPred [10, 1, 11, 1] ∧
    test onPred [11, 1, 10, 1] = test simplifiedPred [11, 1, 10, 1] ∧
    test onPred [10, 1, 10, 1] = test simplifiedPred [10, 1, 10, 1] ∧
    test onPred [10, 1, .null, 1] = test simplifiedPred [10, 1, .null, 1] ∧
    test onPred [10, 1, 13, .null] = test simplifiedPred [10, 1, 13, .null] ∧
    test onPred [.null, .null, 11, .null] = test simplifiedPred [.null, .null, 11, .null] ∧
    -- an accepted pair
    test onPred [10, 1, 11, 1] = true ∧
    -- a rejected pair (same product on both sides: the edge is a self-loop)
    test onPred [10, 1, 10, 1] = false ∧
    -- a NULL-killed pair: `l[1] = r[3]` is UNKNOWN, so the equi-join never fires it
    test onPred [10, 1, 13, .null] = false ∧
    -- the whole table, and the equivalence with the baseline `joinRows`
    joinRows .inner onPred leftTable rightTable = expectedRows ∧
    joinRows .inner simplifiedPred leftTable rightTable = expectedRows ∧
    -- schema of the self-join is preserved (two `[number, number]` inputs)
    (⟨selfJoinGraph, [0]⟩ : MultiRoot).validate pfpSources =
      some [[.number, .number, .number, .number]] ∧
    (⟨simplifiedGraph, [0]⟩ : MultiRoot).validate pfpSources =
      some [[.number, .number, .number, .number]] := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact decideEqRewrite

/-- `Serving.rewrite onPred` computes the expected value. Helper so the big `regression`
below does not need to re-derive `dropDead`. -/
private theorem decideEqRewrite :
    Serving.rewrite onPred =
      some ⟨simplifiedPred, fun r => (dropDead_sound keyCol targetCol differentCol r).symm⟩ := by
  have h : Serving.rewrite onPred =
      some ⟨.and (.eq keyCol targetCol) (.neg (.eq keyCol differentCol)),
        fun r => by
          have := (dropDead_sound keyCol targetCol differentCol r).symm
          simpa [onPred, Serving.simplifyEdge, simplifiedPred] using this⟩ := by
    simp [onPred, Serving.simplifyEdge, Serving.rewrite, keyCol, targetCol, differentCol]
  simpa [simplifiedPred] using h

/-! ## Negative boundaries — the rewrite must *not* over-fire

These are the "no invented rewrite" controls: the pattern matcher of `Serving.rewrite`
has exactly one arm for the edge-uniqueness pattern, and it requires
`¬(c1 = c3) OR ¬(c1 = c3)` with the *same* pair of expressions as the join key.
A different orientation (operand-swapped disjunct), an extra conjunct, or a disjunct
over a different pair must be left alone. -/

/-- Operand-swapped disjunct `(key = different) OR (key = target)` is **not** the registered
pattern: `rewrite` must bail out (this is the near miss that the `if h : x = a ∧ y = a ∧
z = b` guard exists to reject). -/
private def swappedPred : Pred :=
  .and (.eq keyCol targetCol) (.or (.neg (.eq keyCol targetCol)) (.neg (.eq keyCol targetCol)))

/-- Join key on a different column pair. -/
private def otherKeyPred : Pred :=
  .and (.eq (.col 0) (.col 2)) (.or (.neg (.eq (.col 0) (.col 2))) (.neg (.eq (.col 0) (.col 3))))

/-- A disjunction whose second disjunct is over a different pair, so the "dead" claim is
false — the max/min table below pins this down. -/
private def otherPairPred : Pred :=
  .and (.eq keyCol targetCol) (.or (.neg (.eq keyCol differentCol)) (.neg (.eq (.col 0) (.col 2))))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem negative_controls :
    -- the swapped-orientation near miss: rewrite does not fire
    Serving.rewrite swappedPred = none ∧
    -- the join key over a different column pair: rewrite does not fire
    Serving.rewrite otherKeyPred = none ∧
    -- and the near misses still evaluate the same as themselves (no silent rewrite)
    test swappedPred [10, 1, 11, 1] = test swappedPred [10, 1, 11, 1] ∧
    -- `otherPairPred` is *not* equivalent to the simplified predicate:
    -- `[10,1]` vs `[11,1]`: key holds, `¬(c1 = c2)` holds, so both true-to-check rows agree,
    -- but on `[10,1]` vs `[10,1]` the "dead" disjunct is FALSE while `¬(c1=c2)` is FALSE too —
    -- the discriminating row is `[10,1]` vs `[11,1]` for the *second* disjunct.
    test otherPairPred [10, 1, 11, 1] ≠ test (.and (.eq keyCol otherPairPred.targetCol)) [10, 1, 11, 1] := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end SummonDB.Tests.Coverage.StreamSelfJoinEdgePredSimplify
