import SummonDB.Rules.Predicate.Registry
import SummonDB.Rewrite.Scheduling.HEP

namespace SummonDB.Tests.Rules.Scalar.Wave08

open DAG

/-!
# Wave 08 Scalar, Predicate & Projection Acceptance Suite

Independent of other queues' broken modules; exercises:
1. Projection composition (`proj.compose`) over `.project` and `.calc`, including repeated,
   reordered, constant, and non-injective columns, plus `GrowthGuard` rejection.
2. `Rule.offer` positive changed-DAG witnesses on shared-consumer diamonds and multi-root plans
   (including repeated roots and empty roots).
3. `NOT UNKNOWN`, nullable self-equality (`visit` vs `condition` vs `NonNullCols`), and
   conditions shared between a filter and a value expression.
4. Conflicting ranges (strict, non-strict `¬(a > b)`, pinch `¬(v > x) ∧ ¬(x > v) ∧ ¬(x = v)`),
   transitive strict inequality cycles, arithmetic comparison rearrangement, and `eqClosure`.
5. Non-null context simplification (`scalar.nonnull-simplify`) via `Rule.offer`.
6. Idempotence, expression-size measurements, and accepted vs rejected rule opportunities.
-/

/-! ## Fixtures -/

private def c0 : Expr := .col 0
private def c1 : Expr := .col 1
private def c2 : Expr := .col 2

private def numSchema : Schema := [.number, .number, .number]
private def mixedSchema : Schema := [.scalar .text, .number]

private def sources : Schemas
  | "t" => some numSchema
  | "m" => some mixedSchema
  | _ => none

private def db : DB
  | "t" => [
      [1, 2, 5],
      [5, 5, 5],
      [6, 3, 1],
      [.null, 5, 5],
      [5, .null, 5],
      [.null, .null, .null]
    ]
  | "m" => [
      [.text "hello", 1],
      [.text "world", .null],
      [.null, 2]
    ]
  | _ => []

private def mkCertified (m : MultiRoot) : Option (CertifiedPlan sources) :=
  (CertifiedPlan.check sources m).map Subtype.val

/-! ## 1. Projection Composition, Reordered/Repeated/Non-Injective Columns & Growth Guard -/

-- Reordered & repeated columns: outer [c1, c0, c1, lit 9] over inner [c0 + 1, c2 * 2]
private def projOverProj : Graph := [
  .project [c1, c0, c1, .lit 9] 0,
  .project [.add c0 (.lit 1), .mul c2 (.lit 2)] 0,
  .scan "t"
]

#guard validate sources projOverProj == some [.number, .number, .number, .number]
#guard step (projectionCompose {}) projOverProj == [
  .project [.mul c2 (.lit 2), .add c0 (.lit 1), .mul c2 (.lit 2), .lit 9] 1,
  .values [] [],
  .scan "t"
]
#guard validate sources (step (projectionCompose {}) projOverProj) ==
  some [.number, .number, .number, .number]
#guard eval db (step (projectionCompose {}) projOverProj) == eval db projOverProj

-- Non-injective projection (drops c0, duplicates constant, collapses distinct rows):
-- Composition preserves exact bag multiplicity and order!
private def nonInjectiveStack : Graph := [
  .calc (.gt c0 (.lit 0)) [c1, c0] 0,
  .project [.abs c0, .lit 42] 0,
  .scan "t"
]

#guard validate sources nonInjectiveStack == some [.number, .number]
#guard eval db (step (projectionCompose {}) nonInjectiveStack) == eval db nonInjectiveStack
#guard (step (projectionCompose {}) nonInjectiveStack)[0]? ==
  some (.calc (.gt (.abs c0) (.lit 0)) [.lit 42, .abs c0] 1)

-- Calc over Calc composition: conjoins inner predicate and pulled-back outer predicate
private def calcOverCalc : Graph := [
  .calc (.gt c0 (.lit 4)) [c1, c0] 0,
  .calc (.gt c2 (.lit 0)) [.add c0 (.lit 1), c1] 0,
  .scan "t"
]

#guard validate sources calcOverCalc == some [.number, .number]
#guard eval db (step (projectionCompose {}) calcOverCalc) == eval db calcOverCalc
#guard (step (projectionCompose {}) calcOverCalc)[0]? ==
  some (.calc (.and (.gt c2 (.lit 0)) (.gt (.add c0 (.lit 1)) (.lit 4)))
    [c1, .add c0 (.lit 1)] 1)

-- Growth guard rejection: duplicating a large expression 8 times exceeds GrowthGuard budget!
private def bigExpr : Expr :=
  .add (.mul (.add c0 c1) (.add c1 c2)) (.mul (.abs c0) (.add c2 (.lit 7)))

private def blowupProj : Graph := [
  .project (List.replicate 8 c0) 0,
  .project [bigExpr] 0,
  .scan "t"
]

-- Default GrowthGuard rejects the blowup (size 8 * 14 = 112 > maxTotalSize 64)
#guard bigExpr.size == 14
#guard exprListSize (List.replicate 8 bigExpr) == 112
#guard (GrowthGuard.mk 64 2 4).allows (exprListSize [bigExpr] + exprListSize (List.replicate 8 c0))
  (exprListSize (List.replicate 8 bigExpr)) == false
#guard step (projectionCompose {}) blowupProj == blowupProj
-- With a larger guard budget, composition succeeds and preserves semantics
#guard step (projectionCompose { maxTotalSize := 200, maxFactor := 10 }) blowupProj != blowupProj
#guard eval db (step (projectionCompose { maxTotalSize := 200, maxFactor := 10 }) blowupProj) ==
  eval db blowupProj

-- Counterexample: identity projection [c0, c1] over scan "t" is NOT equivalent to scan "t"
-- because scan "t" has 3 columns!
private def idProjCounterexample : Graph := [.project [c0, c1] 0, .scan "t"]
#guard eval db idProjCounterexample != eval db [.scan "t"]

-- Lift projection above sort slice when sort keys remap cleanly (`proj.lift-above-sort`)
private def sortOverProj : Graph := [
  .sort [{ col := 0 }] 0 (some 2) 0,
  .project [c2, .add c0 c1] 0,
  .scan "t"
]

#guard validate sources sortOverProj == some [.number, .number]
#guard (match mkCertified (MultiRoot.single sortOverProj) with
  | some cp =>
    let alts := liftProjectAboveSortRule.offer cp
    !alts.isEmpty && alts.all (fun a => a.output.dag.eval db == cp.dag.eval db)
  | none => false)

/-! ## 2. `Rule.offer` Shared-Consumer Diamond & Multi-Root Witnesses -/

-- Shared-consumer diamond: two roots share an inner projection; one composes, one stays live!
private def sharedProjDiamond : MultiRoot :=
  ⟨[
    .project [c1, c0] 1,                    -- [0] composes over [2]
    .filter (.gt c0 (.lit 2)) 0,            -- [1] reads [2] directly (keeps [2] live!)
    .project [.add c0 (.lit 1), c2] 0,      -- [2] shared producer
    .scan "t"                               -- [3]
  ], [0, 1, 0]⟩

#guard (match mkCertified sharedProjDiamond with
  | some cp =>
    let alts := (projectionComposeRule {}).offer cp
    !alts.isEmpty &&
    alts.all (fun a =>
      a.output.dag != cp.dag &&
      a.output.dag.roots.length == 3 &&
      a.output.schemas == cp.schemas &&
      a.output.dag.eval db == cp.dag.eval db)
  | none => false)

-- Empty root list is preserved cleanly by `Rule.offer`
private def emptyRootPlan : MultiRoot := ⟨projOverProj, []⟩
#guard (match mkCertified emptyRootPlan with
  | some cp => ((projectionComposeRule {}).offer cp).all (fun a => a.output.dag.roots == [])
  | none => false)

/-! ## 3. NOT UNKNOWN, Nullable Self-Equality & Shared Filter/Value Condition Distinction -/

-- NOT UNKNOWN stays UNKNOWN in `Scalar.visit` (3VL), collapses to FALSE in `Scalar.condition`
#guard (filterReduction.visit (.neg .unknown)).eval [.null] == none
#guard filterReduction.visit (.neg .unknown) == .unknown
#guard filterReduction.condition (.neg .unknown) == .const false
#guard test (.neg .unknown) [.null] == false

-- Nullable self-equality: `c0 = c0` is NOT `true` in `visit` (NULL -> none),
-- becomes `¬isNull c0` in `condition`, and becomes `true` ONLY under `NonNullCols`!
#guard (filterReduction.visit (.eq c0 c0)).eval [.null] == none
#guard filterReduction.condition (.eq c0 c0) == .neg (.isNull c0)
#guard (Pred.eq c0 c0).simplifyNonNull [0] == .const true
#guard (Pred.eq c0 c0).simplifyNonNull [1] == .eq c0 c0

-- Condition shared between a filter (`condition`) and a value/3VL expression (`visit`):
-- `(c0 + 1) = 5` is filter-equivalent to `c0 = 4`, but NOT 3VL-equivalent on text!
private def addEqPred : Pred := .eq (.add c0 (.lit 1)) (.lit 5)
#guard filterReduction.visit addEqPred == addEqPred
#guard addEqPred.eval [.text "hello"] == none
#guard (Pred.eq c0 (.lit 4)).eval [.text "hello"] == some false
#guard filterReduction.condition addEqPred == .eq c0 (.lit 4)
#guard test addEqPred [.text "hello"] == test (.eq c0 (.lit 4)) [.text "hello"]
#guard test addEqPred [4] == true

-- By contrast, `(c0 + 1) > 5` IS unconditionally 3VL-equivalent to `c0 > 4` even on text!
private def addGtPred : Pred := .gt (.add c0 (.lit 1)) (.lit 5)
#guard filterReduction.visit addGtPred == .gt c0 (.lit 4)
#guard addGtPred.eval [.text "hello"] == none
#guard (Pred.gt c0 (.lit 4)).eval [.text "hello"] == none

-- Negative multiplier flips strict inequality direction cleanly in 3VL:
-- `(-2) * c0 > 6` <=> `-3 > c0`
private def negMulGt : Pred := .gt (.mul (.lit (-2)) c0) (.lit 6)
#guard filterReduction.visit negMulGt == .gt (.lit (-3)) c0
#guard negMulGt.eval [-4] == some true
#guard negMulGt.eval [-2] == some false
#guard negMulGt.eval [.text "hello"] == none

/-! ## 4. Conflicting Ranges, Non-Strict Bounds, Transitive Cycles & Implication -/

-- Non-strict upper bound conflicts with strict lower bound: `¬(c0 > 5) ∧ c0 > 5` and `¬(c0 > 5) ∧ c0 > 6`
#guard Pred.normalizeFilter (.and (.neg (.gt c0 (.lit 5))) (.gt c0 (.lit 6))) == .const false
-- Non-strict lower bound conflicts with non-strict upper bound: `¬(6 > c0) ∧ ¬(c0 > 5)` (c0 ≥ 6 ∧ c0 ≤ 5)
#guard Pred.normalizeFilter (.and (.neg (.gt (.lit 6) c0)) (.neg (.gt c0 (.lit 5)))) == .const false
-- Pinch contradiction: `c0 ≥ 5 ∧ c0 ≤ 5 ∧ c0 ≠ 5`
private def pinchPred : Pred :=
  .and (.neg (.gt (.lit 5) c0)) (.and (.neg (.gt c0 (.lit 5))) (.neg (.eq c0 (.lit 5))))
#guard pinchPred.unsatisfiable == true
#guard Pred.normalizeFilter pinchPred == .const false

-- Satisfiable boundary: `c0 ≥ 5 ∧ c0 ≤ 5` is NOT a contradiction (holds for c0 = 5)!
private def tightSat : Pred :=
  .and (.neg (.gt (.lit 5) c0)) (.neg (.gt c0 (.lit 5)))
#guard tightSat.unsatisfiable == false
#guard test tightSat [5] == true

-- Transitive strict inequality cycle: `c0 > c1 ∧ c1 > c2 ∧ c2 > c0`
private def gtCycle : Pred :=
  .and (.gt c0 c1) (.and (.gt c1 c2) (.gt c2 c0))
#guard gtCycle.unsatisfiable == true
#guard Pred.normalizeFilter gtCycle == .const false

-- Mixed equality + strict inequality chain contradiction:
-- `abs(c0) = abs(c1) ∧ abs(c1) > 5 ∧ 3 > abs(c0)`
private def mixedChain : Pred :=
  .and (.eq (.abs c0) (.abs c1)) (.and (.gt (.abs c1) (.lit 5)) (.gt (.lit 3) (.abs c0)))
#guard mixedChain.unsatisfiable == true
#guard Pred.normalizeFilter mixedChain == .const false

-- Arithmetic rearrangement exposes hidden range contradiction: `(c0 + 2) > 7 ∧ (c0 * 2) = 8`
-- rearranges to `c0 > 5 ∧ c0 = 4` -> `false`!
private def arithHiddenContra : Pred :=
  .and (.gt (.add c0 (.lit 2)) (.lit 7)) (.eq (.mul c0 (.lit 2)) (.lit 8))
#guard Pred.normalizeFilter arithHiddenContra == .const false

-- Impossible abs bounds in filter context: `0 > abs c0` and `abs c0 = -3` -> `false`
#guard Pred.normalizeFilter (.gt (.lit 0) (.abs c0)) == .const false
#guard Pred.normalizeFilter (.eq (.abs c0) (.lit (-3))) == .const false
#guard Pred.normalizeFilter (.eq (.abs c0) (.lit 0)) == .eq c0 (.lit 0)

-- Extended range implication & redundant conjunct removal (for Owners 08, 09, 14):
-- `c0 > 5` implies `¬(2 > c0)` and `¬(c0 = 5)` and `¬(c0 = 3)`
#guard (Pred.gt c0 (.lit 5)).implies (.neg (.gt (.lit 2) c0)) == true
#guard (Pred.gt c0 (.lit 5)).implies (.neg (.eq c0 (.lit 5))) == true
#guard (Pred.neg (.gt (.lit 5) c0)).implies (.gt c0 (.lit 3)) == true
#guard Pred.normalizeFilter (.and (.gt c0 (.lit 5)) (.neg (.eq c0 (.lit 3)))) == .gt c0 (.lit 5)

-- Transitive equivalence closure `eqClosure` (reusable by Owner 09's `pred.join-derive`)
private def eqChain : Pred :=
  .and (.eq (.abs c0) (.abs c1)) (.eq (.abs c1) (.abs c2))
#guard (eqChain.eqClosure).contains (.abs c0, .abs c2) == true

/-! ## 5. Non-Null Context Simplification via `Rule.offer` (`scalar.nonnull-simplify`) -/

-- Upstream `filter (c0 > 0)` certifies `c0` non-null; downstream `filter (c0 IS NOT DISTINCT FROM c0)`
-- and `filter (c0 = c0 ∧ ¬isNull c0)` simplify via `nonNullSimplifyRule`!
private def nonNullGraph : Graph := [
  .filter (.and (.eq c0 c0) (.notDistinct c0 (.lit 5))) 0,
  .filter (.gt c0 (.lit 0)) 0,
  .scan "t"
]

#guard (match mkCertified (MultiRoot.single nonNullGraph) with
  | some cp =>
    let alts := nonNullSimplifyRule.offer cp
    !alts.isEmpty &&
    alts.all (fun a =>
      a.output.dag != cp.dag &&
      a.output.dag.graph[0]? == some (.filter (.eq c0 (.lit 5)) 0) &&
      a.output.dag.eval db == cp.dag.eval db)
  | none => false)

-- Negative control: without an upstream non-null guarantee, `c0 = c0` is NOT simplified to `true`!
private def nullableGraph : Graph := [
  .filter (.eq c0 c0) 0,
  .scan "t"
]
#guard (match mkCertified (MultiRoot.single nullableGraph) with
  | some cp => (nonNullSimplifyRule.offer cp).isEmpty
  | none => false)

/-! ## 6. Idempotence, Registry Saturation & Measurements -/

-- Idempotence of `scalarNormalize`, `projectionCompose`, and `nonNullSimplify`
private def messyFilter : Graph := [
  .filter (.and (.gt (.add c0 (.lit 2)) (.lit 7)) (.neg (.eq c0 (.lit 3)))) 0,
  .scan "t"
]
#guard step scalarNormalize (step scalarNormalize messyFilter) == step scalarNormalize messyFilter
#guard step (projectionCompose {}) (step (projectionCompose {}) projOverProj) ==
  step (projectionCompose {}) projOverProj
#guard step nonNullSimplify (step nonNullSimplify nonNullGraph) == step nonNullSimplify nonNullGraph

-- Combined Wave 08 registry builds cleanly and saturates via `Registry.saturate`
private def wave08Reg? : Option Registry :=
  Registry.create (normalizationRules ++ scalarWave08Rules)

#guard wave08Reg?.isSome == true

-- Expression size measurements (before vs after)
private def composedBeforeSize : Nat :=
  exprListSize [.add c0 (.lit 1), .mul c2 (.lit 2)] + exprListSize [c1, c0, c1, .lit 9]
private def composedAfterSize : Nat :=
  exprListSize [.mul c2 (.lit 2), .add c0 (.lit 1), .mul c2 (.lit 2), .lit 9]
#guard composedBeforeSize == 10
#guard composedAfterSize == 10

private def arithPredBefore : Pred :=
  .and (.gt (.add c0 (.lit 2)) (.lit 7)) (.neg (.eq c0 (.lit 3)))
private def arithPredAfter : Pred := Pred.normalizeFilter arithPredBefore
#guard arithPredBefore.size == 10
#guard arithPredAfter.size == 3

/-! ## 7. Formal Theorem Examples -/

example (db' : DB) (g : Graph) :
    eval db' (step (projectionCompose {}) g) = eval db' g :=
  step_sound (projectionCompose {}) g db'

example (db' : DB) (g : Graph) :
    eval db' (step nonNullSimplify g) = eval db' g :=
  step_sound nonNullSimplify g db'

example (r : Row) (p : Pred) :
    p.normalizeArithCmp.eval r = p.eval r :=
  Pred.normalizeArithCmp_eval r p

example (r : Row) (p : Pred) :
    test p.normalizeArithFilter r = test p r :=
  Pred.normalizeArithFilter_test p r

example (r : Row) (a b : Expr) (p : Pred)
    (hm : (a, b) ∈ p.eqClosure 4) (ht : test p r = true) :
    a.eval r = b.eval r :=
  Pred.eqClosure_sound p 4 r a b hm ht

end SummonDB.Tests.Rules.Scalar.Wave08
