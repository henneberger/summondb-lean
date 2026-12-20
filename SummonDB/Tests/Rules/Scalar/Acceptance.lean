import SummonDB.Verification.Scheduling
import SummonDB.Tests.Driver
import SummonDB.Statistics.Collection
import SummonDB.Rules.Expression.Normalize
import SummonDB.Rules.Predicate.Implication
import SummonDB.Rules.Predicate.Normalize
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.Rules.Scalar.Acceptance

open DAG

/-! ## Fixtures -/

private def c0 : Expr := .col 0
private def c1 : Expr := .col 1
private def c2 : Expr := .col 2

private def numSchema : Schema := [.number, .number, .number]
private def mixedSchema : Schema := [.scalar .text, .number]

private def testSources : Schemas
  | "t" => some numSchema
  | "m" => some mixedSchema
  | _ => none

private def testDB : DB
  | "t" => [
      [1, 1, 5],
      [5, 5, 5],
      [6, 6, 5],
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

private def numScan : Node := .scan "t"
private def mixedScan : Node := .scan "m"

/-! ## 1. Expression Normalization: Positive Cases -/

-- Constant reassociation in nested addition and multiplication
#guard scalarReduction.walk (.add (.add c0 (.lit 2)) (.lit 3)) == .add c0 (.lit 5)
#guard scalarReduction.walk (.add (.lit 2) (.add (.lit 3) c0)) == .add c0 (.lit 5)
#guard scalarReduction.walk (.mul (.mul c0 (.lit 2)) (.lit 3)) == .mul c0 (.lit 6)
#guard scalarReduction.walk (.mul (.lit 2) (.mul c0 (.lit 3))) == .mul c0 (.lit 6)

-- Numeric-or-null identity elimination (safe on abs/add/mul results)
#guard scalarReduction.walk (.add (.abs c0) (.lit 0)) == .abs c0
#guard scalarReduction.walk (.add (.lit 0) (.add c0 (.lit 1))) == .add c0 (.lit 1)
#guard scalarReduction.walk (.mul (.abs c0) (.lit 1)) == .abs c0
#guard scalarReduction.walk (.mul (.lit 1) (.mul c0 (.lit 2))) == .mul c0 (.lit 2)

-- Reassociation + identity elimination cascade: (|c0| + 3) + (-3) => |c0|
#guard scalarReduction.walk (.add (.add (.abs c0) (.lit 3)) (.lit (-3))) == .abs c0

-- Non-numeric / NULL literal absorption in arithmetic
#guard scalarReduction.walk (.add c0 (.lit .null)) == .lit .null
#guard scalarReduction.walk (.add (.lit .null) c0) == .lit .null
#guard scalarReduction.walk (.mul c0 (.lit .null)) == .lit .null
#guard scalarReduction.walk (.mul (.lit (.text "bad")) c0) == .lit .null

-- Algebraic abs simplifications
#guard scalarReduction.walk (.abs (.mul (.lit (-1)) c0)) == .abs c0
#guard scalarReduction.walk (.abs (.mul c0 (.lit (-1)))) == .abs c0
#guard scalarReduction.walk (.abs (.add (.abs c0) (.lit 5))) == .add (.abs c0) (.lit 5)
#guard scalarReduction.walk (.abs (.mul (.abs c0) (.abs c1))) == .mul (.abs c0) (.abs c1)
#guard scalarReduction.walk (.mul (.abs c0) (.abs c0)) == .mul c0 c0

/-! ## 2. Expression Counterexamples & Negative Safety Cases -/

-- NULL * 0 is NULL, NOT 0: col 0 * 0 must NOT simplify to 0
#guard scalarReduction.walk (.mul c0 (.lit 0)) == .mul c0 (.lit 0)
#guard (Expr.mul c0 (.lit 0)).eval [.null] == .null
#guard (Expr.lit 0).eval [.null] == .num 0

-- Non-numeric col + 0 is NULL, NOT col: col 0 + 0 must NOT simplify to col 0
#guard scalarReduction.walk (.add c0 (.lit 0)) == .add c0 (.lit 0)
#guard (Expr.add c0 (.lit 0)).eval [.text "hello"] == .null
#guard c0.eval [.text "hello"] == .text "hello"

-- Non-numeric col * 1 is NULL, NOT col: col 0 * 1 must NOT simplify to col 0
#guard scalarReduction.walk (.mul c0 (.lit 1)) == .mul c0 (.lit 1)
#guard (Expr.mul c0 (.lit 1)).eval [.text "hello"] == .null

-- Reassociating (col 0 + 3) + (-3) stops at (col 0 + 0), preserving text -> NULL semantics
#guard scalarReduction.walk (.add (.add c0 (.lit 3)) (.lit (-3))) == .add c0 (.lit 0)
#guard (Expr.add (.add c0 (.lit 3)) (.lit (-3))).eval [.text "hello"] == .null
#guard (Expr.add c0 (.lit 0)).eval [.text "hello"] == .null

/-! ## 3. Exact 3-Valued NULL-Safe Predicate & Boolean Absorption Rewrites -/

-- NULL-safe comparisons
#guard scalarReduction.visit (.notDistinct c0 c0) == .const true
#guard scalarReduction.visit (.notDistinct c0 (.lit .null)) == .isNull c0
#guard scalarReduction.visit (.notDistinct (.lit .null) c0) == .isNull c0
#guard scalarReduction.visit (.eq c0 (.lit .null)) == .unknown
#guard scalarReduction.visit (.eq (.lit .null) c0) == .unknown
#guard scalarReduction.visit (.gt c0 (.lit .null)) == .unknown
#guard scalarReduction.visit (.gt (.lit .null) c0) == .unknown

-- Incomparable / unordered literal types
#guard scalarReduction.visit (.gt c0 (.lit (.array [.num 1]))) == .unknown
#guard scalarReduction.visit (.gt (.lit (.record [("a", .num 1)])) c0) == .unknown
#guard scalarReduction.visit (.gt (.lit (.text "a")) (.lit 1)) == .unknown
#guard scalarReduction.visit (.eq (.lit (.text "a")) (.lit 1)) == .const false

-- isNull propagation through numeric-or-null expressions
#guard scalarReduction.visit (.isNull (.abs (.add c0 (.lit 1)))) == .isNull (.add c0 (.lit 1))
#guard scalarReduction.visit (.isNull (.add (.abs c0) (.lit 5))) == .isNull (.abs c0)
-- Counterexample: isNull (abs (col 0)) must NOT become isNull (col 0) because text -> NULL under abs
#guard scalarReduction.visit (.isNull (.abs c0)) == .isNull (.abs c0)
#guard (Pred.isNull (.abs c0)).eval [.text "hello"] == some true
#guard (Pred.isNull c0).eval [.text "hello"] == some false

-- Kleene 3-valued idempotence, absorption, associative dedup, factoring, De Morgan
private def pA : Pred := .gt c0 (.lit 1)
private def pB : Pred := .eq c1 (.lit 2)
private def pC : Pred := .gt c2 (.lit 3)

#guard scalarReduction.visit (.and pA pA) == pA
#guard scalarReduction.visit (.or pA pA) == pA
#guard scalarReduction.visit (.and pA (.or pA pB)) == pA
#guard scalarReduction.visit (.and (.or pB pA) pA) == pA
#guard scalarReduction.visit (.or pA (.and pA pB)) == pA
#guard scalarReduction.visit (.or (.and pB pA) pA) == pA
#guard scalarReduction.visit (.and (.and pA pB) pA) == .and pA pB
#guard scalarReduction.visit (.or (.or pA pB) pB) == .or pA pB
#guard scalarReduction.visit (.or (.and pA pB) (.and pA pC)) == .and pA (.or pB pC)
#guard scalarReduction.visit (.and (.or pA pB) (.or pA pC)) == .or pA (.and pB pC)
#guard scalarReduction.visit (.neg (.and (.neg pA) (.neg pB))) == .or pA pB
#guard scalarReduction.visit (.neg (.or (.neg pA) (.neg pB))) == .and pA pB

-- Guarded 2-valued complement & complement-absorption (ONLY when isBoolean)
private def bNull : Pred := .isNull c0
#guard bNull.isBoolean == true
#guard pA.isBoolean == false
#guard scalarReduction.visit (.and bNull (.neg bNull)) == .const false
#guard scalarReduction.visit (.or bNull (.neg bNull)) == .const true
#guard scalarReduction.visit (.and bNull (.or (.neg bNull) pA)) == .and bNull pA
#guard scalarReduction.visit (.or bNull (.and (.neg bNull) pA)) == .or bNull pA

/-! ## 4. SQL UNKNOWN Preservation: Filter Equivalence vs Truth-Value Equivalence -/

-- Non-boolean p ∨ ¬p MUST NOT simplify to true (counterexample on NULL!)
#guard scalarReduction.visit (.or pA (.neg pA)) == .or pA (.neg pA)
#guard Pred.normalizeFilter (.or pA (.neg pA)) == .or pA (.neg pA)
#guard (Pred.or pA (.neg pA)).eval [.null] == none
#guard test (.or pA (.neg pA)) [.null] == false
#guard test (.const true) [.null] == true

-- Non-boolean ¬(p ∧ ¬p) MUST NOT simplify to true (on NULL, eval is unknown -> rejected)
#guard scalarReduction.visit (.neg (.and pA (.neg pA))) == .neg (.and pA (.neg pA))
#guard test (.neg (.and pA (.neg pA))) [.null] == false

-- Non-boolean p ∧ ¬p in top-level filter context DOES collapse to false
#guard Pred.normalizeFilter (.and pA (.neg pA)) == .const false
#guard test (.and pA (.neg pA)) [.null] == false

-- NULL self-equality: eq c0 c0 is NOT const true; under neg it is NOT isNull c0;
-- in top-level filter context it simplifies to ¬isNull c0
#guard scalarReduction.visit (.eq c0 c0) == .eq c0 c0
#guard (Pred.eq c0 c0).eval [.null] == none
#guard scalarReduction.visit (.neg (.eq c0 c0)) == .neg (.eq c0 c0)
#guard test (.neg (.eq c0 c0)) [.null] == false
#guard test (.isNull c0) [.null] == true
#guard Pred.normalizeFilter (.eq c0 c0) == .neg (.isNull c0)

-- Strict irreflexivity: gt c0 c0 collapses to false in filter context,
-- but ¬(gt c0 c0) does NOT collapse to true (on NULL, eval is unknown -> rejected)
#guard scalarReduction.visit (.neg (.gt c0 c0)) == .neg (.gt c0 c0)
#guard test (.neg (.gt c0 c0)) [.null] == false
#guard Pred.normalizeFilter (.gt c0 c0) == .const false

/-! ## 5. Equality Propagation, Contradictions, Ranges & Implication API (for Owner 09) -/

-- Transitive equality chain contradiction: c0 = c1 ∧ c1 = c2 ∧ c2 = 5 ∧ c0 > 10 => false
private def chainContra : Pred :=
  .and (.eq c0 c1) (.and (.eq c1 c2) (.and (.eq c2 (.lit 5)) (.gt c0 (.lit 10))))
#guard Pred.normalizeFilter chainContra == .const false

-- Direct constant contradiction: c0 = 1 ∧ c0 = 2 => false
#guard Pred.normalizeFilter (.and (.eq c0 (.lit 1)) (.eq c0 (.lit 2))) == .const false

-- Contradictory range bounds: c0 > 5 ∧ 3 > c0 => false, c0 > 5 ∧ 5 > c0 => false
#guard Pred.normalizeFilter (.and (.gt c0 (.lit 5)) (.gt (.lit 3) c0)) == .const false
#guard Pred.normalizeFilter (.and (.gt c0 (.lit 5)) (.gt (.lit 5) c0)) == .const false

-- NULL contradiction: isNull c0 ∧ c0 + 1 > 0 => false
#guard Pred.normalizeFilter (.and (.isNull c0) (.gt (.add c0 (.lit 1)) (.lit 0))) == .const false

-- Redundant conjunct removal: range subsumption, arithmetic rearrangement & implied non-null
#guard Pred.normalizeFilter (.and (.gt c0 (.lit 5)) (.gt c0 (.lit 2))) == .gt c0 (.lit 5)
#guard Pred.normalizeFilter (.and (.eq c0 (.lit 5)) (.gt c0 (.lit 2))) == .eq c0 (.lit 5)
#guard Pred.normalizeFilter (.and (.neg (.isNull c0)) (.gt (.add c0 (.lit 1)) (.lit 5))) ==
  .gt c0 (.lit 4)
#guard Pred.normalizeFilter (.and (.neg (.isNull c0)) (.gt (.add c0 c1) (.lit 5))) ==
  .gt (.add c0 c1) (.lit 5)

-- Reusable Owner 09 interface checks
#guard (Pred.gt (.add c0 (.lit 1)) (.lit 5)).rejectsNull c0 == true
#guard (Pred.isNull c0).rejectsNull c0 == false
#guard (Pred.and (.eq c0 (.lit 5)) (.gt c1 (.lit 2))).implies (.gt c0 (.lit 3)) == true
#guard (Pred.and (.gt c0 (.lit 5)) (.gt (.lit 3) c0)).isContradiction == true
#guard ((Pred.eq c0 c1).impliedEqs).contains (c0, c1) == true
#guard ((Pred.eq c0 c1).impliedEqs).contains (c1, c0) == true

/-! ## 6. Single Pass Schedule Integration, Shared-Consumer DAG, HEP & Checked Search -/

-- Single pass `scalarNormalize` works with `step`, `hep`, and `Optimizer.checked`
private def filterGraph : Graph :=
  [.filter chainContra 0, numScan]

#guard step scalarNormalize filterGraph == [.filter (.const false) 0, numScan]
#guard hepGraph [scalarNormalize, trivial] filterGraph 1 == [.values [] [], .values [] []]
#guard eval testDB (step scalarNormalize filterGraph) == eval testDB filterGraph

-- Shared-consumer diamond DAG: two distinct consumers read the same producer
private def sharedDiamond : Graph := [
  .union true 0 1,
  .filter (.and (.gt c0 (.lit 5)) (.gt c0 (.lit 2))) 1,
  .filter (.and (.neg (.isNull c0)) (.eq c0 c0)) 0,
  numScan
]

#guard valid sharedDiamond == true
#guard valid (step scalarNormalize sharedDiamond) == true
#guard validate testSources sharedDiamond == some numSchema
#guard validate testSources (step scalarNormalize sharedDiamond) == some numSchema
#guard eval testDB (step scalarNormalize sharedDiamond) == eval testDB sharedDiamond

-- HEP and cost-based search (`Optimizer`) use the exact same `scalarNormalize` pass
private def scalarSchedule : List Pass := [scalarNormalize, trivial, share]
private def scalarOpt : Optimizer :=
  { stats := Stats.collect testDB, registry := fixtureRegistry scalarSchedule (by decide) }

private def absorbGraph : Graph := [
  .filter (.and (.gt c0 (.lit 4)) (.or (.gt c0 (.lit 4)) (.eq c1 (.lit 5)))) 0,
  .project [.add (.add (.abs c0) (.lit 3)) (.lit (-3)), c1, c2] 0,
  numScan
]

#guard validate testSources absorbGraph == some numSchema
#guard (singletonPlan scalarOpt testSources absorbGraph).isSome == true
#guard eval testDB (hepGraph scalarSchedule absorbGraph 1) == eval testDB absorbGraph
#guard eval testDB (selectedGraph scalarOpt absorbGraph (sources := testSources)) == eval testDB absorbGraph

-- Batch measurement: deterministic simplification of a 60-expression projection batch
private def exprBatch (n : Nat) : List Expr :=
  (List.range n).map fun k =>
    .add (.add (.abs (.mul (.lit (-1)) c0)) (.lit (.num (k : ℚ)))) (.lit (.num (-(k : ℚ))))

private def batchGraph : Graph := [.project (exprBatch 60) 0, numScan]
#guard step scalarNormalize batchGraph == [.project (List.replicate 60 (.abs c0)) 0, numScan]

/-! ## 7. Formal Theorem Examples -/

example (db : DB) (g : Graph) :
    eval db (step scalarNormalize g) = eval db g :=
  step_sound scalarNormalize g db

example (db : DB) (g : Graph) (n : Nat) :
    eval db (hepGraph [scalarNormalize, trivial] g n) = eval db g :=
  hepGraph_sound [scalarNormalize, trivial] g n db

example (r : Row) (p q : Pred) :
    (scalarReduction.visit (.and p (.or p q))).eval r = p.eval r := by
  rw [scalarReduction.visit_sound]
  simp only [Pred.eval]
  rcases p.eval r with _ | (_ | _) <;> rcases q.eval r with _ | (_ | _) <;> rfl

example (r : Row) (a : Expr) (h : test (.eq a (.lit 5)) r = true) :
    test (.gt a (.lit 2)) r = true := by
  apply Pred.conjunctImplies_sound (.eq a (.lit 5)) (.gt a (.lit 2)) r _ h
  simp only [Pred.conjunctImplies, Pred.eqLit?, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  right; right
  exact ⟨trivial, by decide⟩

example (r : Row) (a : Expr) (h : test (.and (.eq a (.lit 5)) (.gt c1 (.lit 2))) r = true) :
    test (.gt a (.lit 3)) r = true := by
  have h1 : test (.eq a (.lit 5)) r = true := (Bool.and_eq_true _ _ |>.mp (by simpa [test_and] using h)).1
  apply Pred.conjunctImplies_sound (.eq a (.lit 5)) (.gt a (.lit 3)) r _ h1
  simp only [Pred.conjunctImplies, Pred.eqLit?, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  right; right
  exact ⟨trivial, by decide⟩

example (r : Row) (h : test (.gt (.add c0 (.lit 1)) (.lit 5)) r = true) :
    c0.eval r ≠ .null :=
  Pred.rejectsNull_sound c0 _ r (by decide) h

end SummonDB.Tests.Rules.Scalar.Acceptance
