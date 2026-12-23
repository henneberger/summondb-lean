import SummonDB.Rules.Stream.Inequality
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG Rules.Stream

private def ineqSources : Schemas
  | "l" => some [.number, .number]
  | "r" => some [.number, .number]
  | _ => some [.number, .number]

private def ineqDb : DB
  | "l" => [[1, 10], [2, 20], [.null, 30]]
  | "r" => [[1, 2], [1, 1], [1, .null], [.null, 2]]
  | _ => []

/-- Join ON predicate with sibling column equality `c0 = c2`, a negated equality `¬(c0 = c3)`,
and a duplicate negated equality modulo `c0 = c2` with swapped operands `¬(c3 = c2)`. -/
private def witnessOnPred : Pred :=
  .and (.eq (.col 0) (.col 2))
    (.and (.neg (.eq (.col 0) (.col 3))) (.neg (.eq (.col 3) (.col 2))))

private def witnessExpectedPred : Pred :=
  .and (.eq (.col 0) (.col 2)) (.neg (.eq (.col 0) (.col 3)))

private def witnessGraph : Graph :=
  [ .join .inner witnessOnPred 0 1,
    .scan "l",
    .scan "r" ]

/-- Integration witness for `stream.eq-class-neq-dedup`:
    eliminates `¬(c3 = c2)` modulo sibling equality `c0 = c2` and operand symmetry,
    exercising NULL rows in both inputs. -/
def InequalityWitness : Witness :=
  { id := "stream.eq-class-neq-dedup"
    graph := witnessGraph
    sources := ineqSources
    db := ineqDb }

/-! ## Soundness & NULL Theorems -/

theorem inequalityTopicRule_offer_sound {s : Schemas} (p : CertifiedPlan s)
    {a : Alternative p} (ha : a ∈ InequalityTopicRule.offer p) :
    Refines (fun db => db.Conforms s) .bag a.output.dag p.dag ∧ a.output.dag.validate s = some p.schemas :=
  ⟨Rule.offer_preserves ha, a.validate_eq⟩

theorem inequalityWitness_nonempty :
    DAG.eval InequalityWitness.db InequalityWitness.graph = [[1, 10, 1, 2]] := by
  decide

theorem inequalityWitness_dedup_exact (db : DB) :
    DAG.eval db [.join .inner witnessExpectedPred 0 1, .scan "l", .scan "r"] =
      DAG.eval db InequalityWitness.graph := by
  simpa [InequalityWitness, witnessGraph, witnessOnPred, witnessExpectedPred,
    DAG.eval, DAG.tables, Node.exec] using
    joinRows_dedupJoinIneqs .inner witnessOnPred (db "l") (db "r")

/-- NULL preservation: when `col 3` is `NULL`, both `witnessOnPred` and its deduplicated form
reject the row (3VL UNKNOWN). -/
theorem inequality_null_right_rejected :
    test (dedupJoinIneqs witnessOnPred) [1, 10, 1, .null] = false ∧
      test witnessOnPred [1, 10, 1, .null] = false := by
  constructor
  · rw [dedupJoinIneqs_test]
    decide
  · decide

/-- NULL preservation under `IS NOT DISTINCT FROM` sibling equality: even when `c0` and `c2`
are both `NULL` (so `notDistinct c0 c2` holds), both negated equalities evaluate to `none`
(UNKNOWN) and `dedupJoinIneqs` preserves `test` identically. -/
theorem inequality_null_notDistinct_exact :
    let p : Pred := .and (.notDistinct (.col 0) (.col 2))
      (.and (.neg (.eq (.col 0) (.col 3))) (.neg (.eq (.col 3) (.col 2))))
    test (dedupJoinIneqs p) [.null, 10, .null, 2] = false ∧
      test p [.null, 10, .null, 2] = false := by
  dsimp only
  constructor
  · rw [dedupJoinIneqs_test]
    decide
  · decide

/-- Difference from `scalar.normalize`: on `witnessOnPred`, `dedupJoinIneqs` eliminates the
swapped duplicate `¬(c3 = c2)` (reducing 3 conjuncts to 2 while keeping original conjuncts),
whereas `scalar.normalize` (`Pred.normalizeFilter`) substitutes `c2 → c0` and leaves all 3
conjuncts because it does not deduplicate swapped negated equalities. -/
theorem inequality_dedup_result :
    dedupJoinIneqs witnessOnPred = witnessExpectedPred ∧
      (dedupJoinIneqs witnessOnPred).conjuncts.length = 2 := by
  decide

#guard (Pred.normalizeFilter witnessOnPred).conjuncts.length == 3
#guard dedupJoinIneqs witnessOnPred != Pred.normalizeFilter witnessOnPred

/-! ## Direct Rule Metadata & Changed-Offer Verification -/

#guard InequalityTopicRule.id == "stream.eq-class-neq-dedup"
#guard InequalityTopicRule.phases == [.explore]
#guard InequalityTopicRule.priority == 45

private def hasChangedOffer (sources : Schemas) (db : DB) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let offers := InequalityTopicRule.offer p.val
  let rows := m.eval db
  return !offers.isEmpty && offers.all fun a =>
    a.output.dag != m &&
    a.output.dag.eval db == rows &&
    a.output.dag.validate sources == m.validate sources

private def hasNoOffer (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (InequalityTopicRule.offer p.val).isEmpty

-- Positive 1: primary witness produces exact expected deduplicated join ON predicate
#guard Id.run do
  let m : MultiRoot := ⟨InequalityWitness.graph, InequalityWitness.roots⟩
  let some p := CertifiedPlan.check InequalityWitness.sources m | return false
  let [alt] := InequalityTopicRule.offer p.val | return false
  let expected : Graph :=
    [ .join .inner witnessExpectedPred 0 1,
      .scan "l",
      .scan "r" ]
  return alt.output.dag != m &&
    alt.output.dag.graph == expected &&
    alt.output.dag.eval InequalityWitness.db == m.eval InequalityWitness.db &&
    alt.output.dag.validate InequalityWitness.sources == m.validate InequalityWitness.sources

-- Positive 2: transitive sibling equality chain (`c0 = c1 ∧ c1 = c2`) + duplicate neq
private def chainGraph : Graph :=
  [ .join .inner
      (.and (.eq (.col 0) (.col 1))
        (.and (.eq (.col 1) (.col 2))
          (.and (.neg (.eq (.col 0) (.col 3))) (.neg (.eq (.col 2) (.col 3)))))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasChangedOffer ineqSources ineqDb (.single chainGraph)

-- Positive 3: sibling equality appears AFTER first negated equality + swapped operands
private def lateEqGraph : Graph :=
  [ .join .inner
      (.and (.neg (.eq (.col 2) (.col 3)))
        (.and (.eq (.col 0) (.col 2)) (.neg (.eq (.col 3) (.col 0))))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasChangedOffer ineqSources ineqDb (.single lateEqGraph)

-- Positive 4: LEFT JOIN with NULLs and `IS NOT DISTINCT FROM` sibling equality
private def leftJoinNotDistinctGraph : Graph :=
  [ .join (.left 2)
      (.and (.notDistinct (.col 0) (.col 2))
        (.and (.neg (.eq (.col 0) (.col 3))) (.neg (.eq (.col 3) (.col 2))))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasChangedOffer ineqSources ineqDb (.single leftJoinNotDistinctGraph)

-- Positive 5: swapped operands without sibling equality (`¬(c0 = c2) ∧ ¬(c2 = c0)`)
private def swappedOnlyGraph : Graph :=
  [ .join .inner (.and (.neg (.eq (.col 0) (.col 2))) (.neg (.eq (.col 2) (.col 0)))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasChangedOffer ineqSources ineqDb (.single swappedOnlyGraph)

/-! ## Negative Controls -/

-- Negative control 1: distinct equivalence classes (`c0` and `c1` are NOT equated)
private def unrelatedNeqGraph : Graph :=
  [ .join .inner (.and (.neg (.eq (.col 0) (.col 2))) (.neg (.eq (.col 1) (.col 2)))) 0 1,
    .scan "l",
    .scan "r" ]

private def unrelatedNeqDroppedWrong : Graph :=
  [ .join .inner (.neg (.eq (.col 0) (.col 2))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasNoOffer ineqSources (.single unrelatedNeqGraph)
#guard eval (fun | "l" => [[1, 2]] | "r" => [[2, 9]] | _ => []) unrelatedNeqGraph !=
       eval (fun | "l" => [[1, 2]] | "r" => [[2, 9]] | _ => []) unrelatedNeqDroppedWrong

-- Negative control 2: equality buried inside an OR branch is NOT a sibling equality
private def orEqGraph : Graph :=
  [ .join .inner
      (.and (.or (.eq (.col 0) (.col 2)) (.eq (.col 0) (.col 1)))
        (.and (.neg (.eq (.col 0) (.col 3))) (.neg (.eq (.col 2) (.col 3))))) 0 1,
    .scan "l",
    .scan "r" ]

private def orEqDroppedWrong : Graph :=
  [ .join .inner
      (.and (.or (.eq (.col 0) (.col 2)) (.eq (.col 0) (.col 1)))
        (.neg (.eq (.col 0) (.col 3)))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasNoOffer ineqSources (.single orEqGraph)
#guard eval (fun | "l" => [[1, 1]] | "r" => [[2, 2]] | _ => []) orEqGraph !=
       eval (fun | "l" => [[1, 1]] | "r" => [[2, 2]] | _ => []) orEqDroppedWrong

-- Negative control 3 (NULL-sensitive): `¬(c0 = c3)` vs `¬(notDistinct c2 c3)` must NOT be merged
private def mixedNotDistinctGraph : Graph :=
  [ .join .inner
      (.and (.eq (.col 0) (.col 2))
        (.and (.neg (.notDistinct (.col 0) (.col 3))) (.neg (.eq (.col 2) (.col 3))))) 0 1,
    .scan "l",
    .scan "r" ]

private def mixedNotDistinctDroppedWrong : Graph :=
  [ .join .inner
      (.and (.eq (.col 0) (.col 2))
        (.neg (.notDistinct (.col 0) (.col 3)))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasNoOffer ineqSources (.single mixedNotDistinctGraph)
#guard eval ineqDb mixedNotDistinctGraph != eval ineqDb mixedNotDistinctDroppedWrong

-- Negative control 4: non-join node (`.filter`) must not be rewritten
private def filterNodeGraph : Graph :=
  [ .filter witnessOnPred 0,
    .values [.number, .number, .number, .number] [[1, 10, 1, 2]] ]

#guard hasNoOffer ineqSources (.single filterNodeGraph)

-- Negative control 5: non-conjunctive join ON predicate
#guard hasNoOffer ineqSources (.single [.join .inner (.eq (.col 0) (.col 2)) 0 1, .scan "l", .scan "r"])

-- Negative control 6: left-associated conjunction with no duplicate neqs (no spurious re-association)
private def leftAssocNoDupGraph : Graph :=
  [ .join .inner
      (.and (.and (.eq (.col 0) (.col 2)) (.neg (.eq (.col 0) (.col 3))))
        (.neg (.eq (.col 1) (.col 3)))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasNoOffer ineqSources (.single leftAssocNoDupGraph)

-- Negative control 7: negated equality with a literal operand (outside column-column scope)
private def litNeqGraph : Graph :=
  [ .join .inner
      (.and (.eq (.col 0) (.col 2))
        (.and (.neg (.eq (.col 0) (.lit (.num 5)))) (.neg (.eq (.col 2) (.lit (.num 5)))))) 0 1,
    .scan "l",
    .scan "r" ]

#guard hasNoOffer ineqSources (.single litNeqGraph)

end SummonDB.Tests.Integration
