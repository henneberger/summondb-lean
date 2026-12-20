import SummonDB.Verification.Scheduling
import SummonDB.Tests.Driver
import SummonDB
import SummonDB.Rules.Join.Reduce
import SummonDB.Rules.Join.CandidateRegistry
import SummonDB.Tests.Rules.Join.Wave09

namespace SummonDB.Tests.Rules.Join.Acceptance
open DAG

def pairSchema : Schema := [.number, .number]

def lhsRows : Table :=
  [[1, 10], [1, 10], [2, .null], [.null, 3], [.null, .null], [.null, .null]]

def rhsRows : Table :=
  [[1, 10], [1, 10], [.null, .null], [9, 9]]

def dupNullLeft : Node := .values pairSchema lhsRows
def dupNullRight : Node := .values pairSchema rhsRows
def emptyPairs : Node := .values pairSchema []

def db : DB
  | "lhs" => lhsRows
  | "rhs" => rhsRows
  | "empty" => []
  | _ => []

def dbEmptyRight : DB
  | "lhs" => lhsRows
  | _ => []

def sources : Schemas
  | "lhs" | "rhs" | "empty" => some pairSchema
  | _ => none

def opt : Optimizer where
  stats := Stats.collect db
  registry := fixtureRegistry [joinReduce] (by decide)

-- Positive graphs: inner, semi, and anti with constant false and unknown predicates.
def innerFalseGraph : Graph := [.join .inner (.const false) 0 1, dupNullLeft, dupNullRight]
def innerUnknownGraph : Graph := [.join .inner .unknown 0 1, dupNullLeft, dupNullRight]
def semiFalseGraph : Graph := [.join .semi (.const false) 0 1, dupNullLeft, dupNullRight]
def semiUnknownGraph : Graph := [.join .semi .unknown 0 1, dupNullLeft, dupNullRight]
def antiFalseGraph : Graph := [.join .anti (.const false) 0 1, dupNullLeft, dupNullRight]
def antiUnknownGraph : Graph := [.join .anti .unknown 0 1, dupNullLeft, dupNullRight]

def scanInnerFalse : Graph := [.join .inner (.const false) 0 1, .scan "lhs", .scan "rhs"]
def scanSemiUnknown : Graph := [.join .semi .unknown 0 1, .scan "lhs", .scan "rhs"]
def scanAntiFalse : Graph := [.join .anti (.const false) 0 1, .scan "lhs", .scan "rhs"]
def scanAntiUnknown : Graph := [.join .anti .unknown 0 1, .scan "lhs", .scan "rhs"]

-- Exact structural reductions on all 6 cases.
theorem innerFalseRegression :
    step joinReduce innerFalseGraph = [.values [] [], .values [] [], .values [] []] := by decide

theorem innerUnknownRegression :
    step joinReduce innerUnknownGraph = [.values [] [], .values [] [], .values [] []] := by decide

theorem semiFalseRegression :
    step joinReduce semiFalseGraph = [.values [] [], .values [] [], .values [] []] := by decide

theorem semiUnknownRegression :
    step joinReduce semiUnknownGraph = [.values [] [], .values [] [], .values [] []] := by decide

theorem antiFalseRegression :
    step joinReduce antiFalseGraph = [dupNullLeft, .values [] []] := by decide

theorem antiUnknownRegression :
    step joinReduce antiUnknownGraph = [dupNullLeft, .values [] []] := by decide

-- Semantic equivalence with duplicates, NULLs, and empty inputs.
#guard eval db innerFalseGraph == []
#guard eval db (step joinReduce innerFalseGraph) == eval db innerFalseGraph
#guard eval db innerUnknownGraph == []
#guard eval db (step joinReduce innerUnknownGraph) == eval db innerUnknownGraph
#guard eval db semiFalseGraph == []
#guard eval db (step joinReduce semiFalseGraph) == eval db semiFalseGraph
#guard eval db semiUnknownGraph == []
#guard eval db (step joinReduce semiUnknownGraph) == eval db semiUnknownGraph
#guard eval db antiFalseGraph == lhsRows
#guard eval db (step joinReduce antiFalseGraph) == lhsRows
#guard eval db antiUnknownGraph == lhsRows
#guard eval db (step joinReduce antiUnknownGraph) == lhsRows

-- Scan-backed inputs under both non-empty and empty right-hand tables.
#guard eval db (step joinReduce scanInnerFalse) == []
#guard eval dbEmptyRight (step joinReduce scanInnerFalse) == []
#guard eval db (step joinReduce scanSemiUnknown) == []
#guard eval dbEmptyRight (step joinReduce scanSemiUnknown) == []
#guard eval db (step joinReduce scanAntiFalse) == lhsRows
#guard eval dbEmptyRight (step joinReduce scanAntiFalse) == lhsRows
#guard eval db (step joinReduce scanAntiUnknown) == lhsRows
#guard eval dbEmptyRight (step joinReduce scanAntiUnknown) == lhsRows
#guard eval db (step joinReduce [.join .anti (.const false) 0 1, emptyPairs, dupNullRight]) == []
#guard eval db (step joinReduce [.join .anti .unknown 0 1, dupNullLeft, emptyPairs]) == lhsRows

-- Graph validity preservation.
#guard valid (step joinReduce innerFalseGraph)
#guard valid (step joinReduce innerUnknownGraph)
#guard valid (step joinReduce semiFalseGraph)
#guard valid (step joinReduce semiUnknownGraph)
#guard valid (step joinReduce antiFalseGraph)
#guard valid (step joinReduce antiUnknownGraph)

-- Shared operand: self-joins (i = j).
def selfInnerFalse : Graph := [.join .inner (.const false) 0 0, dupNullLeft]
def selfSemiUnknown : Graph := [.join .semi .unknown 0 0, dupNullLeft]
def selfAntiFalse : Graph := [.join .anti (.const false) 0 0, dupNullLeft]
def selfAntiUnknown : Graph := [.join .anti .unknown 0 0, .scan "lhs"]

theorem selfAntiFalseRegression :
    step joinReduce selfAntiFalse = [dupNullLeft] := by decide

#guard step joinReduce selfInnerFalse == [.values [] [], .values [] []]
#guard step joinReduce selfSemiUnknown == [.values [] [], .values [] []]
#guard step joinReduce selfAntiUnknown == [.scan "lhs"]
#guard eval db (step joinReduce selfInnerFalse) == []
#guard eval db (step joinReduce selfSemiUnknown) == []
#guard eval db (step joinReduce selfAntiFalse) == lhsRows
#guard eval db (step joinReduce selfAntiUnknown) == lhsRows
#guard validate sources (step joinReduce selfAntiUnknown) == some pairSchema

-- Shared operands with external consumers (DAG diamonds).
-- 1) Right operand of reduced anti-join is still consumed by outer union.
def sharedAntiRight : Graph :=
  [.union true 0 2, .join .anti (.const false) 0 1, dupNullLeft, dupNullRight]

theorem sharedAntiRightRegression :
    step joinReduce sharedAntiRight = [.union true 0 1, dupNullLeft, dupNullRight] := by decide

#guard eval db (step joinReduce sharedAntiRight) == lhsRows ++ rhsRows
#guard validate sources (step joinReduce sharedAntiRight) == some pairSchema

-- 2) Left operand of reduced anti-join is also consumed by outer union (duplicate doubling).
def sharedAntiLeft : Graph :=
  [.union true 0 1, .join .anti .unknown 0 1, .scan "lhs", .scan "rhs"]

theorem sharedAntiLeftRegression :
    step joinReduce sharedAntiLeft = [.union true 0 0, .scan "lhs", .values [] []] := by decide

#guard eval db (step joinReduce sharedAntiLeft) == lhsRows ++ lhsRows
#guard validate sources (step joinReduce sharedAntiLeft) == some pairSchema

-- 3) Join node itself referenced twice by an outer union.
def sharedAntiConsumer : Graph :=
  [.union true 0 0, .join .anti (.const false) 0 1, dupNullLeft, dupNullRight]

#guard step joinReduce sharedAntiConsumer == [.union true 0 0, dupNullLeft, .values [] []]
#guard eval db (step joinReduce sharedAntiConsumer) == lhsRows ++ lhsRows
#guard validate sources (step joinReduce sharedAntiConsumer) == some pairSchema

-- 4) Shared operand kept alive under reduced semi-join while unused right input is pruned.
def sharedSemiLiveLeft : Graph :=
  [.union true 0 1, .join .semi (.const false) 0 1, dupNullLeft, dupNullRight]

#guard step joinReduce sharedSemiLiveLeft ==
  [.union true 0 1, .values [] [], dupNullLeft, .values [] []]
#guard eval db (step joinReduce sharedSemiLiveLeft) == lhsRows

def sharedSemiUnderAnti : Graph :=
  [.join .anti (.const true) 1 0, .join .semi .unknown 0 1, dupNullLeft, dupNullRight]

#guard step joinReduce sharedSemiUnderAnti ==
  [.join .anti (.const true) 1 0, .values [] [], dupNullLeft, .values [] []]
#guard eval db (step joinReduce sharedSemiUnderAnti) == lhsRows

-- 5) Non-zero left operand offset (i = 1, j = 0) and order-sensitive outer consumer.
def swappedAnti : Graph := [.join .anti (.const false) 1 0, dupNullRight, dupNullLeft]
def swappedAntiUnion : Graph :=
  [.union true 0 1, .join .anti .unknown 1 0, dupNullRight, dupNullLeft]

theorem swappedAntiRegression :
    step joinReduce swappedAnti = [dupNullLeft] := by decide

theorem swappedAntiUnionRegression :
    step joinReduce swappedAntiUnion = [.union true 1 0, dupNullRight, dupNullLeft] := by decide

#guard eval db (step joinReduce swappedAnti) == lhsRows
#guard eval db (step joinReduce swappedAntiUnion) == lhsRows ++ rhsRows
#guard validate sources (step joinReduce swappedAntiUnion) == some pairSchema

-- Nested / chained join reductions in a single pass.
def chainedAnti : Graph :=
  [.join .anti (.const false) 0 2, .join .anti .unknown 0 1,
   .scan "lhs", .scan "rhs", .scan "empty"]

theorem chainedAntiRegression :
    step joinReduce chainedAnti = [.scan "lhs", .values [] [], .values [] []] := by decide

#guard eval db (step joinReduce chainedAnti) == lhsRows
#guard validate sources (step joinReduce chainedAnti) == some pairSchema

def chainedSemiIntoAnti : Graph :=
  [.join .anti (.const false) 0 1, .join .semi .unknown 0 1, .scan "lhs", .scan "rhs"]

#guard step joinReduce chainedSemiIntoAnti ==
  [.values [] [], .values [] [], .values [] []]
#guard eval db (step joinReduce chainedSemiIntoAnti) == []

-- Composition with existing `simplify` pass (without duplicating scalar folding or trivialRule).
def foldableAntiNullEq : Graph :=
  [.join .anti (.eq (.lit .null) (.lit 1)) 0 1, dupNullLeft, dupNullRight]
def foldableSemiAndFalse : Graph :=
  [.join .semi (.and (.const false) (.eq (.col 0) (.col 2))) 0 1, dupNullLeft, dupNullRight]
def foldableInnerNegTrue : Graph :=
  [.join .inner (.neg (.const true)) 0 1, dupNullLeft, dupNullRight]

#guard step joinReduce foldableAntiNullEq == foldableAntiNullEq
#guard hepGraph [simplify, joinReduce] foldableAntiNullEq 1 == [dupNullLeft, .values [] []]
#guard hepGraph [simplify, joinReduce] foldableSemiAndFalse 1 ==
  [.values [] [], .values [] [], .values [] []]
#guard hepGraph [simplify, joinReduce] foldableInnerNegTrue 1 ==
  [.values [] [], .values [] [], .values [] []]

-- Negative tests: do NOT duplicate `trivialRule` on `.filter`.
def filterFalseGraph : Graph := [.filter (.const false) 0, dupNullLeft]
def filterUnknownGraph : Graph := [.filter .unknown 0, dupNullLeft]
def filterTrueGraph : Graph := [.filter (.const true) 0, dupNullLeft]

theorem noTrivialDuplicationRegression :
    step joinReduce filterFalseGraph = filterFalseGraph := by decide

#guard step joinReduce filterUnknownGraph == filterUnknownGraph
#guard step joinReduce filterTrueGraph == filterTrueGraph

-- Negative tests: constant `true` predicates must NOT be reduced.
def innerTrueGraph : Graph := [.join .inner (.const true) 0 1, .scan "lhs", .scan "rhs"]
def semiTrueGraph : Graph := [.join .semi (.const true) 0 1, .scan "lhs", .scan "rhs"]
def antiTrueGraph : Graph := [.join .anti (.const true) 0 1, .scan "lhs", .scan "rhs"]

#guard step joinReduce innerTrueGraph == innerTrueGraph
#guard step joinReduce semiTrueGraph == semiTrueGraph
#guard step joinReduce antiTrueGraph == antiTrueGraph
-- Counterexamples showing semi/anti with `.const true` depend on right-side emptiness.
#guard eval db semiTrueGraph == lhsRows
#guard eval dbEmptyRight semiTrueGraph == []
#guard eval db antiTrueGraph == []
#guard eval dbEmptyRight antiTrueGraph == lhsRows

-- Negative tests: outer joins with `.const false` or `.unknown` must NOT be reduced.
def leftFalseGraph : Graph := [.join (.left 2) (.const false) 0 1, dupNullLeft, dupNullRight]
def leftUnknownGraph : Graph := [.join (.left 2) .unknown 0 1, dupNullLeft, dupNullRight]
def rightFalseGraph : Graph := [.join (.right 2) (.const false) 0 1, dupNullLeft, dupNullRight]
def rightUnknownGraph : Graph := [.join (.right 2) .unknown 0 1, dupNullLeft, dupNullRight]
def fullFalseGraph : Graph := [.join (.full 2 2) (.const false) 0 1, dupNullLeft, dupNullRight]
def fullUnknownGraph : Graph := [.join (.full 2 2) .unknown 0 1, dupNullLeft, dupNullRight]

#guard step joinReduce leftFalseGraph == leftFalseGraph
#guard step joinReduce leftUnknownGraph == leftUnknownGraph
#guard step joinReduce rightFalseGraph == rightFalseGraph
#guard step joinReduce rightUnknownGraph == rightUnknownGraph
#guard step joinReduce fullFalseGraph == fullFalseGraph
#guard step joinReduce fullUnknownGraph == fullUnknownGraph
-- Counterexamples confirming outer joins emit NULL-padded rows under false/unknown predicates.
#guard (eval db leftFalseGraph).length == lhsRows.length
#guard (eval db rightUnknownGraph).length == rhsRows.length
#guard (eval db fullFalseGraph).length == lhsRows.length + rhsRows.length

-- Negative tests: non-constant predicates stay untouched.
def eqPred : Pred := .eq (.col 0) (.col 2)
def innerEqGraph : Graph := [.join .inner eqPred 0 1, dupNullLeft, dupNullRight]
def semiEqGraph : Graph := [.join .semi eqPred 0 1, dupNullLeft, dupNullRight]
def antiEqGraph : Graph := [.join .anti eqPred 0 1, dupNullLeft, dupNullRight]

#guard step joinReduce innerEqGraph == innerEqGraph
#guard step joinReduce semiEqGraph == semiEqGraph
#guard step joinReduce antiEqGraph == antiEqGraph

-- Existing `filterIntoJoin` signature and behavior remain intact.
def filterOverInner : Graph :=
  [.filter (.gt (.col 0) (.lit 1)) 0, .join .inner eqPred 0 1, dupNullLeft, dupNullRight]
def filterOverSemi : Graph :=
  [.filter (.gt (.col 0) (.lit 1)) 0, .join .semi eqPred 0 1, dupNullLeft, dupNullRight]

#guard eval db (step pushDown filterOverInner) == eval db filterOverInner
#guard step pushDown filterOverSemi == filterOverSemi

-- Cost reduction and optimizer integration (raw step and certified optimization).
#guard opt.objective (.single (step joinReduce scanInnerFalse)) < opt.objective (.single scanInnerFalse)
#guard opt.objective (.single (step joinReduce scanSemiUnknown)) < opt.objective (.single scanSemiUnknown)
#guard opt.objective (.single (step joinReduce scanAntiFalse)) < opt.objective (.single scanAntiFalse)
#guard opt.objective (.single (step joinReduce scanAntiUnknown)) < opt.objective (.single scanAntiUnknown)
#guard step joinReduce scanInnerFalse == [.values [] [], .values [] [], .values [] []]
#guard step joinReduce scanSemiUnknown == [.values [] [], .values [] [], .values [] []]
#guard step joinReduce scanAntiFalse == [.scan "lhs", .values [] []]
#guard singletonPlan opt sources scanAntiFalse == some [.scan "lhs", .values [] []]
#guard singletonPlan opt sources scanAntiUnknown == some [.scan "lhs", .values [] []]
#guard singletonPlan opt sources sharedAntiRight == some [.union true 0 1, dupNullLeft, dupNullRight]
#guard singletonPlan opt sources sharedAntiLeft == some [.union true 0 0, .scan "lhs", .values [] []]
-- Checked search keeps non-empty schema intact for inner/semi since `.values [] []` has schema `[]`.
#guard singletonPlan opt sources scanInnerFalse == some scanInnerFalse
#guard singletonPlan opt sources scanSemiUnknown == some scanSemiUnknown

-- Axiom audit: verify all proof declarations depend only on standard Lean axioms.
run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name := [
    ``SummonDB.DAG.joinRows_inner_of_test_false,
    ``SummonDB.DAG.joinRows_semi_of_test_false,
    ``SummonDB.DAG.joinRows_anti_of_test_false,
    ``SummonDB.DAG.joinReduce_sound,
    ``SummonDB.DAG.step_joinReduce_sound,
    ``SummonDB.DAG.step_joinReduce_valid,
    ``SummonDB.DAG.joinReduceRule_filter
  ]
  for n in targets do
    let (_, s) := (Lean.CollectAxioms.collect n).run (← Lean.getEnv) {}
    for ax in s.axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} used by {n}"

-- Verify wave-09 candidate registry fragments compose with `joinRules` with unique non-empty IDs.
#guard (Registry.create (joinRules ++ joinCandidateRules ++ joinOrderCandidateRules)).isSome

end SummonDB.Tests.Rules.Join.Acceptance
