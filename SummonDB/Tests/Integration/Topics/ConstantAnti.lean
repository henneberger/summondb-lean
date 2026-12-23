import SummonDB.Rules.Stream.ConstantAnti
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def witnessGraph : Graph :=
  [ .join .anti (.const true) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

private def dbEmptyRhs : DB
  | "lhs" => [[1], [4], [4], [5]]
  | "rhs" => []
  | _ => []

private def dbNonEmptyRhs : DB
  | "lhs" => [[1], [4], [4], [5]]
  | "rhs" => [[9]]
  | _ => []

/-- Integration witness for `stream.const-anti-join-count`:
    constant-`TRUE` anti-join with certified-width LHS and non-literal changing RHS. -/
def ConstantAntiWitness : Witness :=
  { id := "stream.const-anti-join-count"
    graph := witnessGraph
    db := dbEmptyRhs }

/-! ## Soundness & Metadata Theorems -/

theorem constantAntiTopicRule_offer_sound {s : Schemas} (p : CertifiedPlan s)
    {a : Alternative p} (ha : a ∈ ConstantAntiTopicRule.offer p) :
    Refines (fun db => db.Conforms s) .bag a.output.dag p.dag ∧ a.output.dag.validate s = some p.schemas :=
  ⟨Rule.offer_preserves ha, a.validate_eq⟩

theorem constantAntiWitness_exact_all_db (db : DB) :
    DAG.eval db (constantAntiJoinCount.apply ConstantAntiWitness.graph) =
      DAG.eval db ConstantAntiWitness.graph :=
  constantAntiJoinCount_equivalent ConstantAntiWitness.graph db

theorem constantAntiWitness_eval_empty_rhs :
    DAG.eval dbEmptyRhs ConstantAntiWitness.graph = [[1], [4], [4], [5]] := by
  decide

theorem constantAntiWitness_eval_nonempty_rhs :
    DAG.eval dbNonEmptyRhs ConstantAntiWitness.graph = [] := by
  decide

#guard ConstantAntiTopicRule.id == "stream.const-anti-join-count"
#guard ConstantAntiTopicRule.family == "stream"
#guard ConstantAntiTopicRule.phases == [.explore]
#guard ConstantAntiTopicRule.priority == 45
#guard ConstantAntiWitness.id == ConstantAntiTopicRule.id

/-! ## Helpers -/

private def offersChangedBothRhs (g : Graph) (expected : Graph)
    (sources : Schemas := ConstantAntiWitness.sources) : Bool := Id.run do
  let m : MultiRoot := .single g
  let some p := CertifiedPlan.check sources m | return false
  let offers := ConstantAntiTopicRule.offer p.val
  let rowsEmpty := m.eval dbEmptyRhs
  let rowsNonEmpty := m.eval dbNonEmptyRhs
  return m.trim.prune == m &&
    offers.any fun a =>
      a.output.dag != m &&
      a.output.dag.graph == expected &&
      a.output.dag.eval dbEmptyRhs == rowsEmpty &&
      a.output.dag.eval dbNonEmptyRhs == rowsNonEmpty &&
      a.output.dag.validate sources == m.validate sources &&
      (ConstantAntiTopicRule.offer a.output).isEmpty

private def refuses (g : Graph)
    (sources : Schemas := ConstantAntiWitness.sources) : Bool := Id.run do
  let some p := CertifiedPlan.check sources (.single g) | return false
  return (ConstantAntiTopicRule.offer p.val).isEmpty

/-! ## Positive Controls (Changing Non-Literal RHS) -/

-- Positive 1: Primary witness (`join .anti (.const true)` -> global count + `col 1 = 0`)
#guard offersChangedBothRhs ConstantAntiWitness.graph
  [ .join .semi (.eq (.col 1) (.lit 0)) 1 0
  , .aggregate (globalGroup [.count]) 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

-- Positive 2: Constant-TRUE semi-join (`join .semi (.const true)` -> global count + `col 1 > 0`)
-- with filtered non-literal changing RHS
private def semiFilteredRhsGraph : Graph :=
  [ .join .semi (.const true) 0 1
  , .project [.col 0] 2
  , .filter (.gt (.col 0) (.lit 3)) 0
  , .scan "rhs"
  , .scan "lhs" ]

#guard DAG.eval dbEmptyRhs semiFilteredRhsGraph == []
#guard DAG.eval dbNonEmptyRhs semiFilteredRhsGraph == [[1], [4], [4], [5]]

#guard offersChangedBothRhs semiFilteredRhsGraph
  [ .join .semi (.gt (.col 1) (.lit 0)) 1 0
  , .aggregate (globalGroup [.count]) 1
  , .project [.col 0] 2
  , .filter (.gt (.col 0) (.lit 3)) 0
  , .scan "rhs"
  , .scan "lhs" ]

-- Positive 3: Correlated anti-join with positive fetch (`fetch = some 1`)
#guard offersChangedBothRhs
  [ .correlate .anti (.const true) (some 1) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]
  [ .join .semi (.eq (.col 1) (.lit 0)) 1 0
  , .aggregate (globalGroup [.count]) 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

-- Positive 4: Correlated semi-join with unbounded fetch (`fetch = none`)
#guard offersChangedBothRhs
  [ .correlate .semi (.const true) none 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]
  [ .join .semi (.gt (.col 1) (.lit 0)) 1 0
  , .aggregate (globalGroup [.count]) 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

-- Positive 5: Multi-column LHS (width 2 -> count column is `.col 2`)
#guard offersChangedBothRhs
  [ .join .anti (.const true) 0 1
  , .project [.col 0, .col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]
  [ .join .semi (.eq (.col 2) (.lit 0)) 1 0
  , .aggregate (globalGroup [.count]) 1
  , .project [.col 0, .col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

/-! ## Negative Controls -/

-- Negative 1: Literal empty RHS (`.values _ []`) must be refused
#guard refuses
  [ .join .anti (.const true) 0 1
  , .project [.col 0] 1
  , .values [.number] []
  , .scan "lhs" ]

-- Negative 2: Literal non-empty RHS (`.values _ [[1]]`) must be refused
#guard refuses
  [ .join .anti (.const true) 0 1
  , .project [.col 0] 1
  , .values [.number] [[1]]
  , .scan "lhs" ]

-- Negative 3: Provably empty non-literal RHS (`.filter (.const false)`) must be refused
-- (do not duplicate existing simple empty pruning)
#guard refuses
  [ .join .anti (.const true) 0 1
  , .project [.col 0] 2
  , .filter (.const false) 0
  , .scan "rhs"
  , .scan "lhs" ]

-- Negative 4: Unsatisfiable-predicate non-literal RHS (`x = 1 AND x = 2`) must be refused
#guard refuses
  [ .join .semi (.const true) 0 1
  , .project [.col 0] 2
  , .filter (.and (.eq (.col 0) (.lit 1)) (.eq (.col 0) (.lit 2))) 0
  , .scan "rhs"
  , .scan "lhs" ]

-- Negative 5: Provably empty LHS must be refused (do not duplicate existing empty pruning)
#guard refuses
  [ .join .anti (.const true) 0 2
  , .filter (.const false) 0
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

-- Negative 6: Provably non-empty RHS (already a global COUNT(*)) must be refused
#guard refuses
  [ .join .anti (.const true) 0 1
  , .project [.col 0] 2
  , .aggregate (globalGroup [.count]) 0
  , .scan "rhs"
  , .scan "lhs" ]

-- Negative 7: Non-constant predicate must be refused
#guard refuses
  [ .join .anti (.eq (.col 0) (.col 1)) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

#guard refuses
  [ .join .semi (.gt (.col 0) (.lit 2)) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

-- Negative 8: Constant FALSE predicate must be refused
#guard refuses
  [ .join .anti (.const false) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

-- Negative 9: Correlate with `fetch = some 0` must be refused
#guard refuses
  [ .correlate .anti (.const true) (some 0) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

#guard refuses
  [ .correlate .semi (.const true) (some 0) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

-- Negative 10: Inner / Left join with `.const true` must be refused
#guard refuses
  [ .join .inner (.const true) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

#guard refuses
  [ .join (.left 1) (.const true) 0 1
  , .project [.col 0] 1
  , .scan "rhs"
  , .scan "lhs" ]

-- Negative 11: Unknown LHS width (raw `.scan "lhs"`) must be refused
#guard refuses
  [ .join .anti (.const true) 0 1
  , .scan "lhs"
  , .scan "rhs" ]

/-! ## Compile-Time Axiom Hygiene Check -/

run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.DAG.countAnti
    , `SummonDB.DAG.constantAntiJoinCountRule
    , `SummonDB.DAG.constantAntiJoinCount_equivalent
    , `SummonDB.DAG.canLowerConstExistence_eq_none_of_literal_rhs
    , `SummonDB.DAG.canLowerConstExistence_eq_none_of_empty_rhs
    , `SummonDB.DAG.canLowerConstExistence_eq_none_of_nonempty_rhs
    , `SummonDB.DAG.canLowerConstExistence_eq_none_of_empty_lhs
    , `SummonDB.DAG.constantAntiJoinCountRule_refuses_fetch_zero
    , `SummonDB.DAG.ConstantAntiTopicRule ]
  for nm in targets do
    let axioms ← Lean.collectAxioms nm
    for ax in axioms do
      if !allowed.contains ax then
        throwError s!"Unexpected axiom {ax} in {nm}"

end SummonDB.Tests.Integration
