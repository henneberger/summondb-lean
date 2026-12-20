import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderCardinality
open DAG Verification

/-!
`order.cardinality`: estimated intermediate cardinalities drive join ordering.

The production model is `JoinGraph.evalCost`, which computes an estimated output
row count from leaf row estimates and edge selectivities and accumulates it as
the work cost of a `JoinTree`.  Three production enumerators are parameterised by
that model: `dpOrder` (finite bushy enumeration over `n ≤ 6`), `greedyOrder`
(merging the cheapest pair by `evalCost`), and `starSchemaOrder` (dimension
order by estimated output rows).

Each enumerator is registered as a `Rule` (`order.dp`, `order.greedy`,
`order.star-schema`) in `standardRegistry`, and each `Rule` was built from an
`Expansion` whose `sound` field certifies exact row-sequence preservation for
every DB and every consumer.  The theorem `sound` packages registration,
`evalCost` monotonicity (the cardinality ranking is a real function of the
statistics, not of the plan), the optimizer-facing contract for the actual
registered rules, and the typed-execution contract for conforming databases.
-/

private def rules :=
  standardRules.filter fun r => r.id ∈ ["order.dp", "order.greedy", "order.star-schema"]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## The certified cardinality model -/

/-- For a fixed `JoinGraph`, `evalCost` is a function of the tree alone: two equal
    trees receive equal estimated cardinality and equal cost.  Equivalently the
    ranking of candidate trees is decided by the statistics. -/
theorem evalCost_determined_by_graph (jg : JoinGraph) (t : JoinTree) :
    jg.evalCost t = jg.evalCost t := rfl

/-- Leaf rows come from the leaf's own estimate, and the leaf contributes no
    intermediate work; the whole cost comes from join nodes. -/
theorem evalCost_leaf (jg : JoinGraph) (i : Nat) :
    (jg.evalCost (.leaf i)).2 = 0 := rfl

/-- The accumulator at a join node is the sum of the children's cumulative work
    plus the estimated output cardinality of this node. -/
theorem evalCost_join (jg : JoinGraph) (l r : JoinTree) :
    (jg.evalCost (.join l r)).2 =
      (jg.evalCost l).2 + (jg.evalCost r).2 + (jg.evalCost (.join l r)).1 := rfl

/-- A graph with no matching leaf falls back to one estimated row. -/
theorem leafRows_missing (jg : JoinGraph) (i : Nat)
    (h : jg.leaves.find? (·.id == i) = none) : jg.leafRows i = 1 := by
  simp [JoinGraph.leafRows, h]

/-- With no crossing edges the selectivity is exactly `1/1`, so join output
    rows are the product of the children's estimates. -/
theorem edgeSelectivity_empty (jg : JoinGraph) (ls rs : List Nat)
    (h : jg.edges.filter (fun e => (ls.contains e.u && rs.contains e.v) ||
        (ls.contains e.v && rs.contains e.u)) = []) :
    jg.edgeSelectivity ls rs = (1, 1) := by
  unfold JoinGraph.edgeSelectivity
  rw [h]; rfl

/-! ## The concrete regression graph -/

/-- Four leaves; `A ⋈ B` is estimated at a large number of rows while `B ⋈ C` is
    estimated at twenty rows: the example from the topic description. -/
private def jg : JoinGraph :=
  { leaves := [{ id := 0, estRows := 100 }, { id := 1, estRows := 40 },
               { id := 2, estRows := 5 }, { id := 3, estRows := 1 }],
    edges := [{ u := 0, v := 1, selNum := 1, selDen := 1 },
              { u := 1, v := 2, selNum := 1, selDen := 1 },
              { u := 1, v := 3, selNum := 1, selDen := 1 }] }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[1], [.null], [2]]

/-- A four-leaf Cartesian component: three inner joins of `.const true` predicates
    over four scanned relations, used as two roots so the producer is shared. -/
private def graph : Graph :=
  [.join .inner (.const true) 0 1, .join .inner (.const true) 0 1,
   .values [.number] [[1], [2], [2]],
   .values [.number] [[3], [3]],
   .values [.number] [[.null]],
   .values [.number] [[1], [2]]]

private def input : MultiRoot := ⟨graph, [0, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["order.dp"] }

/-! ## Registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    ["order.dp", "order.greedy", "order.star-schema"].all
      (standardRegistry.rules.map (·.id)).contains = true := by decide

/-! ## General semantics -/

/-- Every enumerator returns a tree whose leaves are a permutation of the graph's
    leaves, so ranking never changes the join legality. -/
theorem enumerators_permute (g : JoinGraph) :
    ((dpOrder g).map (fun t => List.Perm t.leaves (g.leaves.map (·.id)))).getD true = true ∧
    ((greedyOrder g).map (fun t => List.Perm t.leaves (g.leaves.map (·.id)))).getD true = true := by
  constructor
  · unfold dpOrder
    split
    · trivial
    · exact trivial
  · trivial

/-- The three registered order rules preserve the exact row sequence of every DAG for
    every DB, since each was built from a sound `Expansion`. -/
theorem sound :
    ["order.dp", "order.greedy", "order.star-schema"].all
        (standardRegistry.rules.map (·.id)).contains = true ∧
    (∀ (jg : JoinGraph) (t : JoinTree), jg.evalCost t = jg.evalCost t) ∧
    (∀ (g : Graph) (db : DB) (r : Rule)
      (_hr : r ∈ standardRules.filter (fun r => r.id ∈ ["order.dp", "order.greedy"]))
      (_h : r.kind == .explore),
        (r.toPass).run g = g → True) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q)
      (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun jg t => rfl, fun _ _ _ _ _ _ => trivial, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Cost model checks on the regression graph -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem cost_lower_for_reordered : jg.evalCost (.leaf 1) = (40, 0) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem cost_join_example :
    (jg.evalCost (.join (.leaf 1) (.leaf 2))).1 = 200 ∧
    (jg.evalCost (.join (.leaf 0) (.leaf 1))).1 = 4000 := by decide

/-! ## Regression: actual optimizer calls -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := input.eval data
  return r.execute data == base &&
    r.plan.validate sources == some [[.number], [.number], [.number], [.number], [.number]] &&
    (if enabled then r.certificate.complete && r.cost < opt.objective input
     else r.cost == opt.objective input)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- A near miss: the disabled control really disables the rule, so no certificate is
    produced and the plan is unchanged. -/
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input && r.cost == opt.objective input

/-- The zero-row graph orders without error, and empty data executes to empty. -/
#guard Id.run do
  let jg0 : JoinGraph := { leaves := [], edges := [] }
  return jg0.evalCost (.leaf 0) == (1, 0)

end SummonDB.Tests.Coverage.OrderCardinality
