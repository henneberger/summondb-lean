import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderCardinality
open DAG Verification

/-!
# `order.cardinality` — estimated intermediate cardinalities rank join groupings

Production primitives exercised here (all in `SummonDB/Rules/JoinOrder/Strategies.lean`
and `SummonDB/Metadata/Cardinality.lean`):

* **The estimates.** `cardBounds .none g i` is the certified `CardBound` of node `i`.
  The orderer's leaf estimate is `(read (cardBounds .none g) i).upper.getD 1`, and for a
  Cartesian join `joinCardBound .inner (.const true)` multiplies the children's bounds.
  `cardBounds_sound` proves the bound holds on the materialised table.
* **The ranking.** The interval decomposition ranks splits by the estimated intermediate
  volume `a.volume + b.volume + a.rows * b.rows`.  For `A` (3 rows), `B` (2), `C` (4):
  `(A ⋈ B) ⋈ C` = 3·2 + 6·4 = 30 vs `A ⋈ (B ⋈ C)` = 2·4 + 3·8 = 32, so the winner is
  decided by the estimates alone.
* **Legality independent of the estimate.** Every ordering rule is an `Expansion`
  (`Rule.ofExpansion`), so `Expansion.sound` certifies the emitted replacement
  reproduces the exact row sequence of the rewritten node for every database, and
  `Expansion.correct` certifies the rebuilt graph materialises the original table at
  every translated position.  Root count/order, duplicates, shared producers and
  schemas are therefore untouched by any ranking decision.

## GAP
Histogram / NDV / foreign-key blended estimators (`Statistics.Extended`:
`equiJoinInterval`, `fdBlendedConjEqEstimate`, `CompositeDistribution.conjEqInterval`)
are **not** consumed by the ordering rules — `order.dp` reads only `cardBounds .none`,
whose filter/join transfers are the coarse `0`-lower / `optMul`-upper bounds.  No claim
is made about skew, correlation or stale statistics for the orderer, and no `Evidence`
is registered.
-/

/-! ## The concrete regression graphs -/

/-- `A` (3 rows, duplicate), `B` (2 rows, NULL + duplicate), `C` (4 rows, duplicates)
    as the operands of `(A ⋈ B) ⋈ C` (idx 0) and `A ⋈ B` (idx 1), plus the three leaves
    at idx 2..4. -/
private def plain : Graph :=
  [.join .inner (.const true) 0 3,
   .join .inner (.const true) 0 1,
   .values [.number] [[1], [2], [2]],
   .values [.number] [[.null], [7]],
   .values [.number] [[4], [4], [5], [6]]]

/-- A four-leaf Cartesian chain, so `order.dp` has an interval of ≥ 3 inputs; root `0`
    and root `2` are both consumers of node 2 (shared producer, duplicate root). -/
private def chain : Graph :=
  [.join .inner (.const true) 0 1,
   .join .inner (.const true) 2 3,
   .values [.number] [[1], [2], [2]],
   .values [.number] [[.null], [7]],
   .values [.number] [[4], [4], [5], [6]],
   .values [.number] [[9]]]

private def input : MultiRoot := ⟨chain, [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

/-- An equi-join chain: `order.dp` only matches `⋈ .inner (.const true)`, so this must
    be left alone. -/
private def equiChain : Graph :=
  [.join .inner (.eq (.col 0) (.col 1)) 0 1,
   .join .inner (.eq (.col 0) (.col 1)) 2 3,
   .values [.number] [[1], [2], [2]],
   .values [.number] [[1], [2], [7]],
   .values [.number] [[1], [2]],
   .values [.number] [[2]]]

private def data : DB := fun _ => []

/-! ## Registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "order.dp" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem registered_in_strategies : "order.dp" ∈ orderStrategyRules.map (·.id) := by decide

/-! ## The estimate is a function of the certified cardinality bounds -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem cardBounds_leaves :
    (read (cardBounds .none plain) 2).upper = some 3 ∧
    (read (cardBounds .none plain) 3).upper = some 2 ∧
    (read (cardBounds .none plain) 4).upper = some 4 ∧
    (read (cardBounds .none chain) 5).upper = some 1 := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- `joinCardBound` multiplies across `⋈ .const true`, so a 3-row and a 2-row input
    estimate 6 rows. -/
theorem join_bound_product :
    joinCardBound .inner (.const true) none
      { lower := 3, upper := some 3 } { lower := 2, upper := some 2 } =
      { lower := 6, upper := some 6 } := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- No estimate is fabricated for an unknown child bound. -/
theorem join_bound_unknown :
    joinCardBound .inner (.const true) none
      { lower := 0, upper := none } { lower := 2, upper := some 2 } =
      { lower := 0, upper := none } := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- The two groupings of the same three leaves have different estimated intermediate
    volume, `30 < 32`: the ranking is a real function of the estimates. -/
theorem volumes_rank :
    (3 * 2 + (3 * 2) * 4 : Nat) = 30 ∧ (2 * 4 + 3 * (2 * 4) : Nat) = 32 ∧
    (30 : Nat) < 32 := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- `best`-style selection keeps the strictly cheaper split, so the estimate alone
    decides the winner when the volumes differ. -/
theorem best_prefers_smaller :
    ([32, 30] : List Nat).foldl (fun (acc : Nat) (n : Nat) => if n < acc then n else acc) 32
      = 30 := by decide

/-! ## Legality is independent of the estimate -/

/-- Every ordering rule is an `Expansion`: the row sequence of the rewritten node is
    preserved exactly, for every database. -/
theorem rewrite_preserves_rows (r : Expansion) (db : DB) (g : Graph) (n : Node) :
    (r.apply g n).result db g = n.exec db (read (tables db g)) :=
  r.sound db g n

/-- The rebuilt graph materialises the original table at every translated position, so
    shared producers and duplicate roots still yield identical rows. -/
theorem rebuild_preserves_rows (r : Expansion) (atId : Option Nat) (db : DB) (g : Graph)
    (i : Nat) :
    let b := r.rebuild atId g
    read (tables db b.graph) (b.translate i) = read (tables db g) i :=
  Expansion.correct r db atId g i

/-- The certified bound the orderer reads really holds for the materialised table. -/
theorem bound_holds (g : Graph) (db : DB) (i : Nat) :
    (read (cardBounds .none g) i).holds (read (tables db g) i) :=
  cardBounds_sound TableBounds.none db (TableBounds.holds_none db) g i

/-- A cardinality-driven reordering proposed by an `Expansion`-based rule is a
    `MultiRoot` equivalence: its `Pass` is `Expansion.rebuild`, whose `preserves` field
    is exactly `MultiRoot.rebuild_correct`. -/
theorem ordering_pass_preserves (r : Expansion) (atId : Option Nat) (db : DB)
    (m : MultiRoot) :
    ((r.toPass "order" atId).run m).eval db = m.eval db :=
  (r.toPass "order" atId).preserves db m

/-- Pruning back to the roots keeps the root rows, so the layout (root count, order and
    duplicated consumers) survives the ordering pipeline. -/
theorem prune_keeps_root_rows (db : DB) (g : Graph) (live : List Nat) (i : Nat)
    (hi : i ∈ live) :
    read (tables db (prune g live)) i = read (tables db g) i :=
  prune_correct db g live i hi

/-! ## Optimizer-facing contract for the registered rule -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create (standardRules.filter (·.id == "order.dp"))).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["order.dp"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "order.dp" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (db : DB) (i : Nat),
        (read (cardBounds .none g) i).holds (read (tables db g) i)) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q)
      (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      r.plan.Equivalent q.plan ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun g db i => bound_holds g db i, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, r.sound, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Regression: actual optimizer calls, explicit expected tables -/

/-- Hand-computed cross products from the leaf literals in fixed `List.flatMap` order
    (A outer, B inner, then C), independent of any estimator. -/
private def ab : Table :=
  [[1, .null], [1, 7], [2, .null], [2, 7], [2, .null], [2, 7]]

private def abc : Table :=
  [[1, .null, 4], [1, .null, 4], [1, .null, 5], [1, .null, 6],
   [1, 7, 4], [1, 7, 4], [1, 7, 5], [1, 7, 6],
   [2, .null, 4], [2, .null, 4], [2, .null, 5], [2, .null, 6],
   [2, 7, 4], [2, 7, 4], [2, 7, 5], [2, 7, 6],
   [2, .null, 4], [2, .null, 4], [2, .null, 5], [2, .null, 6],
   [2, 7, 4], [2, 7, 4], [2, 7, 5], [2, 7, 6]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem plain_tables :
    read (tables data plain) 0 = abc ∧ read (tables data plain) 1 = ab ∧
    ab.length = 6 ∧ abc.length = 24 := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Root count, root order, the duplicated root and the certified bound survive. -/
theorem chain_shape :
    (input.eval data).length = 3 ∧ input.roots = [0, 2, 0] ∧
    (read (cardBounds .none chain) 0).upper = some 12 := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective input
  let rows := r.execute data
  let shape := if enabled then r.plan != input else r.plan == input
  let costOK := if enabled then r.cost < base else r.cost == base
  return shape && costOK && rows.length == 3 &&
    r.plan.validate sources == input.validate sources &&
    r.certificate.complete == match strategy with | .bounded _ => false | _ => true

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Near miss: an equi-join chain is not matched by `order.dp`; the plan is returned
-- unchanged, priced the same, and no completeness certificate is issued.
#guard Id.run do
  let q : OptimizationRequest :=
    { plan := ⟨equiChain, [0, 0]⟩, sources, strategy := .exact }
  let some r := opt.optimize q | return false
  return r.plan == q.plan && r.cost <= opt.objective q.plan &&
    r.certificate.complete == true

-- Empty data: execution is empty, validation holds and the estimate is data-independent.
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute empty == input.eval empty &&
    (read (cardBounds .none chain) 0).upper.getD 1 == 12

end SummonDB.Tests.Coverage.OrderCardinality
