import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# Coverage: `setop.merge`

Topic `setop.merge` is titled "merge adjacent set operations; pull common filters/projections
out of branches" (`SummonDB/Tests/Coverage/Rules.lean`, entry
`("setop.merge", "setop.factor-union", "Pull common projection above UNION ALL")`).

-- GAP: production has no three-input set operator at all (`DAG.Node.union` / `intersect` /
-- `minus` are binary), and no registered rule merges adjacent set operations into one. The
-- registered production rule in scope for this topic is `setop.factor-union`
-- (`factorUnionRule` in `SummonDB/Rules/SetOperation/Factor.lean`), which pulls a common
-- filter, projection or calc above a `UNION`/`UNION ALL`. This test therefore exercises only
-- that real rule; it makes no claim about n-ary set-operation merging, about branch-local
-- limits, or about `EXCEPT` non-commutativity.
-/

namespace SummonDB.Tests.Coverage.SetopMerge
open DAG Verification
open SummonDB.Tests (db double q)

/-- The only registered rule under test: `setop.factor-union`. -/
private def rules : List Rule := explorationRules.filter (·.id == "setop.factor-union")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- Shared fixture data: `items` keeps a NULL and a duplicate, `right` adds a fresh value. -/
private def fixture : DB := fun name =>
  if name == "items" then db "items" ++ [[.null], [4], [4]]
  else [[1], [4], [.null], [7]]

/-- A common projection on both branches of a `UNION`, over shared inputs and repeated roots. -/
private def projected (all : Bool) : MultiRoot :=
  ⟨[.union all 0 1, .project [double] 1, .project [double] 1, .scan "items", .scan "right"],
   [0, 3, 3, 0, 2]⟩

/-- The factored form produced by `factorUnionRule`. -/
private def factored (all : Bool) : MultiRoot :=
  ⟨[.project [double] 0, .union all 2 3, .values [] [], .project [double] 1,
    .scan "items", .scan "right"], [0, 4, 4, 0, 3]⟩

/-- A common filter on both branches. -/
private def filtered (all : Bool) : MultiRoot :=
  ⟨[.union all 0 1, .filter (.gt (.col 0) (.lit 0)) 1, .filter (.gt (.col 0) (.lit 0)) 1,
    .scan "items", .scan "right"], [0, 3, 3, 0, 2]⟩

private def filteredFactored (all : Bool) : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 0)) 0, .union all 2 3, .values [] [],
    .filter (.gt (.col 0) (.lit 0)) 1, .scan "items", .scan "right"], [0, 4, 4, 0, 3]⟩

/-- Near miss: the two branch projections differ, so nothing may be pulled up. -/
private def nearMissProject : MultiRoot :=
  ⟨[.union true 0 1, .project [double] 1, .project [.col 0] 1, .scan "items", .scan "right"],
   [0, 3, 3, 0, 2]⟩

/-- Near miss: the two branch filters differ. -/
private def nearMissFilter : MultiRoot :=
  ⟨[.union true 0 1, .filter (.gt (.col 0) (.lit 0)) 1, .filter (.gt (.col 0) (.lit 3)) 1,
    .scan "items", .scan "right"], [0, 3, 3, 0, 2]⟩

/-- Near miss: UNION DISTINCT is not factored for projections (deduplication order differs). -/
private def nearMissDistinct : MultiRoot := projected false

/-- Shared consumers: the same merged root is also an output root and feeds a further node. -/
private def sharedRoots : MultiRoot :=
  ⟨[.project [.col 0] 0, .union false 0 1, .project [double] 1, .project [double] 1,
    .scan "items", .scan "right"], [0, 0, 1, 1, 2]⟩

/-- Independent expected tables, written out by hand rather than derived from the rule. -/
private def itemsRows : Table := [[1], [4], [4], [5], [.null], [4], [4]]
private def rightRows : Table := [[1], [4], [.null], [7]]
private def projItems : Table := [[2], [8], [8], [10], [.null], [8], [8]]
private def projRight : Table := [[2], [8], [.null], [14]]

private def expectedProjected (all : Bool) : List Table :=
  let top := if all then projItems ++ projRight else (projItems ++ projRight).eraseDups
  [top, itemsRows, itemsRows, top, projRight]

private def expectedFiltered (all : Bool) : List Table :=
  let keep : Row → Bool := fun r => r != [.null] && r != [0]
  let left := itemsRows.filter keep
  let right := rightRows.filter keep
  let top := if all then left ++ right else (left ++ right).eraseDups
  [top, itemsRows, itemsRows, top, right]

private def expectedNearMissProject : List Table :=
  let top := projItems ++ rightRows
  [top, itemsRows, itemsRows, top, rightRows]

private def expectedNearMissFilter : List Table :=
  let gt0 : Row → Bool := fun r => match r.atCol 0 with | .scalar (.num v) => v > 0 | _ => false
  let gt3 : Row → Bool := fun r => match r.atCol 0 with | .scalar (.num v) => v > 3 | _ => false
  let left := itemsRows.filter gt0
  let right := rightRows.filter gt3
  let top := left ++ right
  [top, itemsRows, itemsRows, top, right]

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["setop.factor-union"] }

-- ============================================================================
-- 1. Registration: the audited rule ID exists in the real production registry.
-- ============================================================================

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.factor-union" ∈ standardRegistry.rules.map (·.id) := by decide

-- ============================================================================
-- 2. Soundness of the production expansion, per node, for every database.
-- ============================================================================

/-- The expansion's own per-node soundness obligation, unpacked from the structure field. -/
private theorem factorUnion_apply_sound (db : DB) (g : Graph) (n : Node) :
    (factorUnionRule.apply g n).result db g = n.exec db (read (tables db g)) :=
  factorUnionRule.sound db g n

theorem factorUnion_sound :
    (∀ (db : DB) (g : Graph) (n : Node),
        (factorUnionRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    (∀ (db : DB) (m : MultiRoot),
        (m.rebuild factorUnionRule none).eval db = m.eval db) := by
  refine ⟨factorUnion_apply_sound, ?_⟩
  intro db m
  exact MultiRoot.rebuild_correct factorUnionRule none db m

-- ============================================================================
-- 3. End-to-end optimizer contract at every root count/order.
-- ============================================================================

theorem optimizer_sound :
    "setop.factor-union" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (m : MultiRoot), (m.rebuild factorUnionRule none).eval db = m.eval db) ∧
    ∀ (m : MultiRoot) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request m strategy true)),
      db.Conforms (request m strategy true).sources →
      r.plan.validate (request m strategy true).sources =
          (request m strategy true).plan.validate (request m strategy true).sources ∧
      r.execute db backend = (request m strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, (factorUnion_sound).2, ?_⟩
  intro m strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

-- ============================================================================
-- 4. Independent regression: the exact expected plans and tables, by `decide`.
-- ============================================================================

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem regression :
    MultiRoot.step (factorUnionRule.toPass "setop.factor-union")
        (projected true) = factored true ∧
    MultiRoot.step (factorUnionRule.toPass "setop.factor-union")
        (filtered true) = filteredFactored true ∧
    (projected true).validate sources = some [[.number], [.number], [.number],
      [.number], [.number]] ∧
    (factored true).validate sources = some [[.number], [.number], [.number],
      [.number], [.number]] ∧
    (filtered true).eval fixture = expectedFiltered true ∧
    (filteredFactored true).eval fixture = expectedFiltered true ∧
    (nearMissFilter).eval fixture = expectedNearMissFilter ∧
    "setop.factor-union" ∈ standardRegistry.rules.map (·.id) ∧
    (nearMissProject).validate sources = some [[.number], [.number], [.number],
      [.number], [.number]] ∧
    (nearMissFilter).validate sources = some [[.number], [.number], [.number],
      [.number], [.number]] ∧
    (nearMissDistinct).validate sources = some [[.number], [.number], [.number],
      [.number], [.number]] ∧
    (sharedRoots).validate sources = some [[.number], [.number], [.number],
      [.number], [.number]] := by decide

-- ============================================================================
-- 5. `#guard`s: the real `Optimizer.optimize` selection, cost and evaluation.
-- ============================================================================

private def check (m : MultiRoot) (strategy : Strategy) (enabled : Bool)
    (plan : MultiRoot) (rows : List Table) : Bool := Id.run do
  let req := request m strategy enabled
  let some r := opt.optimize req | return false
  let shape := if enabled then r.plan == plan else r.plan == m
  let baseline := opt.objective m
  let costOK := if enabled && plan != m then r.cost <= baseline else r.cost == baseline
  return shape && costOK && r.execute fixture == rows &&
    r.plan.validate sources == m.validate sources

-- When root 2 pins the right branch, factoring does not reduce cost, so optimize keeps original.
#guard check (projected true) .exact true (projected true) (expectedProjected true)
#guard check (projected true) (.bounded 1) true (projected true) (expectedProjected true)
#guard check (projected true) (.hep 1) true (projected true) (expectedProjected true)
#guard check (projected true) .exact false (projected true) (expectedProjected true)

#guard check (filtered true) .exact true (filtered true) (expectedFiltered true)
#guard check (filtered true) (.bounded 1) true (filtered true) (expectedFiltered true)
#guard check (filtered true) (.hep 1) true (filtered true) (expectedFiltered true)
#guard check (filtered true) .exact false (filtered true) (expectedFiltered true)

-- Negative: UNION DISTINCT is not factored for projections; disabling is a no-op.
#guard check (projected false) .exact true (projected false) (expectedProjected false)
#guard check (projected false) .exact false (projected false) (expectedProjected false)

-- Negative near misses: differing branch projections/filters stay untouched.
#guard check nearMissProject .exact true nearMissProject expectedNearMissProject
#guard check nearMissFilter .exact true nearMissFilter expectedNearMissFilter
#guard check nearMissFilter .exact false nearMissFilter expectedNearMissFilter

-- Empty data: both branches empty, the factored plan still agrees with the original.
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request (projected true) .exact true) | return false
  let some off := opt.optimize (request (projected true) .exact false) | return false
  return r.plan == projected true && off.plan == projected true &&
    r.execute empty == [[], [], [], [], []] &&
    off.execute empty == [[], [], [], [], []] &&
    (projected true).eval empty == [[], [], [], [], []]

-- Shared consumers: a repeated root feeding another node keeps its ordering and count.
#guard Id.run do
  let some r := opt.optimize (request sharedRoots .exact false) | return false
  return r.plan == sharedRoots && (sharedRoots.roots.length == 5) &&
    r.plan.roots.length == 5

-- No change is ever offered for a graph without an eligible UNION node.
#guard Id.run do
  let m : MultiRoot := ⟨[.scan "items", .scan "right"], [0, 1, 0]⟩
  let some p := CertifiedPlan.check sources m | return false
  let some rule := standardRegistry.rules.find? (·.id == "setop.factor-union") | return false
  return (rule.offer p.val).isEmpty

-- The rule only accepts nodes that are a set-operation alternation.
#guard Id.run do
  let some rule := standardRegistry.rules.find? (·.id == "setop.factor-union") | return false
  return rule.accepts (.union true 0 1) && rule.accepts (.union false 0 1) &&
    !rule.accepts (.intersect true 0 1) && !rule.accepts (.minus true 0 1)

#guard (standardRegistry.schedule ["setop.factor-union"]).all (·.id != "setop.factor-union")

-- ============================================================================
-- 6. Local audit: topic, production declarations, independent regression.
-- ============================================================================

def evidence : Evidence :=
  ⟨"setop.merge", ``factorUnionRule, ``factorUnion_sound, ``Optimizer.optimize, ``regression,
   "Pull a common filter/projection/calc above a UNION or UNION ALL via setop.factor-union; \
binary set operations only, no n-ary merge, no branch-local limits and no EXCEPT reordering"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopMerge
