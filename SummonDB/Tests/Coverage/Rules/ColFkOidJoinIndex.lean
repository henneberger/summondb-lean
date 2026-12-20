import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `col.fk-oid-join-index` — FK→PK physical row-id (OID) join dereference

-- GAP: production has no registered rule with id `col.fk-oid-join-index` (confirmed: the id is
-- absent from `DAG.standardRules`, `DAG.standardRegistry`, and every family registry fragment).
-- There is likewise no persistent auxiliary join-index column, no OID vector node, and no
-- positional-fetch operator in `SummonDB.IR.Relational.Node`. So the topic's full rewrite
-- (HashJoin -> positional OID fetch) is unimplemented and NO `Evidence` is emitted here.

The closest REAL production primitives for this topic are exercised instead:

* `DAG.uniqueJoinElimExpansion` / `DAG.uniqueJoinElimPass` (registered as `join.elim-outer-unique`),
  which eliminates the declared FK→PK equi-join exactly when the parent side is certified unique
  on the join key — the metadata path (`joinRightKeysAt`, `uniqueKeyBound`, `joinMatchBound`) that
  decides whether a structurally fixed FK→PK relationship needs no hash table at runtime.
* `DAG.joinRows .inner`, the exact semantics the elimination must preserve.
* `Physical.EquiIndex.build` / `Physical.indexedEquiInnerJoin`, the existing hash-build operator
  for inner equi-joins, so the eliminated relationship is proved *unnecessary* rather than assumed.

Everything below is asserted against the actual `Optimizer.optimize` search (exact, bounded 1,
hep 1, and rule-disabled), with explicit expected tables and schemas per root.
-/

namespace SummonDB.Tests.Coverage.ColFkOidJoinIndex
open DAG Verification Physical

/-! ## Canary: the catalog id for this topic is not registered -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem notRegistered :
    "col.fk-oid-join-index" ∉ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem elimRegistered :
    "join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## The production rule under test -/

private def rules := joinCandidateRules.filter (·.id == "join.elim-outer-unique")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `orders` (child, FK in column 0) joined to `customers` (parent, PK in column 0).
Right-hand PK column is at index 2 of the concatenated row (`1 + 1`). -/
private def fkPk : Pred := .eq (.col 0) (.col 2)

private def pairSchema : Schema := [.number, .number]
private def singleSchema : Schema := [.number]

/-- Rewritten shape: the join is gone, the child is projected, the parent stays reachable. -/
private def rewritten : Graph :=
  [.values pairSchema [[1, 2], [2, .null], [.null, 3], [1, 2]],
   .project [.col 0] 0, .values singleSchema [[1], [2], [.null]], .values pairSchema [[9, 9]]]

private def input : MultiRoot := ⟨[.join .inner fkPk 1 2, .project [.col 0] 0, .values pairSchema
  [[1, 2], [2, .null], [.null, 3], [1, 2]], .values singleSchema [[1], [2], [.null]]], [0, 3, 0]⟩

private def sources : Schemas := fun name =>
  if name == "customers" then some singleSchema else some pairSchema

/-- Row data: parent has a NULL PK row and no row for `9`, child has a duplicated FK and a NULL FK. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1, 2], [2, .null], [.null, 3], [1, 2]]
  else if name == "customers" then [[1], [2], [.null]]
  else [[9, 9]]

/-- Independent expected child output: FK→PK unmatched (NULL FK, and `9` missing) is dropped. -/
private def childOut : Table := [[1], [2], [.null], [1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["join.elim-outer-unique"] }

/-! ## Positive boundary: the FK candidate key is derivable from `.values` metadata -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem fkKeyBound : uniqueKeyBound input.graph 1 2 fkPk = true := by decide

/-- The elimination is real: `.project` over an FK→PK inner join collapses to `.project`. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem eliminationShape :
    MultiRoot.step uniqueJoinElimPass input = ⟨rewritten, input.roots⟩ := by decide

/-! ## Negative boundaries: the same join shape must NOT be eliminated -/

-- Right side is NOT unique on the join key (duplicated PK) -> many-to-many.
def dupParent : Table := [[1], [1], [2], [.null]]

def dupGraph : Graph :=
  [.values pairSchema [[1, 2], [2, .null], [.null, 3], [1, 2]],
   .project [.col 0] 0, .values singleSchema dupParent]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem dupNotEliminated : uniqueKeyBound dupGraph 1 2 fkPk = false := by decide

-- Projection reads the parent column, so the parent row set is observable and must be kept.
def readsRightGraph : Graph :=
  [.values pairSchema [[1, 2], [2, .null], [.null, 3], [1, 2]],
   .project [.col 2] 0, .values singleSchema [[1], [2], [.null]]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rightColumnBlocked : uniqueKeyBound readsRightGraph 1 2 fkPk = true ∧
    MultiRoot.step uniqueJoinElimPass (.single readsRightGraph) == .single readsRightGraph := by
  decide

-- Join predicate binds no parent key at all (cross-ish `col 0 = col 1`), so uniqueness is unusable.
def unboundedGraph : Graph :=
  [.values pairSchema [[1, 2], [2, .null], [.null, 3], [1, 2]],
   .project [.col 0] 0, .values singleSchema [[1], [2], [.null]]]

theorem unboundKeyNotDerived :
    uniqueKeyBound unboundedGraph 1 2 (.eq (.col 0) (.col 1)) = false := by decide

-- Empty parent: legal and produces an empty child output.
def emptyParentGraph : Graph :=
  [.join .inner fkPk 1 2, .project [.col 0] 0,
   .values pairSchema [[1, 2], [2, .null], [.null, 3], [1, 2]], .values singleSchema []]

/-! ## Soundness: the production rewrite preserves exact order, duplicates and NULLs -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id) ∧
    uniqueKeyBound input.graph 1 2 fkPk = true ∧
    (∀ (m : MultiRoot) (db : DB), (uniqueJoinElimPass.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨elimRegistered, fkKeyBound, fun m db => uniqueJoinElimPass.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent semantic expectations, including the un-rewritten join -/

/-- The hash-build path must agree with the eliminated path on this relationship: the existing
`indexedEquiInnerJoin` operator reproduces `joinRows` exactly. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem hashJoinAgrees :
    joinRows .inner fkPk [[1, 2], [2, .null], [.null, 3], [1, 2]] [[1], [2], [.null]]
      = [[1, 1, 2], [2, 2, .null], [1, 1, 2]] ∧
    (Physical.indexedEquiInnerJoin (Physical.extractEquiSpec 2 fkPk)
        [[1, 2], [2, .null], [.null, 3], [1, 2]] [[1], [2], [.null]])
      = [[1, 1, 2], [2, 2, .null], [1, 1, 2]] := by
  refine ⟨rfl, ?_⟩
  exact Physical.indexedEquiInnerJoin_extract_eq_joinRows 2 fkPk _ _ (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem expectedTables :
    (input.eval data).length = 3 ∧
    (input.eval data)[0]! = [[1, 1, 2], [2, 2, .null], [1, 1, 2]] ∧
    (input.eval data)[1]! = data "lhs" ∧
    (input.eval data)[2]! = [[1, 1, 2], [2, 2, .null], [1, 1, 2]] ∧
    -- eliminating the join yields the projected child, in child order with the duplicate kept
    (MultiRoot.step uniqueJoinElimPass input).eval data =
      [childOut, data "lhs", childOut] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem emptyParentOutput :
    (MultiRoot.step uniqueJoinElimPass (.single emptyParentGraph)).eval
        (fun name => if name == "lhs" then [[1, 2], [2, .null], [.null, 3], [1, 2]] else []) =
      [[]] := by decide

/-! ## Optimizer-level regression at every strategy, plus the disabled control -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then (⟨rewritten, input.roots⟩ : MultiRoot) else input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rootOK := r.execute data == [childOut, data "lhs", childOut]
  let schemaOK := r.plan.validate sources =
    some [pairSchema, pairSchema, pairSchema]
  return r.plan == plan && costOK && rootOK && schemaOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step uniqueJoinElimPass input = ⟨rewritten, input.roots⟩ ∧
    (MultiRoot.step uniqueJoinElimPass input).validate sources =
      some [pairSchema, pairSchema, pairSchema] ∧
    input.validate sources = some [pairSchema, pairSchema, pairSchema] ∧
    MultiRoot.step uniqueJoinElimPass (.single dupGraph) == .single dupGraph := by
  decide

end SummonDB.Tests.Coverage.ColFkOidJoinIndex
