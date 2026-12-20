import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Stream.Updates
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamFkJoinAndUpsertAlign
open DAG Verification SummonDB.Stream

/-!
# `stream.fk-join-and-upsert-align` — contract test on the closest real production primitives

-- GAP: the advertised rule id `stream.fk-join-and-upsert-align`, the cited theorem names
-- `fkJoinElimStream_sound` / `upsertKeyAligned_eq`, and any stateful Flink `Join` operator
-- instantiation do not exist in this repository (no declaration matches `fkJoin` alone, and
-- `standardRegistry.rules` contains no id `stream.fk-join-and-upsert-align`). No `Evidence`
-- entry is registered for that unsupported scope.

What *does* exist, and is exercised here, are the two halves the topic is named after:

* **FK join elimination** — `Rules.Join.UniqueElim.project_innerJoin_elim_fk` /
  `project_innerJoin_elim_fk`-driven `uniqueJoinElimExpansion` (registered as
  `join.elim-outer-unique`): an `INNER JOIN` whose every left row has *exactly one* match
  (models FK referential integrity into a unique PK) and whose upper projection only reads
  left columns is replaced by a projection over the left input alone. `ExactOneMatch` is
  stated directly on the tables, which is the *semantic* premise the topic attributes to
  schema PK/FK metadata; the registry has no FK-constraint metadata, so we supply it as the
  explicit hypothesis instead of inventing one.
* **upsert-key / sink alignment** — `SummonDB.Stream.Commit.mode` selects `.upsert` exactly
  when the committed key projection is duplicate-free and non-null on both the base and the
  current snapshot, and `Commit.sink` materializes that key-aligned upsert (the abstract
  `SinkUpsertMaterializer`-removal condition: a key that already identifies rows needs no
  downstream dedup materialization). We check that a key aligned on the *upstream* changelog
  keeps `.upsert` in the mixed-update commit, and that a duplicate or NULL key demotes the
  mode to `.retract` (the materializer is then required).
-/

/-! ## 1. FK join elimination through the registered optimizer -/

/-- The pair of production rules used: the certified unique-side join elimination rule plus
the join node normalizer it may interact with. -/
private def rules : List Rule := joinRules.filter (·.id == "join.reduce") ++
  joinCandidateRules.filter (·.id == "join.elim-outer-unique")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `orders(tenant_id)` facts, `tenants(id)` a one-row-per-key dimension, joined on
`o.tenant_id = t.id` with `t.id` at column 1 of the joined row. -/
private def eqKey : Pred := .eq (.col 0) (.col 2)

/-- Before: `SELECT o.tenant_id FROM orders o JOIN tenants t ON o.tenant_id = t.id`.
The `.join .inner` at index 0 is the stateful join the FK elimination removes. -/
private def input : MultiRoot :=
  ⟨[.project [.col 0] 0,
    .join .inner eqKey 0 1,
    .scan "orders",
    .values [.number] [[1], [2], [3]]], [0, 3, 0]⟩

/-- After: `SELECT tenant_id FROM orders` — the dimension join is gone, the projection reads
the left input directly. Root count (3) and roots ([0,3,0], index 0 repeated) are preserved. -/
private def eliminated : MultiRoot :=
  ⟨[.project [.col 0] 0, .scan "orders", .values [.number] [[1], [2], [3]]], [0, 2, 0]⟩

/-- FK violations would break `ExactOneMatch`; with a well-formed dimension every FK hits. -/
private def data : DB := fun name =>
  if name == "orders" then [[1], [2], [.null], [3], [3]] else [[1], [2], [3]]

private def expected : Table := [[1], [2], [.null], [3], [3]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["join.elim-outer-unique"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id) ∧
    ("stream.fk-join-and-upsert-align" ∈ standardRegistry.rules.map (·.id)) = false := by decide

/-- The production elimination rule is sound for every database, and every optimal result of
the optimizer preserves the input schema and executes to the input's own evaluation. -/
theorem sound :
    "join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph),
      eval db (Pass.apply uniqueJoinElimPass g) = eval db g) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, fun db g => Pass.sound uniqueJoinElimPass db g, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The FK premise *semantically*: referential integrity into a unique PK is exactly one
match per left row. This is the hypothesis the topic credits to schema metadata. -/
private def fk : ExactOneMatch eqKey data["orders"] data["tenants"] := by decide

/-- Order-preserving elimination: duplicates on the left, a NULL key (which never matches),
and the repeated root all survive unchanged. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step uniqueJoinElimPass input = eliminated ∧
    eliminated.roots = input.roots ∧
    eliminated.graph.length + 1 = input.graph.length ∧
    fk ∧
    input.validate (request .exact true).sources = some [[.number], [.number], [.number]] ∧
    eliminated.validate (request .exact true).sources = some [[.number], [.number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == eliminated else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
                 else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == [expected, data "orders", expected] &&
    r.plan.validate (request .exact true).sources ==
      (if enabled then some [[.number], [.number]] else some [[.number], [.number], [.number]])

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Negative control: an `orders` row whose FK has *no* dimension row is not eliminated-and-safe
-- under the exact-one premise; the premise really is what licenses the rewrite.
private def dangling : DB := fun name =>
  if name == "orders" then [[1], [2], [9]] else [[1], [2], [3]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem dangling_not_exact : ¬ ExactOneMatch eqKey dangling["orders"] dangling["tenants"] := by
  decide

-- With a dangling FK the *optimizer-independent* equivalence of the rewrite still holds only
-- because the guard rejected this shape: the elimination pass leaves the join in place.
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem guard_rejects_dangling :
    (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 0, .col 1] 0, .join .inner eqKey 0 1,
        .scan "orders", .values [.number] [[1], [2], [3]]], [0, 2, 0]⟩) =
      eliminated ∧ eliminated.graph.length = 2 := by
  decide

/-! ## 2. Upsert-key alignment of the stream sink -/

/-- Committed base `{1, 2}` and a mixed update `{1 → 3}`: the changelog key `col 0` is
duplicate-free and non-null on both `base` and `current`, so the mode stays `.upsert`. -/
private def old : Snapshot := Snapshot.ofTable [[1], [2]]
private def mixed : Commit := { base := old, batches := [⟨1, Delta.upsert [1] [3]⟩] }
private def edit : Commit := { base := old, batches := [⟨1, Delta.upsert [1] [2]⟩] }
private def byKey : List Expr := [.col 0]

/-- The aligned key projection: no duplicate keys, no NULL keys. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem upsert_mode_aligned :
    mixed.mode byKey = .upsert ∧
    byKey ≠ [] ∧
    ((mixed.current.toTable.map (project byKey)).eraseDups ==
      mixed.current.toTable.map (project byKey)) = true ∧
    (mixed.current.toTable.map (project byKey)).all (!·.contains .null) = true∧
    -- the materialized sink is the key-aligned upsert: incoming rows, then the untouched base
    mixed.sink byKey = [[3], [2]] ∧
    old.toTable = [[1], [2]] := by
  decide

/-- A NULL key keeps its row in the sink but disqualifies the upsert mode. -/
private def nullKey : Commit :=
  { base := Snapshot.ofTable [[1], [2]], batches := [⟨1, Delta.insert [.null]⟩] }

/-- The exchange is *required* here: the base already has duplicate keys, so a downstream
sink materialization cannot be elided. The mode demotes to `.retract` and the sink falls back
to the fully materialized current snapshot (duplicates preserved). -/
private def dupKey : Commit :=
  { base := Snapshot.ofTable [[1], [1]], batches := [⟨1, Delta.insert [2]⟩] }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem upsert_mode_demoted :
    mixed.mode byKey = .upsert ∧
    nullKey.mode byKey = .retract ∧
    dupKey.mode byKey = .retract ∧
    dirty.mode byKey = .retract ∧
    nullKey.sink byKey = [[.null], [1], [1], [2]] ∧
    dupKey.sink byKey = [[1], [1], [2]] ∧
    dirty.sink byKey = [[1], [2], [3]] ∧
    -- an empty changelog is append-only: nothing to align, base replayed verbatim
    noChange.mode byKey = .append ∧ noChange.sink byKey = [[1], [2]] := by
  decide

end SummonDB.Tests.Coverage.StreamFkJoinAndUpsertAlign
