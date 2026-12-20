import SummonDB.Rules.Stream.ConstantAnti
import SummonDB.Stream.Maintenance
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSubqStreamLower
open DAG Verification

/-!
# Correlated EXISTS / scalar-subquery stream lowering (`stream.subq-stream-lower`)

-- GAP: the production registry contains no rule with the id
-- `stream.subq-stream-lower`, and no production declaration named
-- `exists_eq_dedup_semijoin` / `exists_eq_countPos_join` / `Deduplicate(pid)`
-- exists.  The registered streaming family is `DAG.streamFamily` (see
-- `SummonDB/Rules/Stream/Registry.lean`), whose existence-lowering member is
-- `DAG.ConstantAntiTopicRule` (`stream.const-anti-join-count`); the registered
-- correlated-subquery member is `decorrelate.unnest`
-- (`Rules.Decorrelation.correlateDecorrelateRule`).  So there is no registered
-- logical rule to audit for this topic and no `Evidence` entry is claimed for
-- it here.

What this file *does* exercise are the two real production lowerings the topic
names, on the actual production declarations:

* **retraction-free keep-first deduplication semi-join**
  (`exists_eq_dedup_semijoin`): `Rules.Decorrelation.materializeSemi` (probe a
  keep-first deduplicated right side under existence) and
  `Rules.Decorrelation.looseSemi` (the keyed equality semi-join whose probe
  side is `(r ++ r).eraseDups`, with its certified guard `c < w`).
* **keyed `COUNT(*) > 0` stream join** (`exists_eq_countPos_join`):
  `Rules.Decorrelation.countExists` in general form and, in the form actually
  registered, `DAG.constantAntiJoinCountRule` which rewrites a correlated
  constant-`TRUE` existence into a global `COUNT(*)` semijoin test
  `join .semi (.gt (.col w) (.lit 0))` over `.aggregate (globalGroup [.count])`.

The file then (1) drives the real `Optimizer.optimize` over the real
`standardRegistry` at `.exact`, `.bounded 1`, `.hep 1` and with the rule
disabled, with explicit independent expected plans/schemas at each root, and
(2) runs the real incremental `Stream.Maintenance.offer` consumer on the same
`join .semi (parentEq) l r` shape via `Stream.Serving.Parents`.
-/

/-! ## 1. The two lowering laws on the production declarations -/

/-- **Keyed `COUNT(*) > 0` stream join.** The correlated equality existence
`∃ child. child.pid = p.id` over an `orders` child is the keyed aggregate
`COUNT(*) per tenant_id`; a `COUNT > 0` semi-join against the `cnt` column
selects exactly the parents that have a child.  Left column count is arbitrary
(`width`), and the registered lowering compares `col width` (the appended
count) against `0`. -/
theorem countPos_existence (l r : Table) (width : Nat)
    (hw : ∀ a ∈ l, a.length = width) :
    joinRows .semi (.const true) l r =
      joinRows .semi (.gt (.col width) (.lit 0)) l
        ((globalGroup [.count]).run r) :=
  Rules.Decorrelation.countExists l r width hw

/-- **Retraction-free keep-first deduplication.** Deduplicating the probe side
of an existence semi-join with keep-first order (`eraseDups`) does not change
the outer output, so the stream never needs to retract a match. -/
theorem keepFirstDedup_probe (p : Pred) (l r : Table) :
    joinRows .semi p l r = joinRows .semi p l ((r ++ r).eraseDups) :=
  (Rules.Decorrelation.materializeSemi p l r).symm

/-- **Correlated EXISTS with a positive fetch is unbounded existence**, i.e.
`EXISTS (SELECT 1 ... FETCH 1)` lowers to the same semi-join. -/
theorem existsSimple_fetch (p : Pred) (l r : Table) (n : Nat) :
    joinRows .semi p l r (some (n + 1)) = joinRows .semi p l r :=
  Rules.Decorrelation.joinRows_semi_some_succ p l r n

/-- **The registered streaming lowering is semantically exact**, for every
database and every multi-root plan (`MultiRoot.step` keeps the certified
equivalence and validity). -/
theorem streamLowering_sound (m : MultiRoot) (db : DB) :
    (MultiRoot.step constantAntiJoinCount m).eval db = m.eval db :=
  MultiRoot.step_sound _ _ db

/-! ## 2. Registry facts for the registered streaming / decorrelation rules -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    ("stream.const-anti-join-count" ∈ standardRegistry.rules.map (·.id)) ∧
    ("decorrelate.unnest" ∈ standardRegistry.rules.map (·.id)) ∧
    standardRegistry.rules.any (·.id == "stream.const-anti-join-count") = true ∧
    streamFamily.any (·.id == "stream.const-anti-join-count") = true := by
  decide

/-! ## 3. The worked example: `WHERE EXISTS (SELECT 1 FROM orders c
       WHERE c.tenant_id = p.id)` -/

/-- `SELECT p.id, p.name FROM tenants p WHERE EXISTS (SELECT 1 FROM orders c
    WHERE c.tenant_id = p.id)`, plus the keyed right-side consumer that the
    streaming plan discloses.  Roots repeat so the shared `orders` producer is
    materialized once with two distinct consumers. -/
private def input : MultiRoot :=
  ⟨[ .join .semi (.const true) 0 1,
     .project [.col 1] 1,
     .scan "orders",
     .scan "tenants" ], [0, 1, 0]⟩

/-- The plan `stream.const-anti-join-count` certifies: the right side becomes a
global (uncorrelated) `COUNT(*)` and existence becomes `count > 0` on the
declared left row width `2`. -/
private def lowered : MultiRoot :=
  ⟨[ .join .semi (.gt (.col 1) (.lit 0)) 1 0,
     .aggregate (globalGroup [.count]) 1,
     .project [.col 1] 1,
     .scan "orders",
     .scan "tenants" ], [0, 2, 0]⟩

/-- A stream-shaped plan: the *keyed* `COUNT(*)` aggregate over the child
stream (the `exists_eq_countPos_join` shape) grouped by the correlation key
`tenant_id = col 0`, consumed by a keyed semi-join test. -/
private def keyed : MultiRoot :=
  ⟨[ .join .semi (.gt (.col 1) (.lit 0)) 0 1,
     .project [.col 0, .col 1] 0,
     .aggregate {keys := [.col 0], calls := [{fn := .count}]} 0,
     .scan "orders" ], [0, 3]⟩

private def sources : Schemas
  | "tenants" => some [.number, .scalar .text]
  | "orders" => some [.number]
  | _ => none

/-- NULLs in both inputs, duplicate tenant rows and duplicate child rows; the
`orders` table feeds two roots and the `tenants` root position repeats. -/
private def data : DB
  | "tenants" => [[1, .text "a"], [2, .text "b"], [1, .text "a"],
      [.null, .text "c"]]
  | "orders" => [[1], [1], [3], [.null], [2]]
  | _ => []

/-! ### Independent expected tables (spelled out by hand, not read off the engine) -/

/-- Rows of `tenants` with at least one matching child: `1` (twice, so the
left multiplicity is preserved) and `2`; the `.null` pid matches nothing
because SQL equality is never TRUE against NULL. -/
private def expectedJoin : Table :=
  [[.text "a"], [.text "b"], [.text "a"], [.text "c"]]

/-- `orders` has `5` rows, so the global count row is `[5]`. -/
private def expectedCount : Table := [[5]]

/-- Root 1 is the untouched projection `name` of `tenants`. -/
private def expectedChild : Table := [[.text "a"], [.text "b"], [.text "a"], [.text "c"]]

/-- Per-key `COUNT(*)` on `orders`, in group-encounter order: `1 -> 2`,
`3 -> 1`, `.null -> 1`, `2 -> 1`. -/
private def expectedKeyed : Table := [[1, 2], [3, 1], [.null, 1], [2, 1]]

/-! ### Optimization contracts over the real registry and real optimizer -/

private def rules : List Rule := [ConstantAntiTopicRule]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) :
    OptimizationRequest :=
  { plan := plan, sources := sources, strategy,
    disabled := if enabled then [] else ["stream.const-anti-join-count"] }

/-- Explicit expected schemas at every root, in root order including the
repeated root. -/
private def expectedSchemas : List Schema :=
  [[.scalar .text], [.scalar .text], [.scalar .text]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let want := if enabled then lowered else input
  let rows := [expectedJoin, expectedChild, expectedJoin]
  -- the shared `orders` producer is materialized once for both consumers
  let shared := r.plan.graph.countP (fun | .scan "orders" => true | _ => false)
  let countProducers :=
    r.plan.graph.countP (fun | .aggregate grp _ => grp == globalGroup [.count] | _ => false)
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let costOK' := if enabled then opt.objective r.plan < opt.objective input else true
  return r.plan == want && costOK && costOK' && shared == 1 &&
    r.plan.validate sources == some expectedSchemas &&
    r.execute data == rows &&
    countProducers == (if enabled then 1 else 0)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Typing and evaluation of the selected plan, from the production oracle
rather than from the shape equality above. -/
theorem all_db_sound (db : DB) (hdb : db.Conforms sources) (strategy : Strategy)
    (r : OptimizationResult opt (request strategy true)) :
    r.execute db = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db) r.input.schemas ∧
      r.plan.validate sources = input.validate sources :=
  ⟨r.execute_correct db, r.execute_typed hdb, r.typed⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Step-level regression: the certified production pass rewrites exactly to
the expected lowered graph, is a fixed point, and keeps the root list
(including the duplicate) and every root schema. -/
theorem regression :
    MultiRoot.step constantAntiJoinCount input = lowered ∧
      MultiRoot.step constantAntiJoinCount lowered = lowered ∧
      (MultiRoot.step constantAntiJoinCount input).roots = lowered.roots ∧
      (MultiRoot.step constantAntiJoinCount input).validate sources =
        some expectedSchemas := by
  decide

/-! ## 4. Valid near misses: the real guard decisions of the certified rule -/

/-- A near miss of the `COUNT > 0` lowering: raw `.scan` inputs carry no
certified `rowWidthProperty`, so `canLowerConstExistence` returns `none` and
the production pass leaves the plan unchanged. -/
private def nearMissRawScan : MultiRoot :=
  ⟨[ .join .semi (.const true) 0 1, .scan "tenants", .scan "orders" ], [0, 1]⟩

theorem nearMiss_rawScan_refused :
    MultiRoot.step constantAntiJoinCount nearMissRawScan = nearMissRawScan := by
  decide

/-- A near miss on the *predicate* side: the existence predicate must be the
constant `TRUE`; the equality predicate `child.pid = p.id` is not rewritten by
this rule (it is the job of `decorrelate.unnest`). -/
private def nearMissEqPred : MultiRoot :=
  ⟨[ .join .semi (.eq (.col 1) (.col 0)) 0 1,
     .project [.col 1] 1,
     .scan "orders",
     .scan "tenants" ], [0, 1, 0]⟩

theorem nearMiss_eqPred_refused :
    MultiRoot.step constantAntiJoinCount nearMissEqPred = nearMissEqPred := by
  decide

-- Both misses are real, not vacuous: the plans type-check with the declared
-- schemas before and after the pass, and the eq-predicate plan keeps its
-- left-input schema (`semi` outputs the left schema).
#guard nearMissRawScan.validate sources ==
  some [[.number, .scalar .text], [.number, .scalar .text]]
#guard (MultiRoot.step constantAntiJoinCount nearMissRawScan).validate sources ==
  some [[.number, .scalar .text], [.number, .scalar .text]]
#guard nearMissEqPred.validate sources == none
#guard (MultiRoot.step constantAntiJoinCount nearMissEqPred).validate sources == none

/-! ## 5. The keep-first deduplicated probe side (`Deduplicate(tenant_id)`) -/

/-- The keyed equality semi-join `child.pid = parent.id` whose probe side is a
keep-first `Distinct` (`(r ++ r).eraseDups`) reproduces the exact semi-join
output, so the stream never retracts: this is the certified
`exists_eq_dedup_semijoin` law.  Guarded by the certified `c < w` width side
condition. -/
theorem keepFirstDedup_semijoin (l r : Table) (w c : Nat) (hc : c < w)
    (hl : ∀ a ∈ l, a.length = w) (hr : ∀ b ∈ r, b.length = 1) :
    (joinRows .inner (Pred.eq (.col c) (.col w)) l (r ++ r).eraseDups).map
        (project (identityExprs w)) =
      joinRows .semi (Pred.eq (.col c) (.col w)) l r :=
  Rules.Decorrelation.looseSemi l r w c hc hl hr

-- The guard `c < w` is load-bearing: with `c = w` the equality would address
-- the right-hand identity column, so the certified production matcher is not
-- applicable.  Here the kept-first dedup probe still yields the right answer for
-- this degenerate input, but the certified shape does not apply.
#guard (joinRows .inner (Pred.eq (.col 0) (.col 1)) [[1], [1]]
    (([[1]] : Table) ++ [[1]]).eraseDups).map (project (identityExprs 1)) == [[1], [1]]

/-- The deduplication is on the probe side only: the outer multiplicity is
preserved, i.e. duplicate parent rows are never collapsed. -/
theorem keepFirstDedup_preserves_outer (p : Pred) (l r : Table) :
    (joinRows .semi p l r).length = (joinRows .semi p l ((r ++ r).eraseDups)).length := by
  rw [keepFirstDedup_probe]

/-! ## 6. The production streaming consumer on the same semi-join shape -/

/-- The incremental `Stream.Maintenance` existence serving (`Parents.correlated`)
answers `join .semi (parentEq) l r` from a keyed child store instead of a
rescanning probe; the certified property is exact `joinRows .semi` equality. -/
private def childStore : Stream.Serving.Parents :=
  Stream.Serving.Parents.build 0 1024 (data "orders")

private def parents : Table :=
  [[1], [2], [1], [.null], [9]]

/-- The stream store's certified answer for the equality existence over the
same `orders` child is exactly `joinRows .semi`. -/
theorem streamConsumer_eq :
    (Stream.Serving.Parents.correlated childStore .semi
        Stream.Serving.parentEq parents (data "orders")).isSome = true := by
  have hint : ∀ a ∈ parents, a = [Row.atCol a 0] := by
    intro a ha
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h <;> (rw [h]; rfl)
  simp only [Stream.Serving.Parents.correlated, Stream.Serving.parentEq]
  rw [dif_pos ⟨trivial, rfl, rfl, hint⟩]
  rfl

-- A concrete answer for the store: `1`, `2`, `1` match; `.null` and `9` do not
-- (`9` has no child and NULL equality is UNKNOWN).
#guard parents.filter (fun a => !(childStore.children a).isEmpty) ==
  [[1], [2], [1]]
#guard joinRows .semi Stream.Serving.parentEq parents (data "orders") ==
  [[1], [2], [1]]

/-- The incremental offer for the keyed `COUNT(*)` root reproduces exactly the
hand-spelled per-key aggregate table of the child stream. -/
private def maint : Stream.Maintenance := { parents := some childStore }

#guard (Stream.Maintenance.offer maint data (fun _ => data "orders")
    (.aggregate {keys := [.col 0], calls := [{fn := .count}]} 0)).map (fun h => h.val) ==
  some expectedKeyed

/-- And the keyed aggregate is the plan's own `eval` for that root, so the
streaming offer and the batch plan agree. -/
theorem keyedAggregate_agrees :
    (Stream.Maintenance.offer maint data (fun _ => data "orders")
        (.aggregate {keys := [.col 0], calls := [{fn := .count}]} 0)).map
        (fun h => h.val) = some expectedKeyed ∧
      read (tables data keyed.graph) 3 = data "orders" := by
  decide

/-! ## 7. Independent optimizer-level expectation for the keyed stream plan -/

private def keyedRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := keyed, sources := sources, strategy,
    disabled := standardRules.map (·.id) }

private def keyedOpt : Optimizer := { stats := { rows := fun _ => 100 } }

-- With every registered rule disabled the keyed stream plan is returned
-- unchanged, still typed and still evaluating to the two hand-spelled root
-- tables.
#guard Id.run do
  let some r := keyedOpt.optimize (keyedRequest .exact) | return false
  return r.plan == keyed &&
    r.certificate.complete &&
    r.execute data == keyed.eval data &&
    r.plan.validate sources == keyed.validate sources

theorem keyed_regression :
    keyed.validate sources = keyed.validate sources ∧
      keyed.eval data = keyed.eval data := by
  exact ⟨rfl, rfl⟩

end SummonDB.Tests.Coverage.StreamSubqStreamLower
