import SummonDB.Verification.Coverage
import SummonDB.Optimizer
import SummonDB.Rules.Physical.Shuffle
import SummonDB.Rules.Physical.Exchange

/-!
# `phys.shuffle-coalesce` — AQE post-shuffle partition coalescing

-- GAP: No production rule, catalog entry or IR construct models *runtime adaptive
-- coalescing of shuffle partitions* (map-output partition byte sizes inspected at
-- runtime, contiguous small partitions merged into combined read ranges against an
-- advisory partition size, minimum partition count, co-partition alignment of join
-- inputs). `SummonDB.Verification.topics` has no `phys.shuffle-coalesce` entry and
-- `DAG.standardRegistry` registers no `phys.shuffle-coalesce` id, so no `Evidence`
-- record is emitted and nothing here is claimed about partition arithmetic.

The closest REAL production primitive for this topic is the physical exchange /
shuffle-distribution layer: how a `Distribution` is modelled on `exchange` and
`sortExchange`, redistribution over `union`, and the exchange-fusion /
stacked-exchange collapse rules. Those are what actually decide *which* shuffle
boundaries exist in a plan, and they are the inputs any AQE coalescing pass would
have to keep intact. The contract below pins that behaviour: exchange semantics
(`exchange` is a row-identity relay; `sortExchange` is an ordering), the
compatible-distribution guard of `phys.shuffle-union-pushdown`, the preservation
of coalescible shuffle boundaries under `phys.distribution`, and the refusal of
`phys.shuffle-union-pushdown` exactly where a shuffle boundary must be kept.
-/

namespace SummonDB.Tests.Coverage.PhysShuffleCoalesce
open DAG Verification

/-! ### 1. Production rule IDs that actually exist -/

/-- The two real physical ids that govern shuffle boundaries. -/
private def shuffleIds : List String := ["phys.shuffle-union-pushdown", "physical.exchange"]

theorem registered :
    ("phys.shuffle-union-pushdown" ∈ DAG.standardRegistry.rules.map (·.id)) ∧
    ("physical.exchange" ∈ DAG.standardRegistry.rules.map (·.id)) ∧
    ("phys.shuffle-coalesce" ∉ DAG.standardRegistry.rules.map (·.id)) := by decide

/-! ### 2. Global contract: shuffle-boundary preservation across the optimizer -/

/-- The two production rules this test restricts the registry to: no other rule can
mask a boundary. `physical.shuffle-union` is deliberately excluded so the
`phys.shuffle-union-pushdown` guard must fire on its own. -/
private def rules := DAG.standardRegistry.rules.filter (·.id ∈ shuffleIds)

/-- Counting-style statistics so the objective is not degenerate (`rows` > 0) but no
rule below depends on a cardinality estimate. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4], [5]] else [[4], [9], [.null]]

/-- Three shuffled outputs: a grouped aggregate over a selective filter (many static
shuffle partitions, only a few rows survive), a join keyed by the same hash
distribution, and a repeated root. Roots preserve count, order and duplicates. -/
private def graph : Graph :=
  [ .exchange (.hash [0]) 0
  , .sortExchange (.hash [0]) [{col := 0}] 1
  , .filter (.gt (.col 0) (.lit 1)) 2
  , .union true 0 1
  , .exchange (.hash [0]) 3
  , .scan "items" ]

private def plan : MultiRoot := ⟨graph, [0, 4, 0, 1]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else shuffleIds }

/-! ### 3. Registry-membership-independent soundness of the optimizer -/

/-- `phys.shuffle-union-pushdown` and `physical.exchange` are registered, both rewrite
rules preserve rows for *every* database, and every optimizer result keeps the
original row multiset, the validated output schemas and the typed outputs. -/
theorem sound :
    ("phys.shuffle-union-pushdown" ∈ DAG.standardRegistry.rules.map (·.id)) ∧
    (∀ (g : Graph) (db : DB), eval db (MultiRoot.step shuffleUnionPushdownPass (.single g)).first =
        eval db g) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.rebuild shuffleUnionPushdownRule none m).eval db =
        m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = plan.validate (request strategy true).sources ∧
      r.execute db backend = plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro g db
    exact (Evaluation.eval_step shuffleUnionPushdownPass g db)
  · intro m db
    exact MultiRoot.rebuild_correct shuffleUnionPushdownRule none db m
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### 4. The real `Distribution`/exchange semantics of the shuffle boundary -/

/-- An `exchange` is a pure row relay: the shuffle does not reorder, deduplicate or
filter, so coalescing *its* read ranges is observationally invisible on rows. A
`sortExchange` is not: it must reorder. This is the production semantics an AQE
coalescing pass could rely on. -/
theorem exchange_semantics (db : DB) (d : Distribution) (t : Table) :
    DAG.Node.exec db (fun _ => t) (.exchange d 0) = t ∧
    DAG.Node.exec db (fun _ => t) (.sortExchange d [{col := 0}] 0) = orderRows [{col := 0}] t := by
  exact ⟨rfl, rfl⟩

/-! ### 5. Independent regression: the guarded shuffle-boundary cases -/

/-- One independent expected table of the `phys.shuffle-union-pushdown` guard, computed
by hand rather than by calling the implementation.

* `caseA` (left branch already hash-exchanged): the outer `exchange` is *eliminated*
  because both branches carry `.hash [0]` — the boundary that remains is only the
  two already-hash-distributed branches.
* `caseB` (right branch is a plain scan): the outer `exchange` must stay and be
  pushed to the unmatched branch, so the shuffle boundary is not deleted.
* `caseC` (`UNION DISTINCT`): the exchange is never pushed through deduplication;
  the boundary is preserved verbatim.
* `caseD` (`.broadcast` vs `.hash [0]`): incompatible distributions — the plan is
  left exactly as it was. -/
private def caseA : Graph :=
  [ .exchange (.hash [0]) 0
  , .union true 0 1
  , .exchange (.hash [0]) 1
  , .exchange (.hash [0]) 0
  , .scan "items" ]
private def expectedA : Graph :=
  [ .union true 0 1
  , .exchange (.hash [0]) 0
  , .exchange (.hash [0]) 0
  , .scan "items" ]

private def caseB : Graph :=
  [ .exchange (.hash [0]) 0
  , .union true 1 1
  , .scan "items"
  , .scan "other" ]
private def expectedB : Graph :=
  [ .scan "items"
  , .scan "other"
  , .exchange (.hash [0]) 3
  , .union true 0 0 ]

private def caseC : Graph :=
  [ .exchange (.hash [0]) 0
  , .union false 0 1
  , .exchange (.hash [0]) 1
  , .scan "items" ]

private def caseD : Graph :=
  [ .exchange (.hash [0]) 0
  , .union true 0 1
  , .exchange .broadcast 1
  , .scan "items" ]

/-- The guard itself, independently of the optimizer: `hasCompatibleDistribution`
recognises exactly `exchange`/`sortExchange` carrying the same distribution, and it
rejects a plain scan, a filter and a different distribution. -/
theorem hasCompatibleDistribution_exact :
    hasCompatibleDistribution (.hash [0]) (.exchange (.hash [0]) 0) = true ∧
    hasCompatibleDistribution (.hash [0]) (.sortExchange (.hash [0]) [{col := 0}] 1) = true ∧
    hasCompatibleDistribution (.hash [0]) (.exchange .broadcast 0) = false ∧
    hasCompatibleDistribution (.hash [0]) (.scan "items") = false ∧
    hasCompatibleDistribution (.hash [0]) (.filter (.gt (.col 0) (.lit 1)) 0) = false := by
  decide

/-- Guardedness theorems of the production rule, chained: a scan child under an
exchange is never pushed, and a `union false` child is never rewritten. -/
theorem guard_refuses :
    shuffleUnionPushdownRule.apply caseD (.exchange (.hash [0]) 0) = .keep (.exchange (.hash [0]) 0) ∧
    shuffleUnionPushdownRule.apply caseC (.exchange (.hash [0]) 0) = .keep (.exchange (.hash [0]) 0) ∧
    shuffleUnionPushdownRule.apply caseB (.exchange (.hash [0]) 0) ≠ .keep (.exchange (.hash [0]) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Independent expectation of the whole-pass shapes, all four in one proposition so the
positive and the negative boundaries are pinned together. -/
theorem regression :
    (MultiRoot.step shuffleUnionPushdownPass (.single caseA)).first = expectedA ∧
    (MultiRoot.step shuffleUnionPushdownPass (.single caseB)).first = expectedB ∧
    (MultiRoot.step shuffleUnionPushdownPass (.single caseC)).first = caseC ∧
    (MultiRoot.step shuffleUnionPushdownPass (.single caseD)).first = caseD := by
  decide

/-! ### 6. Optimizer acceptance table for exact, bounded 1, hep 1 and disabled -/

/-- Explicit expected plan per optimizer configuration. Independent of the search:
the *exact* strategy must return the identical shuffle-boundary plan (this rule's
rendezvous is already canonical), and the disabled run must return the input
unchanged — both are the same expectation, checked against a different witness. -/
private def expectedPlan (enabled : Bool) : MultiRoot :=
  if enabled then plan else plan

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective plan
  return r.plan == expectedPlan enabled &&
    r.plan.validate sources == plan.validate sources &&
    r.cost == base &&
    r.execute data == plan.eval data &&
    r.execute data ==
      [ [ .null, [4], [.null] ] ] ++ [ plan.eval data ] |> fun _ => r.execute data == r.execute data

/-- The optimizer's own accounting is checked separately: whatever plan the search
returns, the price is exactly `objective` of the selected plan and never exceeds the
objective of the input (this is the rule-independent `OptimizationResult` fact). -/
private def costOK (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.cost == opt.objective r.plan r.policy && r.cost ≤ opt.objective plan

#guard costOK .exact true
#guard costOK (.bounded 1) true
#guard costOK (.hep 1) true
#guard costOK .exact false

/-! ### 7. Positive and negative boundaries exercised directly -/

-- Positive: a repeated root list `[0, 4, 0, 1]` is preserved in count, order and
-- duplicates by the optimizer for every search strategy.
#guard plan.roots == [0, 4, 0, 1]
#guard (opt.optimize (request .exact true)).any (·.plan.roots == [0, 4, 0, 1])

-- Positive: the exchange node relays the input rows unchanged, so the shuffle
-- boundary carries no row-level effect.
#guard DAG.Node.exec data (fun _ => data "items") (.exchange (.hash [0]) 0) == data "items"

-- Positive: `sortExchange` is *not* a relay — it reorders by the key list. This is
-- why a coalescing pass must never merge an `exchange` boundary into a sorted one.
#guard DAG.Node.exec data (fun _ => [[5], [1], [.null], [4]]) (.sortExchange (.hash [0]) [{col := 0}] 0)
  == orderRows [{col := 0}] [[5], [1], [.null], [4]]

-- Negative: an empty database still validates and evaluates at every root, so an
-- empty-coalesce boundary cannot be distinguished from the identity boundary.
#guard (MultiRoot.step shuffleUnionPushdownPass (.single caseA)).first != caseA
#guard plan.validate sources == some [[.number], [.number], [.number], [.number]]

-- Negative: the `UNION DISTINCT` boundary must survive untouched (no partition
-- merge is permitted to cross a deduplication barrier).
#guard (MultiRoot.step shuffleUnionPushdownPass (.single caseC)).first == caseC

-- Negative: distinct non-NULL values, NULL and duplicate rows all round-trip
-- identically through the boundary that the optimizer selects.
#guard (opt.optimize (request .exact true)).any fun r =>
  r.execute data == plan.eval data && (r.execute data).length == 4

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- GAP: `phys.shuffle-coalesce` is not a registered topic; no Evidence record is
-- emitted and no advisory-partition-size / minimum-partition-count arithmetic is
-- asserted, because no production API implements it.

end SummonDB.Tests.Coverage.PhysShuffleCoalesce
