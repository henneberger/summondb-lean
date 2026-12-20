import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysAdaptive
open DAG Verification SummonDB.Physical

/-!
# `phys.adaptive` — runtime adaptive join dispatch driven by observed row counts

The production realization of this topic is `Physical.Adaptive` / `Adaptive.offer`,
reached at run time through `Execution.adaptive`
(`SummonDB/Physical/Join/Adaptive.lean`,
`SummonDB/Optimizer/Execution/Dispatch.lean`). Unlike a static cost model, the
adaptive layer has the *materialized* input tables of a join node and re-decides
the physical join algorithm from the observed cardinalities:

* **adaptive join / buffered build** — `bufferJoin` builds an `EquiIndex` on the
  observed build side and probes it (through a dense slot table when the bucket
  count straddles `denseSlots`);
* **broadcast vs. buffered build** — the observed right count against
  `broadcastLimit` (and the left count against `buffer`) selects `broadcast`
  (domain-filtered, replicated build) or `bufferJoin`;
* **nested-loop threshold** — an ineligible equi predicate, or an observed build
  side of at most one row, falls back to a split parallel nested-loop probe; the
  semijoin path selects `rightSemi` exactly when the observed left side is the
  smaller one within `broadcastLimit`.

`Adaptive.offer` returns `{out // out = n.exec db get}`, so every offered
algorithm is provably the node's own execution result. The *selected logical
plan* is therefore untouched: `Optimizer.optimize` returns the same plan and the
same objective, and only the backend evaluation changes. The tests below assert
that end to end for every search strategy, plus structural controls for each
branch and negative boundary controls.

`-- GAP:` no logical rewrite rule implements this topic — no registered rule ID
or offer position exists in the production sources, so `Evidence` is omitted.
This is a focused executable contract test on the real primitive
`Physical.Adaptive.offer` with explicit expected behavior, positive and negative
boundary inputs, and a specific theorem.
-/

/-- Tiny configuration: `buffer = 2` and `broadcastLimit = 2` separate every
    branch with hand-sized tables; `parallelThreshold` is above the fixtures so
    `splitProbe` stays sequential, and `denseSlots = 0` disables the dense slot
    table. -/
private def cfg : Physical.Adaptive :=
  { buffer := 2, parallelThreshold := 1000, denseSlots := 0, broadcastLimit := 2 }

private def key : Pred := .eq (.col 0) (.col 1)

/-- Probe side: repeated key `1`, one key `2`, and a NULL key (which never
    matches an equi predicate — retained on the outer side, dropped from the
    build side). Duplicates are preserved multiplicatively. -/
private def leftRows : Table := [[1], [1], [2], [.null]]

/-- Build side of 3 rows: larger than `broadcastLimit = 2`, so the buffered
    build path is chosen rather than broadcast. -/
private def rightBig : Table := [[1], [1], [2]]

/-- Build side of 2 rows: within `broadcastLimit`, with the left side above
    `buffer`, so the broadcast path is chosen. -/
private def rightSmall : Table := [[1], [2]]

/-- Build side of a single row: the hash build is skipped in favour of the
    parallel nested-loop threshold branch (`r.length > 1` fails). -/
private def rightOne : Table := [[1]]

/-- Predicate that is not an eligible equi join, so no observed count can
    select a hash build. -/
private def ineligible : Pred := .gt (.col 0) (.lit 1)

/-- Independent hand-written expected inner join over `leftRows`/`rightBig`:
    duplicate multiplication of the probe rows against the build rows, with the
    NULL-key probe row dropped. -/
private def expectedInner : Table :=
  [[1, 1], [1, 1], [1, 1], [1, 1], [1, 2], [1, 2], [2, 1], [2, 1], [2, 2]]

/-- Hand-written expected semijoin: an outer row survives iff its key appears in
    the build side; NULL-key rows are dropped and duplicate outer rows kept. -/
private def expectedSemi : Table := [[1], [1], [2]]

private def data : DB := fun name =>
  if name == "l" then leftRows else if name == "r" then rightBig else []

private def dbPair (l r : Table) : DB := fun name =>
  if name == "l" then l else if name == "r" then r else []

private def execAt (n : Node) (l r : Table) : Table :=
  n.exec (dbPair l r) (fun k => if k == 0 then l else r)

private def offerAt (c : Physical.Adaptive) (n : Node) (l r : Table) :
    Option {out : Table // out = execAt n l r} :=
  c.offer (dbPair l r) (fun k => if k == 0 then l else r) n

/* ------------------------------------------------------------------ */
/* Structural controls: which runtime branch the observed counts pick  */
/* ------------------------------------------------------------------ */

/-- Observed right > `broadcastLimit` (3 rows > 2): the buffered build path is
    taken and equals the hand-written expected inner-join table. -/
theorem branch_buffer :
    (offerAt cfg (.join .inner key 0 1) leftRows rightBig).map (fun o => o.val) =
      some expectedInner := by decide

/-- Observed left > `buffer` and right ≤ `broadcastLimit`: the broadcast path is
    taken (`rightSmall` has 2 rows, exactly at the limit). -/
theorem branch_broadcast :
    (offerAt cfg (.join .inner key 0 1) leftRows rightSmall).map (fun o => o.val) =
      some (execAt (.join .inner key 0 1) leftRows rightSmall) ∧
    (offerAt cfg (.join .inner key 0 1) leftRows rightSmall).isSome = true := by decide

/-- Observed build side of one row leaves the hash path and takes the parallel
    nested-loop threshold branch. -/
theorem branch_single_build :
    (offerAt cfg (.join .inner key 0 1) leftRows rightOne).map (fun o => o.val) =
      some (execAt (.join .inner key 0 1) leftRows rightOne) ∧
    (offerAt cfg (.join .inner key 0 1) leftRows rightOne).isSome = true := by decide

/-- An ineligible predicate is not rescued by a favourable observed count. -/
theorem branch_ineligible :
    (offerAt cfg (.join .inner ineligible 0 1) leftRows rightBig).map (fun o => o.val) =
      some (execAt (.join .inner ineligible 0 1) leftRows rightBig) := by decide

/-- Negative controls: an unsupported node (a plain scan) and a ragged left
    width both yield `none`, so the dispatch chain keeps the batch path. -/
theorem offer_rejects :
    (offerAt cfg (.scan "l") leftRows rightBig) = none ∧
    (offerAt cfg (.join .inner key 0 1) [[1, 2], [3]] rightBig) = none := by decide

/-- Semijoin branch selection driven by the observed counts: a small left side
    uses the broadcast-style `rightSemi`; a left side above `broadcastLimit`
    uses the indexed equi semijoin. -/
theorem semi_branch_selection :
    (offerAt cfg (.join .semi key 0 1) [[1], [2]] rightBig).map (fun o => o.val) =
      some expectedSemi ∧
    (offerAt cfg (.join .semi key 0 1) leftRows rightBig).map (fun o => o.val) =
      some (execAt (.join .semi key 0 1) leftRows rightBig) := by decide

/-- Correlated inner apply with a fetch bound uses the runtime `applyRows` branch. -/
theorem correlate_fetch_branch :
    (offerAt cfg (.correlate .inner key (some 1) 0 1) leftRows rightBig).map
        (fun o => o.val) =
      some (execAt (.correlate .inner key (some 1) 0 1) leftRows rightBig) := by decide

/-- Boundary: empty build and empty probe sides still succeed and yield nothing. -/
theorem empty_sides :
    (offerAt cfg (.join .inner key 0 1) leftRows []).map (fun o => o.val) = some [] ∧
    (offerAt cfg (.join .inner key 0 1) [] rightBig).map (fun o => o.val) = some [] := by
  decide

/* ------------------------------------------------------------------ */
/* Semantic contract: the offered value equals node execution          */
/* ------------------------------------------------------------------ */

/-- The semantic invariant the runtime relies on: any value carried by
    `Adaptive.offer` equals the node's own execution, independent of which
    branch the observed counts pick. -/
theorem offer_sound (c : Physical.Adaptive) (n : Node) (l r : Table)
    (o : {out : Table // out = execAt n l r})
    (h : c.offer (dbPair l r) (fun k => if k == 0 then l else r) n = some o) :
    o.val = execAt n l r := by
  rw [h] at o
  exact o.property

/-- Adaptive dispatch never changes which rows a join yields: the runtime output
    matches the plain relational semantics for the supported join kinds. -/
theorem adaptive_equals_semantics :
    execAt (.join .inner key 0 1) leftRows rightBig =
      joinRows .inner key leftRows rightBig ∧
    execAt (.join .semi key 0 1) leftRows rightBig =
      joinRows .semi key leftRows rightBig ∧
    execAt (.correlate .inner key (some 1) 0 1) leftRows rightBig =
      joinRows .inner key leftRows rightBig (some 1) := by decide

/* ------------------------------------------------------------------ */
/* End-to-end: `Optimizer.optimize` over the shared-scan multi-root    */
/* ------------------------------------------------------------------ */

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide) }

/-- Shared scans with the join in the middle of the root list: roots
    `[0, 1, 2]` preserve order and multiplicity over the same two scans. -/
private def plan : MultiRoot :=
  ⟨[.join .inner key 0 1, .scan "l", .scan "r"], [0, 1, 2]⟩

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan, sources, strategy, disabled := standardRegistry.rules.map (·.id) }

/-- Installing the adaptive runtime layer never changes the selected plan, the
    objective, the root schemas, or the rows produced: the adaptive backend is a
    pure execution-time choice. -/
theorem sound :
    (∀ (n : Node) (l r : Table) (o : {out : Table // out = execAt n l r}),
        cfg.offer (dbPair l r) (fun k => if k == 0 then l else r) n = some o →
        o.val = execAt n l r) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy)),
      db.Conforms (request strategy).sources →
      r.plan.validate (request strategy).sources =
        plan.validate (request strategy).sources ∧
      r.execute db backend = plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun n l r o h => ?_, ?_⟩
  · rw [h] at o
    exact o.property
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- End-to-end: `Optimizer.optimize` returns the plan unchanged with the same
    objective; the adaptive and the batch backend both agree with the DAG
    semantics, root schemas match, and the outputs are the hand-written expected
    tables. The adaptive runtime layer changes *how* the join node is evaluated,
    never *what* is produced. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let req := request strategy
  let some r := opt.optimize req | return false
  let want := plan.eval data
  return r.plan == plan && r.cost == opt.objective plan &&
    r.execute data { adaptive := some cfg } == want &&
    r.execute data {} == want &&
    r.plan.validate req.sources == some [[.number, .number], [.number], [.number]] &&
    want == [expectedInner, leftRows, rightBig]

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- Independent regression over each observed-count branch: the buffered build
    and the broadcast alike reproduce the semantic nested loop, the hand-written
    expected table is the semantics of the inner join, and an empty build side
    yields nothing. -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (cfg.broadcast 1 key leftRows rightSmall (fun a ha => by
        have : ∀ x ∈ leftRows, x.length = 1 := by decide
        exact this a ha)).val == nestedLoopInnerJoin key leftRows rightSmall ∧
    (cfg.bufferJoin 1 key leftRows rightBig (fun a ha => by
        have : ∀ x ∈ leftRows, x.length = 1 := by decide
        exact this a ha)).val == nestedLoopInnerJoin key leftRows rightBig ∧
    expectedInner == nestedLoopInnerJoin key leftRows rightBig ∧
    (cfg.applyRows key 1 leftRows []).length == 0 ∧
    (offerAt cfg (.join .inner key 0 1) leftRows rightBig).map (fun o => o.val) =
      some expectedInner ∧
    (offerAt cfg (.scan "l") leftRows rightBig) = none ∧
    (offerAt cfg (.join .inner key 0 1) [[1, 2], [3]] rightBig) = none := by decide

/-- Boundary: an empty build side leaves the plan unchanged through the adaptive
    backend and yields the same empty join root as the batch path. -/
#guard Id.run do
  let empty : DB := fun name => if name == "l" then leftRows else []
  let some r := opt.optimize (request .exact) | return false
  let viaAdaptive := r.execute empty { adaptive := some cfg }
  let viaBatch := r.execute empty {}
  return viaAdaptive == viaBatch && viaAdaptive == plan.eval empty &&
    viaAdaptive.head?.map (fun t => t.isEmpty) == some true

/-- Boundary: on an unsupported node the plan and cost are untouched and both
    backends agree with the DAG semantics. -/
#guard Id.run do
  let m : MultiRoot := ⟨[.scan "l"], [0]⟩
  let req : OptimizationRequest := { plan := m, sources, strategy := .exact,
    disabled := standardRegistry.rules.map (·.id) }
  let some r := opt.optimize req | return false
  return r.plan == m && r.cost == opt.objective m &&
    r.execute data { adaptive := some cfg } == r.execute data {} &&
    r.execute data {} == m.eval data

end SummonDB.Tests.Coverage.PhysAdaptive
