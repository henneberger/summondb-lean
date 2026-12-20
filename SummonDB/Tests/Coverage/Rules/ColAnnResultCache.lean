import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

/-!
Topic: `col.ann-result-cache` — "Filtered ANN vector search result cache".

-- GAP: production has no ANN graph/IVF traversal over vector indexes, and therefore no
-- per-segment Top-K / radius cache keyed by segment id, query-vector hash or pre-filter
-- row-id bitmap hash. `SummonDB.Storage.Search.vector` is a coarse distance shortlist and
-- `SummonDB.Storage.Packed.AnnPolicy` is a physical shortlist admission policy; neither is
-- the described cache. The registered production rewrite on this catalog topic is
-- `mat.result-cache` (`DAG.Rules.Materialization.resultCache`): it memoizes a
-- per-segment intermediate result within one execution, keyed by the defining operator
-- and its translated inputs, and skips recomputation on a hit. This module is the
-- executable contract test for that real primitive. No `Evidence` entry is emitted,
-- because the ANN-specific scope of the topic is not implemented.
-/

namespace SummonDB.Tests.Coverage.ColAnnResultCache
open DAG Verification

private def rules :=
  [materializationExtendedRules.find! (·.id == "mat.result-cache")]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Structured pre-filter on the `category` column (`category = 'shoes'` stand-in). -/
private def filtered : Pred := .eq (.col 0) (.lit 4)
/-- Residual mask (`in_stock = true` stand-in). -/
private def keep : Pred := .gt (.col 0) (.lit 1)

private def item : Node := .scan "items"

/-- The ANN segment read whose pre-filter mask is computed twice: the filtered segment is
    computed once, spooled, and re-derived from the same spool by the second consumer. -/
private def graph : Graph :=
  [.filter keep 3, .tableSpool 0, .filter filtered 0, .filter filtered 0, item]

/-- Ordered roots, with repeated segment results in order. -/
private def input : MultiRoot := ⟨graph, [0, 4, 0, 3, 1]⟩

private def sources : Schemas := fun _ => some [.number]

/-- Rows with NULLs and duplicates; `empty` is an empty immutable segment. -/
private def data : DB := fun _ => [[1], [.null], [4], [4], [5], [4], [.null]]
private def empty : DB := fun _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["mat.result-cache"] }

set_option maxRecDepth 8192 in
theorem registered : "mat.result-cache" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.result-cache" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.rebuild Rules.Materialization.resultCache (some 0)).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.rebuild Rules.Materialization.resultCache none).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct _ _ db m,
    fun m db => MultiRoot.rebuild_correct _ _ db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Cache key = the defining operator plus its translated inputs. A spool whose feed is the
    same node is a hit; a differing pre-filter mask is the boundary miss; a spool at another
    position with an identical definition is still a hit. -/
theorem lookup_key :
    Rules.Materialization.cached
      [.filter keep 3, .tableSpool 0, .filter filtered 0, .filter filtered 0, item]
      (.filter filtered 1) =
      some ⟨2, by intro db; exact (prior_exec db _ 2).symm ▸ rfl⟩ ∧
    Rules.Materialization.cached
      [.filter keep 3, .tableSpool 0, .filter filtered 0, .filter filtered 0, item]
      (.filter (.eq (.col 0) (.lit 5)) 1) = none ∧
    Rules.Materialization.cached
      [.tableSpool 0, .filter filtered 0, item] (.filter filtered 0) =
      some ⟨0, by intro db; exact (prior_exec db _ 0).symm ▸ rfl⟩ := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (db : DB) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := input.eval db
  let baseline := opt.objective input
  let shape := if enabled then
      r.plan.graph.countP (fun | .tableSpool _ => true | _ => false) == 1 ∧
      r.plan.graph.countP (fun | .filter p _ => p == filtered | _ => false) == 1
    else r.plan == input
  let names := r.plan.graph.countP (fun | .filter p _ => p == filtered | _ => false)
  return shape && (enabled → r.cost < baseline) && r.execute db == rows &&
    r.plan.validate sources == input.validate sources &&
    r.plan.roots.length == input.roots.length && r.plan.roots == input.roots &&
    (!enabled → names == 2)

/-- The concrete rewrite: both duplicated pre-filter masks collapse onto the spooled
    filtered segment; root order and repeated-root multiplicity are preserved, and the
    evaluated result is byte-identical on rows with NULLs/duplicates and on an empty
    segment. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    let out := MultiRoot.step (Rules.Materialization.resultCache.toPass "mat.result-cache") input
    out.eval data = input.eval data ∧
    out.eval empty = input.eval empty ∧
    out.roots = input.roots ∧
    out.roots.length = 5 ∧
    out.graph.countP (fun | .filter p _ => p == filtered | _ => false) = 1 ∧
    (MultiRoot.step (Rules.Materialization.resultCache.toPass "mat.bogus") input).eval data =
      input.eval data ∧
    Rules.Materialization.resultCache.apply graph (.filter filtered 1) =
      Replacement.bypass 2 ∧
    Rules.Materialization.resultCache.apply graph (.filter (.eq (.col 0) (.lit 5)) 1) =
      Replacement.keep (.filter (.eq (.col 0) (.lit 5)) 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, ?_, ?_⟩
  · decide
  · decide

#guard check .exact true data
#guard check (.bounded 1) true data
#guard check (.hep 1) true data
#guard check .exact false data
#guard check .exact true empty
#guard check (.bounded 1) true empty
#guard check (.hep 1) true empty
#guard check .exact false empty

#guard input.roots == [0, 4, 0, 3, 1] && input.eval data ==
  [[4], [4], [[4], [4], [4]], [4], [[4], [4], [4]]] := by guard

end SummonDB.Tests.Coverage.ColAnnResultCache
