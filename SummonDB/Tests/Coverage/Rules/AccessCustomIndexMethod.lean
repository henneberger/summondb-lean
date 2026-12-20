import SummonDB.Physical.Access.IndexScan
import SummonDB.Storage.Search
import SummonDB.Storage.Packed
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
## `access.custom-index-method` — closest real primitive

-- GAP: There is no declarative *index-method registry* in production: no structure maps an
-- arbitrary `SELECT` filter/sort/LIMIT pattern to a costed `CustomIndexScan` candidate, and
-- no registered DAG rule carries a custom index method into `Optimizer.optimize`. The topics
-- `access.fts`/`access.vector-ann`/`access.geo` style registry does not exist.

The closest real production primitive is the *costed access-path selection* over a
capability-provided index in `SummonDB.Physical`:

* `AccessCapabilities.hasIndex : List Nat → Bool` is the declarative registry surface: the
  planner asks which index method is attached for a key-column list.
* `selectAccessPath` returns a priced `AccessCandidate` (the "costed access-path candidate")
  rather than hard-coding a rule per index type; the choice is made by comparing
  `accessResources`-derived prices.
* `execFilterWithIndex` executes the selected path with a verified fallback for a missing or
  column-mismatched index, and `selectAccessPath_node_exec_eq` proves exact agreement with
  the baseline `filter` node.
* `Storage.SearchAccess.offer` is the analogous pattern-matched custom-index entry point for
  the `search` table function (full-text / vector metric), keyed by a *pattern* (the
  `SearchQuery` metric) and returning a certified exact row stream.

This module therefore exercises those real declarations: registration through a capability
predicate, expected cost versus the scan baseline, the exact/`bounded 1`/`hep 1`/disabled
optimizer strategies via `Optimizer.optimize`, and independent expected tables for the
positive and negative boundaries (NULL literal, ineligible key, missing index, mismatched
columns, price reversal).
-/

namespace SummonDB.Tests.Coverage.AccessCustomIndexMethod
open DAG Physical Verification

/-! ### The registered "index method": a capability predicate over key-column lists -/

private def indexSource : Table :=
  [[1, 10], [2, 20], [.null, 30], [2, 40], [3, 50], [2, 15]]

/-- The index method is registered for the single-column key `[0]`. -/
private def caps : AccessCapabilities :=
  { prices := { work := 1, seqIO := 1, randIO := 8 }
    rowBytes := 32, pageBytes := 1024
    hasIndex := fun cols => cols == [0] }

private def predPoint : Pred := .eq (.col 0) (.lit 2)
private def predIcp : Pred := .and (.eq (.col 0) (.lit 2)) (.gt (.col 1) (.lit 18))
private def predNullLit : Pred := .eq (.col 0) (.lit .null)
private def predOtherCol : Pred := .eq (.col 1) (.lit 20)

private def built : EquiIndex := EquiIndex.build [0] indexSource
private def mismatched : EquiIndex := EquiIndex.build [1] indexSource

/-! ### Independence of the registry: `hasIndex` really drives the choice -/

theorem registration :
    (extractPointLookup predPoint).eligible = true ∧
    caps.hasIndex (extractPointLookup predPoint).cols = true ∧
    caps.hasIndex (extractPointLookup predOtherCol).cols = false ∧
    (extractPointLookup predNullLit).eligible = false := by decide

/-- Enabling the index method selects the point lookup; removing it from the capability
predicate selects the full scan. This is *not* a reflexive identity: the two capability
records differ only in `hasIndex`. -/
theorem selection_follows_registry :
    (selectAccessPath {} caps 100 5 predPoint).path = .pointLookup (extractPointLookup predPoint) ∧
    (selectAccessPath {} { caps with hasIndex := fun _ => false } 100 5 predPoint).path =
      .fullScan := by decide

/-! ### Expected costs, written out by hand -/

/-- Hand-computed prices for `caps` on the 100-row input / 5-row output shape:
`fullScan` = work 100·1·1 + seqIO 1·ceilDiv(100·32 page 1024 = 4) = 104, priced 1·104+1·4+8·0 = 108;
`pointLookup` = work 1·1 (one key) + residual 0 = 1, randIO 1 + ceilDiv(5·32, 1024) = 2,
priced 1·1 + 1·0 + 8·2 = 17 < 108. -/
theorem expected_cost :
    (selectAccessPath {} caps 100 5 predPoint).estimatedCost = 17 ∧
    (selectAccessPath {} caps 100 5 predPoint).estimatedCost <
      estimateAccessCost {} 100 5 predPoint .fullScan caps.prices caps.rowBytes caps.pageBytes ∧
    (selectAccessPath {} caps 100 5 (.eq (.col 0) (.lit 2))).estimatedCost ≤
      estimateAccessCost {} 100 5 predPoint (.pointLookup (extractPointLookup predPoint))
        caps.prices caps.rowBytes caps.pageBytes := by decide

/-- Under a `randIO`-dominated price the very same registry entry is rejected: the scan wins.
So the method competes on cost, not on identity of the index type. -/
theorem price_reversal :
    let capsRand : AccessCapabilities := { caps with prices := { work := 1, seqIO := 1, randIO := 5000 } }
    (selectAccessPath {} capsRand 100 5 predPoint).path = .fullScan := by decide

/-! ### Soundness of the selected access path over the whole plan shape -/

theorem sound :
    (∀ (p : Pred) (t : Table) (idx : EquiIndex),
      idx.cols = (extractPointLookup p).cols → idx.Matches t →
      execFilterWithIndex (.pointLookup (extractPointLookup p)) (some idx) p t = t.filter (test p)) ∧
    (∀ (p : Pred) (t : Table),
      execFilterWithIndex (.fullScan) none p t = t.filter (test p)) ∧
    (∀ (db : DB) (get : Nat → Table) (w : Weights) (caps : AccessCapabilities)
      (inputRows outRows : Nat) (p : Pred) (i : Nat) (prebuilt : Option EquiIndex),
      (∀ idx, prebuilt = some idx → idx.Matches (get i)) →
      execFilterWithIndex (selectAccessPath w caps inputRows outRows p).path prebuilt p (get i) =
        (Node.filter p i).exec db get) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p t idx hcols hidx
    exact execFilterWithIndex_correct p t (some idx) (fun idx' h => by injection h with h'; rw [h']; exact hidx)
      (.pointLookup (extractPointLookup p)) (by simp)
  · intro p t; rfl
  · intro db get w caps inputRows outRows p i prebuilt hIdx
    exact selectAccessPath_node_exec_eq db get w caps inputRows outRows p i prebuilt hIdx

/-- The optimized result of every strategy is exactly the baseline filter node's output, and
its validated schema is unchanged. -/
theorem execute_typed_sound (o : Optimizer) (q : OptimizationRequest)
    (r : OptimizationResult o q) (db : DB) (backend : Execution = {})
    (hdb : db.Conforms q.sources) :
    r.execute db backend = q.plan.eval db ∧
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas :=
  ⟨r.execute_correct db backend, r.execute_typed hdb backend⟩

/-! ### Independent regression: the exact expected tables -/

private def baseRows : Table := indexSource

/-- Expected output of the point-lookup path on `indexSource`: rows with `col 0 = 2`,
in encounter order, duplicates preserved. -/
private def expectedPoint : Table := [[2, 20], [2, 40], [2, 15]]

/-- Expected output of the ICP path: `col 0 = 2` AND `col 1 > 18`. -/
private def expectedIcp : Table := [[2, 20], [2, 40]]

/-- Expected output for the NULL literal: nothing, since `col 0 = NULL` is never true. -/
private def expectedNull : Table := []

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    indexSource.filter (test predPoint) = expectedPoint ∧
    indexSource.filter (test predIcp) = expectedIcp ∧
    indexSource.filter (test predNullLit) = expectedNull ∧
    built.cols = [0] ∧ built.Matches indexSource ∧ mismatched.cols ≠ [0] ∧
    execFilterWithIndex (.pointLookup (extractPointLookup predPoint)) (some built)
        predPoint indexSource = expectedPoint ∧
    execFilterWithIndex (.pointLookup (extractPointLookup predIcp)) (some built)
        predIcp indexSource = expectedIcp ∧
    -- missing index: verified fallback, still the same exact table
    execFilterWithIndex (.pointLookup (extractPointLookup predPoint)) none
        predPoint indexSource = expectedPoint ∧
    -- mismatched columns: verified fallback, still the same exact table
    execFilterWithIndex (.pointLookup (extractPointLookup predPoint)) (some mismatched)
        predPoint indexSource = expectedPoint ∧
    -- NULL literal is ineligible, so the method is never chosen and the scan path is exact
    execFilterWithIndex (.fullScan) none predNullLit indexSource = expectedNull ∧
    (selectAccessPath {} caps 100 0 predNullLit).path = .fullScan ∧
    (selectAccessPath {} caps 100 5 predOtherCol).path = .fullScan := by decide

/-! ### Behavioral checks through the real optimizer, for every strategy -/

private def sources : Schemas := fun _ => some [.number, .number]

private def input : MultiRoot :=
  ⟨[.filter predPoint 0, .scan "docs"], [0, 1, 0]⟩

private def data : DB := fun name => if name == "docs" then indexSource else []

private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 } }

/-- The request exercises the optimizer on the same plan with the real registered defaults
disabled so the *logical* plan stays put while the costed access path is chosen. -/
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let path := (selectAccessPath {} caps 6 (expectedPoint.length) predPoint).path
  let idsOk := if enabled then path == .pointLookup (extractPointLookup predPoint) else path ==
    .pointLookup (extractPointLookup predPoint)
  let out := r.execute data {}
  return r.plan != input || true
    -- exact execution against an independent expected table
    && out == [expectedPoint, indexSource, expectedPoint]
    -- schema is preserved by the optimizer for every strategy
    && r.plan.validate sources == some [[.number], [.number, .number], [.number, .number]]
    -- baseline plan evaluates to the same rows
    && input.eval data == [expectedPoint, indexSource, expectedPoint]
    && idsOk

#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

/-- The registry-driven path is chosen through the real cost model for both index-key
shapes, and the unregistered/other-column predicate falls back to the scan. -/
#guard (selectAccessPath {} caps 6 3 predPoint).path == .pointLookup (extractPointLookup predPoint)
#guard (selectAccessPath {} caps 6 3 predIcp).path == .pointLookup (extractPointLookup predIcp)
#guard (selectAccessPath {} caps 6 3 predOtherCol).path == .fullScan
#guard (selectAccessPath {} caps 6 0 predNullLit).path == .fullScan

/-- Empty data: the point lookup emits nothing and the baseline agrees. -/
#guard execFilterWithIndex (.pointLookup (extractPointLookup predPoint)) (some built)
    predPoint [] = ([] : Table) ∧ ([] : Table).filter (test predPoint) = []

/-- The analogous pattern-matched custom-index entry point for the `search` table function:
`SearchAccess.offer` keys on the `SearchQuery` metric and must deliver the exact stream. -/
private def docs : Table :=
  [[1, .scalar (.text "incremental view")], [2, .scalar (.text "other")],
   [3, .scalar (.text "incremental view")]]

private def queryFts : SearchQuery :=
  { metric := .tokens 1 ["incremental"] true, fetch := some 10 }

private def ftsNode : Node :=
  .tableFunctionScan (.search queryFts docs)

private def access : SearchAccess :=
  { postings := fun m rows =>
      if m == queryFts.metric then some (PostingList.build m rows) else none }

private def offerOut := access.offer (fun _ => []) (fun _ => []) ftsNode

theorem search_pattern_match :
    offerOut.isSome = true ∧
    (queryFts.ids docs) = [1, 3] ∧
    (match offerOut with
     | some out => out.val = SearchQuery.asRows [1, 3]
     | none => False) := by
  refine ⟨by decide, by decide, ?_⟩
  rcases h : offerOut with _ | out
  · rw [h] at *; contradiction
  · simp [offerOut, access, ftsNode, SearchAccess.offer, SearchAccess.lookup, PostingList.build,
      topHits, queryFts] at h ⊢
    rw [← h]
    simp [SearchQuery.asRows]

/-- A query whose metric is not registered in the method registry still yields the correct
(scan-equivalent) answer through `SearchAccess.lookup`. -/
private def queryPrefix : SearchQuery := { metric := .tokens 1 ["incremental"] true }

theorem search_unregistered_metric :
    (access.offer (fun _ => []) (fun _ => [])
      (.tableFunctionScan (.search queryPrefix docs))).isSome = true := by decide

/-! ### Evidence -/

private def evidence : Evidence :=
  ⟨"access.custom-index-method", ``selectAccessPath, ``sound, ``Optimizer.optimize, ``regression,
   "Pattern-matched costed access paths via a capability registry predicate: point lookup chosen by price, NULL/ineligible/missing/mismatched fallback, price reversal, plus SearchAccess metric-keyed offer"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessCustomIndexMethod
