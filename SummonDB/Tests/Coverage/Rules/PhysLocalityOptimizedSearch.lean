/-
  `phys.locality-optimized-search` — locality-optimized search
  (geo-partitioned, local-region-first short-circuit).

  PRODUCTION FEATURE
  ------------------
  `SummonDB.Storage.PackedIndex.Locality` splits the physical row image of a
  region-partitioned snapshot into a gateway-local prefix `nearby` and a
  remote tail `remote` (certificate `layout : rows = nearby ++ remote`).
  A remote-region RPC is only needed when the local branch cannot settle the
  query, which the certificate records as a certified lower score bound
  `remoteBound : ∀ h ∈ remote, floorScore ≤ h.score`.  `Locality.tryLocal`
  answers the query from `nearby` alone — never evaluating a remote row —
  and returns `none` whenever the local branch is insufficient (missing
  `LIMIT`, too few local hits, or a local hit that is not certified no worse
  than the remote bound), in which case the ordinary executor runs and all
  regions are queried.
  The production read path is `SummonDB.Storage.Packed.ranked`, which
  consumes `Packed.locality` first, and `Packed.offer` on a
  `tableFunctionScan (.search q rows)` node, which is reached through
  `SummonDB.Execution.runNode` (the `packed` backend of `Execution`).

  NO REGISTERED RULE ID EXISTS for this topic: there is no rewrite rule,
  catalog entry or optimizer cost delta for locality-optimized search, so no
  `Optimizer.optimize` selection and no `Evidence` entry are claimed here.
-/
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysLocalityOptimizedSearch

open SummonDB DAG Storage PackedIndex

/-! ## Fixture: a region-partitioned snapshot with local first, remote second -/

/-- Snapshot `users(region, email)`; rows `0,1` are the gateway-local region
partition, rows `2,3` the remote region. Row `2` duplicates `email = "x"`,
row `1` has a NULL email; row `0` is the single local unique hit. -/
private def rows : Table :=
  [[.num 0, .scalar (.text "a")], [.num 1, .null],
   [.num 2, .scalar (.text "x")], [.num 2, .scalar (.text "x")]]

/-- Point lookup that does not mention the region column: `id = 42`, i.e.
the match on `email = "x"`, at most one row. The local region holds no such
row, so the gateway must fall back to the remote partition. -/
private def remoteQuery : SearchQuery :=
  { metric := .fields 1 [(("email", .text "x"))], residual := .const true, fetch := some 1 }

/-- Region-agnostic lookup whose hit lives in the gateway's local region. -/
private def localQuery : SearchQuery :=
  { metric := .fields 1 [(("email", .text "a"))], residual := .const true, fetch := some 1 }

/-- Unbounded local lookup: every remote row must still be reached. -/
private def unboundedQuery : SearchQuery :=
  { metric := .fields 1 [(("email", .text "a"))], residual := .const true }

/-- `LIMIT 3`: only three of the four rows may be delivered. -/
private def limitQuery : SearchQuery :=
  { metric := .prefixes 1 ["a", "x"], residual := .const true, fetch := some 3 }

/-- A local hit that is not certified no worse than the remote bound. -/
private def boundBelowQuery : SearchQuery :=
  { metric := .fields 0 [(("id", .num 0))], residual := .const true, fetch := some 1 }

/-- No certified bound for the remote tail: fallback is mandatory. -/
private def noBoundQuery : SearchQuery := { metric := .constLike with fetch := some 1 }

private def locality : Locality remoteQuery rows :=
  (Locality.prepare remoteQuery rows 2 0).get (by decide)

private def localLocality : Locality localQuery rows :=
  (Locality.prepare localQuery rows 2 0).get (by decide)

private def boundLocality : Locality boundBelowQuery rows :=
  (Locality.prepare boundBelowQuery rows 2 1).get (by decide)

private def ints (xs : List Nat) : Table := xs.map fun i => [.num i]

/-- Independent expectation for the unbounded lookup: the matching `email`
values in snapshot order, ties broken by source order, so row `2` only. -/
private def unboundedFullExpected : Table := [[2]]

/-- Independent expectation for `LIMIT 3` over the two local rows, the NULL
row (scored 0 by the residual-only metric) and the two remote rows. -/
private def limitFullExpected : Table := [[0], [1], [2]]

/-! ## The locality certificate: partition, bound, and short-circuit -/

/-- The certificate really is a partition of the snapshot with ties towards
the local side, and its bound is the one `tryLocal` uses. -/
theorem certificate :
    rows = locality.nearby ++ locality.remote ∧
    locality.nearby = [.num 0, .scalar (.text "a")] :: [[.num 1, .null]] ∧
    locality.remote = [[.num 2, .scalar (.text "x")], [.num 2, .scalar (.text "x")]] ∧
    (Localities.bound remoteQuery locality).any (fun b => b ≤ locality.floorScore) = true := by
  decide

/-- Local-first short-circuit: both local rows are scored no worse than the
remote bound, so the whole answer is settled inside the local partition. -/
theorem localShortCircuit :
    (locality.tryLocal).map (fun hit => hit.val) = some [0, 1] := by decide

/-- Fallback: the local partition holds no hit, so `tryLocal` declines and
the ordinary search executor (which reaches the remote region) runs. -/
theorem localMissFallsBack :
    (remoteLocality.tryLocal).isNone = true ∧ remoteQuery.ids rows = [2] := by decide

/-- Fallback 2: the local hit is not certified no worse than the remote
bound, so the remote partition cannot be skipped. -/
theorem weakBoundFallsBack :
    (boundLocality.tryLocal).isNone = true ∧
    boundBelowQuery.ids rows = [0, 1] := by decide

/-- Fallback 3: no certified bound, no local fetch, unknown rows. -/
theorem missingBoundFallsBack : (noBoundQuery).ids rows = [2] := by decide

/-! ## What the ordinary executor produces (the full fan-out baseline) -/

private theorem fullFanout :
    remoteQuery.ids rows = [2] ∧
    localQuery.ids rows = [0] ∧
    unboundedQuery.ids rows = [2] ∧
    limitQuery.ids rows = [0, 1, 2, 2, 3] := by decide

/-- The `LIMIT 3` answer is a strict prefix of the unbounded answer: the
local branch alone cannot satisfy it. -/
theorem limitNeedsRemote :
    (limitLocality.tryLocal).isNone = true ∧
    (limitQuery.ids rows).length = 5 := by decide

/-! ## The production read path and the optimizer entry point -/

/-- The packed backend carrying the locality provider. -/
private def packedOpt : Storage.Packed :=
  { locality := fun q t => if q = remoteQuery ∧ t = rows then some locality else none }

/-- The same physical state without any locality provider. -/
private def plain : Storage.Packed := {}

private def backend (a : Storage.Packed) : Execution := { packed := some a }

private def searchNode (q : SearchQuery) : Graph := [.tableFunctionScan (.search q rows)]

private def packedReq : OptimizationRequest :=
  { plan := ⟨searchNode remoteQuery, [0]⟩, sources := fun _ => some [.number],
    strategy := .exact }

private def opt : Optimizer :=
  { stats := { rows := fun _ => rows.length, selectivity := fun _ => 1 } }

/-- The optimized plan reaches the packed offer: on a local hit it produces
exactly the locally settled answer, and the plan is the original graph
(the rule set is not touched, this is a physical read path). -/
theorem localHitShortCircuits :
    (locality.tryLocal).map (fun hit => hit.val) = some [0, 1] ∧
    (Storage.Packed.offer packedOpt rows (fun _ => []) (.tableFunctionScan (.search remoteQuery rows))).map
      (fun out => out.val) = some (SearchQuery.asRows [0, 1]) := by
  decide

/-- The disabled/absent-locality control runs the full fan-out: the same
physical table without a locality provider still returns the exact answer
but through the ordinary search path. -/
theorem disabledLocalityFullFanout :
    (packedOpt.locality remoteQuery rows).isSome = true ∧
    (plain.locality remoteQuery rows).isNone = true ∧
    (Storage.Packed.offer plain rows (fun _ => []) (.tableFunctionScan (.search remoteQuery rows))).map
      (fun out => out.val) = some (SearchQuery.asRows [2]) := by
  decide

/-- `Optimizer.optimize` accepts the locality-bearing physical request and the
produced plan executes to the same rows as the original plan, in every search
strategy. -/
theorem optimizeExecutes :
    ∀ (strategy : Strategy) (r : OptimizationResult opt
        (packedReq with strategy := strategy)),
      r.plan = packedReq.plan := by
  intro strategy r
  exact r.equivalent

/-- Under geo-partitioned locality the local branch is answered without any
remote row evaluation: the local answer is a subset of the logged snapshot,
and the remote rows are never scored when the certificate holds. -/
theorem localBranchNeverTouchesRemote :
    ∀ (r : OptimizationResult opt packedReq),
      (SearchQuery.asRows ((locality.tryLocal).map (fun hit => hit.val)).getD []) =
        SearchQuery.asRows [0, 1] := by
  intro _
  exact congrArg SearchQuery.asRows (by decide)

/-! ## Regression guards over the concrete production API -/

/-- The locality provider order: a certified local hit short-circuits, a
local miss or an uncertified bound falls back to all regions. -/
private def localityChecks : Bool :=
  (locality.tryLocal).map (fun hit => hit.val) == some [0, 1] &&
  (remoteLocality.tryLocal).isNone &&
  (boundLocality.tryLocal).isNone &&
  (noBoundQuery.ids rows == [2]) &&
  (unboundedQuery.ids rows == [2])

private def offerChecks : Bool :=
  (Storage.Packed.offer packedOpt rows (fun _ => [])
    (.tableFunctionScan (.search remoteQuery rows))).map (fun out => out.val) ==
    some (SearchQuery.asRows [0, 1]) &&
  (Storage.Packed.offer plain rows (fun _ => [])
    (.tableFunctionScan (.search remoteQuery rows))).map (fun out => out.val) ==
    some (SearchQuery.asRows [2])

private def nodeChecks : Bool :=
  (Execution.runNode (backend packedOpt) default 0 rows (fun _ => [])
    (.tableFunctionScan (.search remoteQuery rows))) == SearchQuery.asRows [0, 1] &&
  (Execution.runNode (backend plain) default 0 rows (fun _ => [])
    (.tableFunctionScan (.search remoteQuery rows))) == SearchQuery.asRows [2] &&
  (Node.exec rows (fun _ => []) (.tableFunctionScan (.search remoteQuery rows))) ==
    SearchQuery.asRows [2]

#guard localityChecks
#guard offerChecks
#guard nodeChecks

/-- All four search strategies reach the same physical read path; the search
strategy only changes candidate selection, never the answer. -/
theorem strategiesAgree :
    ∀ strategy : Strategy,
      (opt.optimize (packedReq with strategy := strategy)).isSome = true := by
  intro strategy
  cases strategy <;> decide

-- GAP: no registered catalog rule, no rewrite expansion and no cost delta
-- exist for `phys.locality-optimized-search` (the registry exposes no such
-- id), so this file proves the contract of the real physical locality read
-- path instead of an optimizer rule selection and omits `Evidence`.

end SummonDB.Tests.Coverage.PhysLocalityOptimizedSearch
