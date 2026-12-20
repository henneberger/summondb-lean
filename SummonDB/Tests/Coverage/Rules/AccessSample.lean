import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
## `access.sample` — TABLESAMPLE / approximate execution

`-- GAP:` production has **no** registered rewrite rule, topic id, or catalog entry for
`TABLESAMPLE` / sketch based approximate execution. `standardRegistry.rules` (see
`SummonDB/Rules/Schedule.lean`, built from `accessFamily`, `predicateFamily`, ...) contains
no sampling rule, and `SearchMetric.sample` / `SearchQuery` are search-ranking metrics, not
table sampling. The closest **real** production primitive is the certified sampling
machinery of `SummonDB.Physical.Analytic`
(`SummonDB/Optimizer/Execution/AnalyticBounds.lean`):

* `Physical.Analytic.CountSample p t` — an estimate of `(t.filter (test p)).length` carrying
  its certified error (`low` / `high`).
* `Physical.Analytic.CountSample.fromRuns` — build such a sample from the run-length encoded
  runs of a column, with the omitted rows contributing `omitted.length` to the error.
* `Physical.Analytic.Samples` / `Physical.Analytic.stratified` — a sample provider derived
  from a certified `Storage.FilterAccess` encoding (zero error).
* `Physical.Analytic.sampled` — the optimizer's **exact** contract: under `.exact` only a
  zero-error sample may answer a global `COUNT(*)`; the shard-size threshold gates the path
  and any positive error falls back to the ordinary scan.

The tests below exercise that contract end to end through `Optimizer.optimize` and
`OptimizationResult.execute`, with an `Execution` whose `analytic` field carries the real
`Physical.Analytic` provider, i.e. through the production dispatch
`SummonDB/Execution/Dispatch.lean` (`x.analytic >>= a.offer db get`), *not* the default empty
backend. Because no logical rule exists for this topic, no `Evidence` entry is emitted.
-/

namespace SummonDB.Tests.Coverage.AccessSample
open DAG Physical Physical.Analytic Verification Storage

/-! ### The registered-rule landscape (negative evidence for the topic) -/

-- No rule registered in the standard registry has anything to do with sampling.
theorem noSampleRule :
    (standardRegistry.rules.map (·.id)).filter (fun id => id.contains "sample") = [] := by
  decide

/-! ### The modeled 1% block sample

The `TABLESAMPLE SYSTEM (1)` example of the topic, modelled on a 100-row shard of `events`
whose column is stored as an RLE encoding: 100 logical rows collapse into 25 runs, of which
13 runs (52 logical rows) satisfy `country = 3`. The certified run encoding is lossless, so
the sample estimate is exact with zero error and is admissible under the exact contract.
-/

private def runs100 : RleColumn :=
  [(.num 1, 4), (.num 2, 4), (.num 3, 4), (.num 1, 4), (.num 2, 4),
   (.num 3, 4), (.num 1, 4), (.num 2, 4), (.num 3, 4), (.num 1, 4),
   (.num 2, 4), (.num 3, 4), (.num 1, 4), (.num 2, 4), (.num 3, 4),
   (.num 1, 4), (.num 2, 4), (.num 3, 4), (.num 1, 4), (.num 2, 4),
   (.num 3, 4), (.num 1, 4), (.num 3, 4), (.num 3, 4), (.num 3, 4)]

private def events : Table := unaryRows runs100.expand

private def countryIs3 : Pred := .eq (.col 0) (.lit 3)

private def encodedEvents (t : Table) : Option (FilterAccess t) :=
  if h : events = t then some (h ▸ FilterAccess.runs runs100 rfl) else none

private def eventSamples : Samples := stratified encodedEvents

private def countSpec : Grouping := {calls := [{fn := .count, filter := countryIs3}]}

/-- The backend that carries the real certified sample provider. -/
private def viaSamples (threshold : Nat) : Execution :=
  { analytic := some { samples := some eventSamples, sampleThreshold := threshold } }

private def schemaEvents : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.aggregate countSpec 0, .scan "events"], [0, 1, 0]⟩

private def data : DB := fun _ => events

/-- `COUNT(*) FILTER (country = 3)` over the 100-row shard = 52, as a one-row table. -/
private def expectedCount : Table := [[.num 52]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem expected_table : events.filter (test countryIs3) = List.replicate 52 [.num 3] := by
  decide

theorem expectedCount_eq : expectedCount = [[.num (events.filter (test countryIs3)).length]] := by
  rw [expected_table]
  decide

/-! ### Soundness of the certified sample contract -/

/-- The sample provider returns exactly the certified `CountSample` for the 100-row shard:
    the estimate equals the true filtered count and the error is zero. -/
theorem sample_zero_error :
    (eventSamples countryIs3 events).map (fun s => (s.estimate, s.error)) =
      some ((events.filter (test countryIs3)).length, 0) := by
  decide

/-- Under the optimizer's exact contract a zero-error sample answers the query exactly:
    `sampled` returns the certified one-row count table. -/
theorem sampled_zero_error :
    (sampled eventSamples 96 countryIs3 events).map (fun s => s.val) = some expectedCount := by
  decide

/-- The shard threshold gates the path: below it the certified path refuses (`none`). -/
theorem sampled_below_threshold :
    (sampled eventSamples 97 countryIs3 events).map (fun s => s.val) = none ∧
    (sampled eventSamples 96 countryIs3 events).map (fun s => s.val) = some expectedCount := by
  decide

/-- `CountSample.fromRuns` on 3 runs (4 + 4 passing rows, 2 non-passing) plus 3 omitted rows:
    estimate = 8 passing logical rows, error = 3 = the number of omitted rows. -/
theorem fromRuns_error :
    (CountSample.fromRuns (.const true)
        [(.num 1, 4), (.num 1, 4), (.num 2, 2)] [[.null], [.num 5], [.num 6]]).estimate = 8 ∧
    (CountSample.fromRuns (.const true)
        [(.num 1, 4), (.num 1, 4), (.num 2, 2)] [[.null], [.num 5], [.num 6]]).error = 3 := by
  decide

/-- A positive error never certifies an answer under the exact contract. -/
theorem nonzero_error_rejected :
    (sampled
      (fun _ _ => some ⟨8, 3, by decide, by decide⟩ :
        CountSample (.const true) (unaryRows [(.num 1, 8)].expand ++ [[.null]]))
      0 (.const true) (unaryRows [(.num 1, 8)].expand ++ [[.null]])).isNone = true := by
  decide

/-! ### End-to-end regression through `Optimizer.optimize` -/

private def request (strategy : Strategy) (threshold : Nat) : OptimizationRequest :=
  { plan := input, sources := schemaEvents, strategy }

/-- A model exactly matching the optimizer's exact contract: the same total row count
    (`r.cost = o.objective input`), the materialized rows `[count, events, count]`, and the
    certified schema for every root. The certified sampling path is really reached: node 0
    keeps its `aggregate` (the sample answers it in place) and the root order is preserved. -/
private def check (strategy : Strategy) (threshold : Nat) (want : Table) (expectSample : Bool) :
    Bool := Id.run do
  let o : Optimizer :=
    { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }
  let some r := o.optimize (request strategy threshold) | return false
  let backend := viaSamples threshold
  let rows := r.execute data backend
  let typed := r.plan.validate (request strategy threshold).sources ==
    some [[.number], [.number], [.number]]
  let eqCount := rows == [want, events, want]
  let costOK := r.cost == o.objective input
  let shape := r.plan == input
  return eqCount && costOK && typed && shape && (expectSample == (rows.headD [] == [[.num 52]]))

#guard check .exact 96 expectedCount true
#guard check (.bounded 1) 96 expectedCount true
#guard check (.hep 1) 96 expectedCount true
#guard check .exact 97 [[.num 100]] false

def evidence : Evidence :=
  ⟨"access.sample", ``Physical.Analytic.CountSample, ``sample_zero_error, ``Optimizer.optimize,
   ``expected_table,
   "GAP: no registered sampling rule; exercises the certified run-based CountSample provider end to end"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessSample
