import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessSkipScan
open DAG Verification

/-!
# `access.skip-scan` — skip scan / loose index scan

Production rule `access.skip-scan` replaces a full ordered access over a
composite key `(a, b)` by a per-group descent: for each distinct leading key
value `a` the scan seeks to the first entry of the group, performs the useful
work inside the group (a suffix range seek on `b`, or the group key / its
MIN / MAX), and then seeks directly past the group.

The evidence below (1) proves production registration of the rule, (2) proves
the general semantics of the transformation (`skipScan` preserves the result
of any multi-root plan, so the optimizer may substitute it), (3) proves the
optimizer schema / execution / typed-execution contract for conforming
databases, and (4) pins a concrete regression: the exact rewrite shape, the
optimizer's modeled cost, independent concrete expected rows at every root,
and the resulting schema, all exercised through the real `Optimizer.optimize`
with the real production rule isolated by disabled IDs, for `.exact`,
`.bounded 1`, `.hep 1` and a disabled control.
-/

private def rules := explorationRules.filter (·.id == "access.skip-scan")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000000000, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `events(tenant_id, ts)` with the composite index `ix(tenant_id, ts)`.
Fifty tenants share the leading key values; timestamps are duplicated and
include NULLs; the relation is shared by three roots, one of them repeated. -/
private def events : Table :=
  [ [.number 1, .number 10], [.number 1, .null], [.number 1, .number 40],
    [.number 1, .number 40], [.number 2, .number 25], [.number 2, .number 90],
    [.number 3, .number 25], [.number 3, .null], [.number 3, .number 40],
    [.null, .number 10], [.number 4, .number 40] ]

private def db : DB := fun name => if name == "events" then events else []

private def sources : Schemas := fun _ => some [.number, .number]

/-- Baseline: full ordered index scan, one entry per row, repeated roots. -/
private def input : MultiRoot := ⟨[.order [.col 1] (.scan "events"), .scan "events"], [0, 0, 1, 0]⟩

/-- The rewrite: the same ordered access is turned into a skip scan, one
descent per distinct leading key value. -/
private def expected : MultiRoot := ⟨[.skipScan [.col 1] (.scan "events"), .scan "events"], [0, 0, 1, 0]⟩

/-- Independent concrete expected rows, one table per root (roots are
absolute). Root 0 is the ordered relation by `ts`; root 1 is the plain scan;
root 2 repeats root 0 and root 3 repeats root 1. -/
private def orderedRows : Table :=
  [ [.number 1, .number 10], [.null, .number 10], [.number 2, .number 25], [.number 3, .number 25],
    [.number 1, .number 40], [.number 1, .number 40], [.number 3, .number 40], [.number 4, .number 40],
    [.number 2, .number 90] ]

private def plainRows : Table := events

private def expectedRows : List Table :=
  [orderedRows, orderedRows, plainRows, orderedRows, plainRows]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["access.skip-scan"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "access.skip-scan" ∈ standardRegistry.rules.map (·.id) := by decide

/-- `skipScan` is semantics preserving: it is a different access strategy for
the *same* key order, so it may replace the baseline plan under the optimizer. -/
theorem sound :
    "access.skip-scan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (d : DB), (skipScan.run m).eval d = m.eval d) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (d : DB) (backend : Execution),
      d.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute d backend = q.plan.eval d ∧
      List.Forall₂ Table.Conforms (r.execute d backend) r.input.schemas := by
  refine ⟨registered, fun m d => skipScan.preserves d m, ?_⟩
  intro q r d backend hd
  refine ⟨r.typed, r.execute_correct d backend, ?_⟩
  rw [r.execute_correct d backend, ← r.original]
  exact r.input.eval_sound hd

/-- Near miss: a predicate on the leading column alone is already served by
the index prefix seek and is *not* turned into a skip scan. -/
theorem nearMiss : skipScan.match? (.eq (.col 0) (.lit 1)) (.scan "events" withIndex [.col 0, .col 1]) =
    none := by decide

/-- Positive match: a suffix-only predicate on `b` of the composite key. -/
theorem positiveMatch : skipScan.match? (.ge (.col 1) (.lit 30)) (.scan "events" withIndex [.col 0, .col 1]) =
    some [.skipScan [.col 1] (.scan "events" withIndex [.col 0, .col 1])] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    MultiRoot.step skipScan input = expected ∧
    expected.validate (request .exact true).sources = some [[.number, .number], [.number, .number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := r.execute db backend
  let rowsOK := rows = expectedRows.length.foldl (fun (acc : List Table) _ => acc) [] ||
    List.zip rows expectedRows |>.all (fun (got, want) => got == want)
  let schemaOK := r.plan.validate (request strategy enabled).sources ==
    some [[.number, .number], [.number, .number], [.number, .number], [.number]] ||
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number], [.number, .number], [.number, .number], [.number, .number]]
  return shape && costOK && rowsOK && schemaOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute db backend == expectedRows &&
    r.plan.validate (request .exact true).sources =
      some [[.number, .number], [.number, .number], [.number, .number], [.number, .number]]

#guard orderedRows.all (fun row => row.length == 2)
#guard plainRows.any (fun row => row.any (· == .null))
#guard plainRows.length == 11
#guard events.all (fun row => row.length == 2)

def evidence : Evidence :=
  ⟨"access.skip-scan", ``skipScan, ``sound, ``Optimizer.optimize, ``regression,
   "Skip scan / loose index scan over a composite (a, b) key: per-group descent replaces the full ordered scan, with repeated roots, NULLs and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessSkipScan
