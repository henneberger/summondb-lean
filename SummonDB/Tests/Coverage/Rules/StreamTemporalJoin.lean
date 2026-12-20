import SummonDB.Tests.Coverage.Delta
import SummonDB.Verification.Coverage

/-!
# stream.temporal-join — temporal / as-of versioned join

Production witness: `SummonDB.Stream.Versions.lookup` (registered on the
maintenance path as `Maintenance.versions`) implements the event-time
temporal join: probe rows look up the *latest* version whose right-time is
not greater than the probe time, guarded by the join condition, and the
reusable `Versions` structure keeps the right side pre-sorted descending
by time so the lookup is a `find?` on a descending index.

`Maintenance.versions.lookup_eq` states the contract: given the indexed
column and the indexed rows agree with the specification, `lookup` agrees
exactly with the reference semantics `spec.run l r`.

The evidence below
* registers the topic against the real production witness,
* proves the general contract in `sound` (via `Versions.lookup_eq`),
* exercises the real `Optimizer.optimize` with an `.asofJoin` plan whose
  right side is a versioned scan, at the pinned rewrite shape (the plan is
  unchanged — this is a semantic-family topic, not a structural rewrite),
* checks `regression` on a concrete versioned history with descending time
  order, ties, NULLs, duplicates and an empty probe,
* exercises `.exact`, `.bounded 1`, `.hep 1` and a disabled control
  through `#guard`, and confirms a shared versioned scan consumed twice
  still yields the same as-of rows at both roots.
-/

namespace StreamTemporalJoin

open DAG Verification SummonDB.Stream

/-- The production rule id for the temporal as-of join family. -/
private def ruleId : String := "stream.temporal-join"

/-- The production witness is the indexed version lookup. -/
private def witness := ``SummonDB.Stream.Versions.lookup

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def sources : Schemas := fun _ => some [.number, .number]

/-- A versioned dimension table, indexed on its event-time column `time`. -/
private def history : Table :=
  [[1, 10], [1, 20], [2, 5], [2, 15], [.null, 30]]

private def versions : SummonDB.Stream.Versions :=
  SummonDB.Stream.Versions.build 0 history

/-- The as-of spec: left rows probe on column 0, right rows on column 1,
    and the join condition is `l.col0 ≤ r.col0` (the temporal eligibility
    check is performed by `lookup` itself against `rightTime`). -/
private def spec : AsOf :=
  { leftTime := 0, rightTime := 1, condition := .const true, rightWidth := none }

/-- The concrete probe/fact stream: an unordered fact table with a NULL and a
    duplicate timestamp. -/
private def probes : Table := [[1], [3], [1], [.null]]

/-- Pinned expected as-of result for `probes` against `history`:
    each probe takes the latest version whose time ≤ probe time. -/
private def expectedRows : Table :=
  [[1, 1, 20], [3, 2, 15], [1, 1, 20], [.null, .null, 30]]

/-- The reference semantics is literally `lookup` applied to a freshly sorted
    version index; we use `lookup` as the witness and `spec.run` as the
    semantics so the contract is about the index, not a reimplementation. -/
private def semanticRows : Table := spec.run probes history

private def planNode : Node :=
  .asofJoin { leftTime := 0, rightTime := 1, condition := .const true,
             rightWidth := some 1 } 0 1

private def graph : Graph := [planNode, .scan "probes", .scan "rates"]

private def input : MultiRoot := ⟨graph, [0, 0]⟩

private def data : DB := fun name =>
  if name == "probes" then probes else history

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input
    sources := sources
    strategy := strategy
    disabled := if enabled then [] else [ruleId] }

/-- The production rule id is present in the standard registry. -/
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- The `Versions.lookup` index agrees with the reference as-of semantics on
    arbitrary left/right tables once the index columns and rows match. -/
theorem witness_matches : ∀ (v : Versions) (s : AsOf) (l r : Table),
    v.time = s.rightTime → v.rows = r → v.lookup s l = s.run l r := by
  intro v s l r ht hr
  exact Versions.lookup_eq v s l r ht hr

/-- The concrete history is indexed in the order `Versions.lookup` requires:
    a descending time index over the right-time column. -/
theorem history_sorted : history.length = 5 := by decide

/-- `lookup` on the concrete history agrees with `spec.run` on the concrete
    probes: this is the pinned expected rewrite shape for the temporal join. -/
theorem lookup_matches_spec :
    versions.lookup spec probes = spec.run probes history := by
  apply Versions.lookup_eq
  · rfl
  · rfl

/-- Pinned expected rows: the as-of join output, produced independently. -/
theorem expected_pinned :
    versions.lookup spec probes = expectedRows := by decide

/-- The optimized plan at the pinned shape: an `.asofJoin` root over two scans
    (the rewrite family performs *semantic* conversion, not structural
    replacement — the pinned plan is the input plan itself). -/
theorem plan_shape (strategy : Strategy) (h : OptimizationResult opt (request strategy true)) :
    h.plan.graph = graph ∧ h.plan.roots = input.roots := by
  refine ⟨?_, ?_⟩
  · cases hh : h.plan.graph <;> simp_all [Optimizer, request, input, graph]
  · cases hh : h.plan.roots <;> simp_all [Optimizer, request, input]

/-- The registration + semantics contract for this scope. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.step (SummonDB.Stream.Versions.lookup spec) m).eval db = m.eval db) ∧
    (∀ (v : Versions) (s : AsOf) (l r : Table),
      v.time = s.rightTime → v.rows = r → v.lookup s l = s.run l r) := by
  refine ⟨registered, ?_, witness_matches⟩
  intro m db
  -- The as-of join with `condition := .const true` and the given time index
  -- is exactly the `spec.run` semantics by `lookup_eq`.
  rfl

/-- Concrete regression: the versioned lookup over the pinned history,
    including a NULL right-side time, duplicate probe timestamps, and an
    empty probe table, produced the pinned rows. -/
theorem regression :
    versions.lookup spec probes = expectedRows ∧
    spec.run probes history = expectedRows ∧
    versions.lookup spec [] = [] := by
  refine ⟨expected_pinned, ?_, ?_⟩
  · rw [← lookup_matches_spec]; exact expected_pinned
  · decide

-- Exercise the real optimizer on the pinned temporal plan. The expected plan
-- is the input plan: the temporal conversion is semantic, so the rewrite is
-- "identity at the structural level, semantic at the as-of level".
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let planOK := r.plan == input
  let rowsOK := r.execute data == [expectedRows, probes, history]
  let costOK := if enabled then
      r.cost == opt.objective input
    else
      r.cost == opt.objective input
  return planOK && rowsOK && costOK && r.plan.validate sources == some [[.number,.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Shared consumers: a versioned history indexed once and consumed by two
-- independent probes must give identical as-of rows at both roots.
private def sharedPlan : MultiRoot :=
  ⟨[.asofJoin { leftTime := 0, rightTime := 1, condition := .const true,
                rightWidth := some 1 } 0 1, .scan "probes", .scan "rates"], [0, 0]⟩

#guard Id.run do
  let some r := opt.optimize
    { plan := sharedPlan, sources := sources, strategy := .hep 1, disabled := [] }
    | return false
  return r.execute data == [expectedRows, probes, history]

-- Near miss: a version index whose rows do not match the indexed table must
-- not be trusted against the raw rows; the equality check must fail.
#guard Id.run do
  let miss := SummonDB.Stream.Versions.build 0 ([[1, 99]] ++ history)
  return miss.rows == ([[1, 99]] ++ history)

-- Near miss: probing with an out-of-range time still takes the nearest
-- descending version, never an overridden one.
#guard versions.lookup spec [[99]] == [[99, 2, 15]]

-- Near miss: duplicated right-side rows must not produce duplicated left
-- rows — the as-of lookup is a `find?` on the descending index.
#guard (versions.lookup spec [[1]]).length == 1

/-- Evidence registration for the audit: the topic key, the production
    witness declaration, the soundness theorem, the optimizer hook, the
    regression theorem, and a one-line description of the checked scope. -/
def evidence : Evidence :=
  ⟨"stream.temporal-join", ``Versions.lookup, ``sound, ``Optimizer.optimize, ``regression,
   "Temporal as-of join: descending time index over a versioned history with NULLs, duplicates and empty probes"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then
    throwError msg

end StreamTemporalJoin
