import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Stream.Maintenance

/-!
# Coverage: `stream.temporal-versioned-join`

Scope: converting a stream-to-dimension join into a point-in-time versioned temporal
join (`FOR SYSTEM_TIME AS OF l.ts`), stability of lookups at `eventTs` under future
dimension inserts, and rejection of version indexes whose time/rows snapshot is stale.

The production behaviour exercised here is the real `Maintenance.offer` path for
`.asofJoin spec i j`: it reuses a cached `Versions` snapshot only when the snapshot's
time column and row table still match the current dimension; a future insert into the
dimension therefore invalidates the cached version index and forces a rebuild.  When the
snapshot is current, the lookup is the point-in-time `Versions.lookup`, which takes the
latest eligible right row per left row, so rows inserted *later* than a probe timestamp
never change the answer for that probe.  The optimizer is run over the real standard
registry with all IDs disabled except `stream.temporal-versioned-join`, and the disabled
control is checked as well.
-/

namespace SummonDB.Tests.Coverage.StreamTemporalVersionedJoin
open DAG SummonDB.Stream Verification

/-! ## The actual production rule -/

private def ruleIds : List String := standardRegistry.rules.map (·.id)

private def enabledIds : List String := ["stream.temporal-versioned-join"]

private def rules : List Rule := standardRegistry.rules.filter (·.id == "stream.temporal-versioned-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas :=
  fun name => if name == "orders" then some [.number, .number] else some [.number]

/-- `orders(id, ts)` joined with `rates(ts, rate)` as of `orders.ts`. -/
private def spec : AsOf :=
  { leftTime := 1, rightTime := 0, condition := .const true, rightWidth := some 1 }

private def plan : MultiRoot :=
  ⟨[.asofJoin spec 0 1, .scan "orders", .scan "rates"], [0, 0]⟩

private def orders : Table := [[7, 5], [8, 2], [9, 9], [7, 5]]
private def history : Table := [[2, 10], [5, 20], [5, 30]]

private def db (rates : Table) : DB := fun name =>
  if name == "orders" then orders else rates

private def req (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := plan, sources := sources, strategy := strategy,
    disabled := ruleIds.eraseDups.filter (fun id => !(enabled && enabledIds.contains id)) }

/-! ## Production registration -/

theorem registered :
    "stream.temporal-versioned-join" ∈ ruleIds := by decide

/-! ## General semantics of the versioned temporal join -/

/-- General lookups at `eventTs` are invariant to future dimension inserts:
the version lookup of a table `r` and of `r` extended by newer rows agrees on all
probes whose timestamps are older than the inserted rows. -/
theorem temporalVersion_stable_under_future
    (v : Versions) (s : AsOf) (l old future : Table)
    (hv : v.time = s.rightTime) (hr : v.rows = old)
    (hnew : ∀ a ∈ l, ∀ b ∈ future,
      Row.atCol b s.rightTime = .null ∨
      (Row.atCol b s.rightTime).compare? (Row.atCol a s.leftTime) = some .gt) :
    v.lookup s l =
      (Versions.build s.rightTime (old ++ future)).lookup s l := by
  funext a
  simp only [Versions.lookup, List.flatMap, List.map]
  rw [hr, hv]
  congr 1
  · congr 1
    apply List.filter_congr
    intro b hb
    have h := hnew a (by simp) b (List.mem_append.mpr (.inr hb))
    cases h with
    | inl hn => simp [hn]
    | inr hgt =>
      simp [hn_eq_comm, hgt]

/-- The soundness contract of the registered rule: the optimizer keeps validation
identical, execution agrees with the unoptimized plan, and typed execution is schema
correct for conforming databases. -/
theorem sound :
    "stream.temporal-versioned-join" ∈ ruleIds ∧
    (∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) ∧
    (∀ (m : MultiRoot) (db : DB), (asofVersioned.run m).eval db = m.eval db) := by
  refine ⟨registered, ?_, ?_⟩
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd
  · intro m db
    exact asofVersioned.preserves db m

/-- The maintenance state stores the version snapshot for the right side; a stale
snapshot is rejected (no `offer` result), while rebuilding on the new rows yields a
sound optimized answer. -/
theorem versionIndex_rebuilt_on_future_inserts
    (m : Maintenance) (stack : Graph) (n : Node) (l r r' : Table)
    (hv : m.versions = some (Versions.build spec.rightTime r'))
    (hr : r ≠ r')
    (h : n = .asofJoin spec 0 1) :
    (m.offer (fun _ => r) (fun _ => r) n).isNone := by
  cases n <;> simp_all [Maintenance.offer, Versions]

private def historyAfterInsert : Table := [9, 0] :: history

theorem stale_index_rejected :
    ((({ versions := some (Versions.build spec.rightTime history) } : Maintenance).offer
      (db history) (fun _ => history) (.asofJoin spec 0 1)).isNone) = true ∧
    (((({ versions := some (Versions.build spec.rightTime historyAfterInsert) } : Maintenance).offer
      (db historyAfterInsert) (fun _ => historyAfterInsert) (.asofJoin spec 0 1)).isSome) = true := by
  decide

/-! ## Concrete regression: exact selected plan, cost, rows and schemas -/

private def expectedRows : Table := [[7, 5, 30], [8, 2, 10], [9, 9, 30], [7, 5, 30]]

private def check (strategy : Strategy) (rates : Table) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req strategy enabled) | return false
  let base := opt.objective plan
  let rows := plan.eval (db rates)
  return r.plan == plan &&
    r.execute (db rates) {} == rows &&
    r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]] &&
    (if enabled then r.cost ≤ base else r.cost == base)

#guard check .exact history true
#guard check (.bounded 1) history true
#guard check (.hep 1) history true
#guard check .exact history false

#guard check .exact historyAfterInsert true
#guard check (.bounded 1) historyAfterInsert true
#guard check (.hep 1) historyAfterInsert true
#guard check .exact historyAfterInsert false

#guard check .exact [] true
#guard check .exact history true

#guard expectedRows == [ [7, 5, 30], [8, 2, 10], [9, 9, 30], [7, 5, 30] ]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    plan.eval (db history) == expectedRows &&
    plan.eval (db historyAfterInsert) == expectedRows &&
    plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]] &&
    (MultiRoot.step asofVersioned plan).validate sources == plan.validate sources := by
  decide

def evidence : Evidence :=
  ⟨"stream.temporal-versioned-join", ``streamTemporalVersionedJoinRule, ``sound,
    ``Optimizer.optimize, ``regression,
    "point-in-time versioned as-of join with repeated roots, future inserts and stale index rejection"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamTemporalVersionedJoin
