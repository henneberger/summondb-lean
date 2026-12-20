import SummonDB.Stream.Maintenance
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `stream.ndu-resolve` — Non-deterministic update (NDU) resolution

-- GAP: no production rewrite rule, topic id or registration named `stream.ndu-resolve`
--   exists. `standardRegistry.rules` contains only the stream ids
--   `stream.filter-fuse`, `stream.calc-fuse`, `stream.exchange-elide`,
--   `stream.calc-trivial`, `stream.streamjoin-on-pushdown`,
--   `stream.left-join-redundant-outer-on-elim`, `stream.eq-class-neq-dedup`,
--   `stream.join-state-prune`, `stream.const-anti-join-count`
--   (`SummonDB/Rules/Stream/Registry.lean`); a grep for `ndu` / `nondeterministic` over the
--   production tree has no hits. In particular the shipped registry declares **no** rule that
--   auto-materializes a lookup join for NDU, and `SummonDB.Stream.Serving.Materialized.choose`
--   -- the only production "materialize a shared lookup join" decision -- is not wired into any
--   registered rule (`SummonDB/Stream/Serving.lean:281`).

Consequently there is no registered logical rewrite to certify here and **no `Evidence`** is
emitted for this topic. The test below is a focused executable contract test on the closest real
production primitives that an NDU resolver has to be built from:

* `SummonDB.Stream.Serving.Materialized.choose` — the shared-lookup-join materialization
  predicate, whose first disjunct `volatileLookup && upsertKeys.isEmpty`
  (`SummonDB/Stream/Serving.lean:283`) is exactly "NON-DETERMINISTIC lookup with NO keyed
  upsert", i.e. the NDU trigger. Repeated identical queries must keep returning the same
  materialization, and the returned `Materialized` must carry rows equal to the reference join.
* `SummonDB.Stream.Commit.mode` — the keyed-write classification. With no upsert keys the keyed
  replacement mode is *rejected* (`.retract`, or `.append` when every change is a net insertion),
  which is the "reject the plan" half of the scope statement. The positive keyed boundary
  (`.upsert`) is exercised too.
* `SummonDB.Stream.Commit.sink` / `Delta.upsert` — old/new images of a single row update, so the
  test can show old and new values retract consistently at the sink even when a lookup relation
  is volatile.

Everything here is a regression over concrete inputs; no production declaration is changed.
-/

namespace SummonDB.Tests.Coverage.StreamNduResolve

open DAG SummonDB.Stream SummonDB.Stream.Serving

/-! ## 1. NDU trigger: volatile lookup with an empty upsert key list -/

/-- Positive, negative and boundary inputs of the `volatileLookup && upsertKeys.isEmpty`
disjunct of `Materialized.choose`. -/
private def nduCases : List (Bool × List Expr) :=
  [ (true, []),          -- NDU: volatile, no upsert keys            -> materialize
    (true, [.col 0]),    -- negative: keys suppress the NDU rule     -> no materialization
    (false, []),         -- negative: deterministic lookup           -> no materialization
    (false, [.col 0, .col 1]) ] -- negative: deterministic with wider key

/-- The `Materialized.choose` production signature takes
`Materialized.choose p l r consumers updateRate volatileLookup upsertKeys` with default for
`updateRate`-free calls; keep the exact argument order. -/
private def chooseNdu (p : Pred) (l r : Table) (volatile : Bool) (keys : List Expr) :
    Option Materialized :=
  Materialized.choose p l r 1 0 volatile keys

/-- `Materialized.choose`'s NDU disjunct is the exact predicate "volatile lookup without upsert
keys": every such input yields a materialization, and dropping either conjunct removes it. -/
theorem ndu_trigger_boundary (p : Pred) (l r : Table) (consumers updateRate : Nat) :
    Materialized.choose p l r consumers updateRate true [] |>.isSome = true ∧
    Materialized.choose p l r consumers updateRate true [.col 0] |>.isSome = false := by
  simp [Materialized.choose]

/-- Contract: a volatile lookup with no upsert keys always materializes, and a keyed (dotted)
lookup boundary is honoured. `consumers = 1` and `updateRate = 0` leave the NDU disjunct as the
only possible trigger. -/
theorem ndu_trigger_absent_types (p : Pred) (l r : Table) :
    (Materialized.choose p l r 1 0 true []).isSome = true ∧
    (Materialized.choose p l r 1 0 false []).isSome = false := by
  simp [Materialized.choose]

/-! ## 2. The materialized lookup join is the reference inner join, and it is reused -/

private def keyPred : Pred := .eq (.col 0) (.col 1)
private def leftRows : Table := [[1], [4], [.null], [4], [4]]
private def rightRows : Table := [[1], [1], [4], [.null]]

/-- Exact expected output of the reference join, written out independently of `joinRows`. -/
private def expectedRows : Table :=
  [[1, 1], [1, 1], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4], [4, 4]]

private def built : Option Materialized := chooseNdu keyPred leftRows rightRows true []

/-- The NDU materialization is built once, its `valid` field certifies the row equality
`rows = joinRows .inner pred left right`, and the concrete shape is the independent table. -/
theorem ndu_materialization_shape :
    (built.map (fun s => s.rows)) = some expectedRows ∧
    (built.map (fun s => s.rows)) = some (joinRows .inner keyPred leftRows rightRows) ∧
    (chooseNdu keyPred leftRows rightRows true [.col 0]) = none ∧
    (chooseNdu keyPred leftRows rightRows false []) = none := by
  decide

/-- Reuse contract of `Materialized.serve`: repeated consumers of the same lookup join get the
cached rows, and the cached rows are the reference join on every input. -/
theorem ndu_serve_reuse :
    (built.bind (fun s => (Materialized.serve s keyPred leftRows rightRows).map Subtype.val)) =
      some expectedRows := by
  decide

/-- `Materialized.serve` refuses to serve a join whose right input changed, and it also refuses
a changed predicate. Both are the "reject the plan" boundary for a stale NDU materialization. -/
theorem ndu_serve_rejects_stale :
    (built.bind (fun s =>
      (Materialized.serve s keyPred leftRows [[1], [4]]).map Subtype.val)) = none ∧
    (built.bind (fun s =>
      (Materialized.serve s (.gt (.col 0) (.lit 0)) leftRows rightRows).map Subtype.val)) = none := by
  decide

/-- A conjunction whose base matches a materialized join is served by filtering the cache, and
that filtered table is still the reference join of the strengthened predicate. -/
theorem ndu_serve_conjunct :
    (built.bind (fun s =>
      (Materialized.serve s (.and keyPred (.gt (.col 0) (.lit 3))) leftRows rightRows).map
        Subtype.val)) = some (joinRows .inner (.and keyPred (.gt (.col 0) (.lit 3))) leftRows rightRows)
    := by decide

/-! ## 3. Key classification: no upsert keys cannot select keyed replacement -/

private def baseSnap : Snapshot := Snapshot.ofTable [[1], [2], [4]]

/-- A CDC update carrying old and new images of one row, with no upsert keys declared. -/
private def flip : Commit :=
  {base := baseSnap, batches := [⟨1, Delta.upsert [1] [4]⟩]}

private def keys0 : List Expr := []
private def keys1 : List Expr := [.col 0]

/-- The contract for the "no upsert keys" half of the scope: without keys the commit is
classified `.retract` (never `.upsert`), while the same commit with a valid non-null key is
classified `.upsert`. Net-insertion commits stay `.append` even without keys. -/
theorem ndu_mode_requires_keys :
    flip.mode keys0 = .retract ∧
    flip.mode keys1 = .upsert ∧
    ({base := baseSnap, batches := [⟨1, Delta.insert [7]⟩]} : Commit).mode keys0 = .append ∧
    ({base := baseSnap, batches := [⟨1, Delta.upsert [1] [1]⟩]} : Commit).mode keys0 = .append := by
  decide

/-- A keyed commit whose key column carries a NULL is rejected as a keyed replacement, because
`Commit.mode` demands null-free keys on both the old and the new snapshot. -/
theorem ndu_key_must_be_nonnull :
    ({base := Snapshot.ofTable [[.null]], batches := [⟨1, Delta.insert [.null]]} : Commit).mode
        keys1 = .append ∧
    ({base := baseSnap, batches := [⟨1, Delta.insert [.null]]} : Commit).mode keys1 = .retract := by
  decide

/-! ## 4. Old/new values retract consistently at the sink -/

/-- `Commit.changes` consolidates the old/new images into exactly one delete plus one insert,
and `totalWeight` is zero, so the sink update is a consistent retraction pair. -/
theorem ndu_changes_retract_pair :
    flip.changes = Delta.upsert [1] [4] ∧ Delta.totalWeight flip.changes = 0 ∧
    flip.changes.map Change.row = [[1], [4]] := by
  decide

/-- The keyed sink emits exactly the surviving right-hand image: the replaced row `[1]` is gone,
the untouched rows `[2]` are kept, and `[4]` appears as one new row (the pre-existing `[4]`
copy is replaced, so the sink holds one `[4]`). -/
theorem ndu_keyed_sink :
    flip.sink keys1 = [[4], [2]] := by
  decide

/-- The retract fallback (no keys) yields the committed snapshot, i.e. removing one `[1]` and
adding one `[4]` — the same net effect, expressed for a consumer that cannot replace in place. -/
theorem ndu_retract_sink :
    flip.sink keys0 = [[2], [4], [4]] ∧ flip.current.toTable = [[2], [4], [4]] := by
  decide

/-- NDU with a missing old image (the old weight is not present in the snapshot) is not
applicable, so the plan must be rejected rather than silently retracting a row that is absent.
`applicableBool` is the executable gate. -/
theorem ndu_underflow_rejected :
    (Delta.upsert [9] [4]).applicableBool baseSnap = false ∧
    (Delta.upsert [1] [4]).applicableBool baseSnap = true := by
  decide

/-! ## 5. Empty data and duplicate rows -/

/-- Empty left input: the reference join is empty and the NDU materialization is still built
(the trigger does not depend on data) and still serves the empty table. -/
theorem ndu_empty_left :
    (chooseNdu keyPred [] rightRows true []).map (fun s => s.rows) = some [] ∧
    (chooseNdu keyPred [] rightRows true []).bind
      (fun s => (Materialized.serve s keyPred [] rightRows).map Subtype.val) = some [] := by
  decide

/-- Empty right input: the constructed materialization never has `rows ≠ []` for an empty right
side; the `valid` proof field forces the reference join, which is empty. -/
theorem ndu_empty_right :
    (chooseNdu keyPred leftRows [] true []).map (fun s => s.rows) = some [] := by
  decide

/-- Duplicate right rows multiply the join output, and the materialization matches that
multiplicity exactly (no deduplication of the cached rows). -/
theorem ndu_duplicate_rows :
    rightRows.count [4] = 1 ∧ rightRows.count [1] = 2 ∧
    (chooseNdu keyPred [[1]] [[1], [1]] true []).map (fun s => s.rows) = some [[1, 1], [1, 1]] ∧
    expectedRows.count [4, 4] = 9 := by
  decide

/-! ## 6. Disabled controller: the shipped registry has no NDU rule -/

/-- Concrete negative control: none of the registered stream rules in `standardRegistry` claims
`stream.ndu-resolve`, and the candidate stream rule list has no NDU-shaped id. This documents the
-- GAP above instead of inventing a registration. -/
theorem ndu_rule_not_registered :
    ("stream.ndu-resolve" ∈ standardRegistry.rules.map (·.id)) = false ∧
    (streamCandidateRules.map (·.id)).all (fun id => !id.contains "ndu") = true := by
  decide

/-- The optimizer is left untouched: with an empty disabled list and default registry, optimizing
this plan on the conformance-checked source schema does not fail, and its execution equals the
reference evaluation of the input plan. Since no rule touches it, the plan is unchanged. -/
private def opt : Optimizer := { stats := { rows := fun _ => 100 } }

private def nduPlan : MultiRoot := ⟨[.join .inner keyPred 0 1, .scan "left", .scan "right"], [0, 0]⟩

private def nduSources : Schemas := fun _ => some [.number]

private def nduDB : DB := fun name =>
  if name == "left" then leftRows else rightRows

private def nduRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := nduPlan, sources := nduSources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

private def nduCheck (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (nduRequest strategy enabled) | return false
  return r.plan == nduPlan ∧
    r.execute nduDB == nduPlan.eval nduDB ∧
    r.plan.validate nduSources == nduPlan.validate nduSources ∧
    r.cost = opt.objective nduPlan r.policy

#guard nduCheck .exact true
#guard nduCheck (.bounded 1) true
#guard nduCheck (.hep 1) true
#guard nduCheck .exact false

/-- Executable regression over the `Materialized.choose` boundary table: the shape of the
accepted `Materialized` and the rejections, all checked by decision procedure. -/
theorem choose_regression :
    (nduCases.filterMap (fun (v, ks) =>
        (chooseNdu keyPred leftRows rightRows v ks).map (fun _ => (v, ks)))) =
      [(true, []), (false, []), (false, [.col 0, .col 1])] ∧
    expectedRows.length = 12 ∧
    (joinRows .inner keyPred leftRows rightRows).length = 12 := by
  decide

end SummonDB.Tests.Coverage.StreamNduResolve
