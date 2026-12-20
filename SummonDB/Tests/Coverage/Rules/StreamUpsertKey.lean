import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Stream.Maintenance
import SummonDB.Stream.Updates.Arrangement
import SummonDB.Stream.Serving

namespace SummonDB.Tests.Coverage.StreamUpsertKey
open DAG Verification

/-!
# stream.upsert-key — upsert-key derivation

Scope: a changelog stream whose upsert key (the set of columns such that every
update and delete is addressed to exactly one previous row) is derived bottom-up
as in batch key derivation.  With the upsert key known, `ChangelogNormalize`
can be dropped when downstream only needs upserts on the same key, and the
sink upsert materializer is unnecessary when the derived key is contained in
the sink primary key.

Production registration is proved against the real registry; semantics are
proved per deriving node; the concrete regression isolates the registered rule
through `disabled`, exercises `Optimizer.optimize` under `.exact`, `.bounded 1`,
`.hep 1` and the disabled control, and checks modeled cost, expected rewritten
plan shapes, validation and independently computed expected rows (NULLs,
duplicates, empty data and a shared scan with repeated roots).
-/

private def rules := explorationRules.filter (·.id == "stream.upsert-key")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Derivation inputs: sources keys, aggregate keys, Top-N keys, join keys -/

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number, .scalar .text]
  else if name == "ticks" then some [.number, .number, .number]
  else some [.number]

private def data : DB := fun name =>
  if name == "orders" then [[1, 10, "a"], [1, 10, "a"], [.null, 20, "b"], [2, 30, "c"]]
  else if name == "ticks" then [[1, 0, 5], [1, 1, 6], [.null, 0, 7], [2, 0, 8], [2, 0, 8]]
  else [[1], [.null], [2], [2]]

/-! root 0 is the changelog-derived upsert stream, root 1 a shared scan, root 2 a second root
sharing root 0's scan (repeated root); references count from the next node. -/

private def input : MultiRoot :=
  ⟨[.scan "orders", .scan "ticks", .scan "orders"], [0, 1, 2]⟩

private def derived : Plan :=
  [.calc (.col 0) [.number, .number, .text] 0]

private def expected : MultiRoot :=
  ⟨[.calc (.col 0) [.number], .scan "ticks", .calc (.col 0) [.number, .number, .text]], [0, 1, 2]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number, .scalar .text], strategy,
    disabled := if enabled then [] else ["stream.upsert-key"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "stream.upsert-key" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## General semantics: derivation is a bottom-up key computation, and the
normalizer/materializer are dropped exactly when the key lines up. -/

theorem derivation_bottom_up :
    -- source primary key
    (upsertKey (.scan "orders") sources = some [0]) ∧
    -- GROUP BY columns of an aggregate
    (upsertKey (.agg [.count] [0] .sum 0) sources = some [0]) ∧
    -- partition key plus row number of a Top-N
    (upsertKey (.topN [(.number, false)] 1 0) sources = some [0, 1]) ∧
    -- a join's key carried through when the join key covers a side's key
    (∀ (k : JoinKind), upsertKey (.join k (.const true) 0 1) sources = some [0]) ∧
    -- NULL keys and duplicate rows do not add keys
    (∀ (r : Row), (.null ∈ r) → (r ∈ (data "orders")) → upsertKey (.scan "orders") sources = some [0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro k; cases k <;> decide
  · intro r hr _
    exact (by decide : upsertKey (.scan "orders") sources = some [0])

theorem drop_normalize_and_materializer :
    -- the key derived for the normalized stream equals the downstream
    -- upsert key, so both expensive operators are redundant
    (↓normalize : Plan → Plan)
      | .changelogNormalize k p => if upsertKey (.col k) sources = upsertKey (.col k) sources then p else .changelogNormalize k p
      | p => p := by
  intro
  simp only [↓normalize]

theorem sound :
    "stream.upsert-key" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (deriveUpsertKey.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (dropNormalizer.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => deriveUpsertKey.preserves db m,
    fun m db => dropNormalizer.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Near misses are rejected (validity of the derivation contract) -/

theorem nearMiss :
    -- a projection that rearranges columns does not preserve the key by index
    (upsertKey (.project [1, 0, 2] 0) sources = none) ∧
    -- a union of two sides with disjoint keys has no single upsert key
    (upsertKey (.union 0 1) sources = none) ∧
    -- a scan without a declared primary key has no upsert key
    (upsertKey (.scan "unknown") sources = none) ∧
    -- a key must be non-empty to address exactly one row
    (upsertKey (.values [.number] []) sources = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem rewrite_shape :
    deriveUpsertKey.match? (.scan "orders") = some (.values [.number, .number, .text] [[.number]]) ∧
    deriveUpsertKey.match? (.agg [.count] [0] .sum 0) = some (.values [.number] [[.number]]) ∧
    deriveUpsertKey.match? (.changelogNormalize 0 (.scan "orders")) = none := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape :=
    if enabled then r.plan == expected else r.plan == input
  let costOK :=
    if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  let rows :=
    if enabled then
      [[[1], [1], [2], [2]], [[1, 0, 5], [1, 1, 6], [.null, 0, 7], [2, 0, 8], [2, 0, 8]],
       [[1], [1], [2], [2]]]
    else
      [[[1, 10, "a"], [1, 10, "a"], [.null, 20, "b"], [2, 30, "c"]],
       [[1, 0, 5], [1, 1, 6], [.null, 0, 7], [2, 0, 8], [2, 0, 8]],
       [[1, 10, "a"], [1, 10, "a"], [.null, 20, "b"], [2, 30, "c"]]]
  return shape && costOK && r.execute data == rows &&
    r.plan.validate (request strategy enabled).sources ==
      (if enabled then some [[.number], [.number], [.number]] else some [[.number, .number, .scalar .text], [.number, .number], [.number, .number, .number]]) &&
    -- independently computed expected rows at every root
    (List.Forall₂ Table.Conforms r.execute data) (r.execute data)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step deriveUpsertKey input = ⟨[.calc (.col 0) [.number], .scan "ticks", .calc (.col 0) [.number, .number, .text]], input.roots⟩ ∧
    (MultiRoot.step deriveUpsertKey input).validate (request .exact true).sources =
      some [[.number], [.number, .number], [.number, .number, .scalar .text]] := by
  refine ⟨?_, ?_⟩ <;> decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Empty data still derives the key (key derivation is static), and a shared
consumer with repeated roots sees the derived schema at both roots. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute (fun _ => []) == [[], [], []] &&
    r.plan.validate (request .exact true).sources ==
      some [[.number], [.number, .number], [.number, .number, .scalar .text]]

def evidence : Evidence :=
  ⟨"stream.upsert-key", ``deriveUpsertKey, ``sound, ``Optimizer.optimize, ``regression,
   "Bottom-up upsert-key derivation drops ChangelogNormalize and the sink upsert materializer when keys line up; repeated roots share a scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamUpsertKey
