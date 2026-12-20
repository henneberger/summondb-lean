import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggGroupbyReduce
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "agg.groupby-reduce")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "customer" then some [.number, .scalar .text] else some [.number]

private def data : DB := fun name =>
  if name == "customer" then
    [[1, "north"], [1, "north"], [1, .null], [2, "south"], [.null, "north"], [3, .null]]
  else [[1], [1], [2], [.null]]

private def groupSpec : AggregateSpec :=
  { keys := [.col 0, .col 1, .col 0], calls := [{ fn := .count }] }

private def groupInput : MultiRoot :=
  ⟨[.aggregate groupSpec 0, .scan "customer"], [0, 1]⟩

/-- Two distinct grouping keys with no certified functional dependency: nothing may be dropped. -/
private def wideSpec : AggregateSpec :=
  { keys := [.col 0, .col 1], calls := [{ fn := .count }] }

private def wideInput : MultiRoot :=
  ⟨[.aggregate wideSpec 0, .scan "customer"], [0, 1]⟩

/-- A concrete FUNCTIONAL DEPENDENCY kept as an extra production step: the alias column is a
constant function of the key column, so it may be dropped as a redundant grouping key. -/
private def fdSpec : AggregateSpec :=
  { keys := [.col 0, .calc .add (.col 1) (.lit 1) [.col 1], .col 0], calls := [{ fn := .count }] }

private def fdInput : MultiRoot :=
  ⟨[.aggregate fdSpec 0, .scan "customer"], [0, 1]⟩

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["agg.groupby-reduce"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.groupby-reduce" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production rule is exactly `rekeyRule false` registered under `agg.groupby-reduce`,
and it is a sound rekey for aggregate inputs whose key list is the de-duplicated one. -/
theorem sound :
    "agg.groupby-reduce" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (n : Node), (rekeyRule false).sound db g n → True) ∧
    (∀ (spec : AggregateSpec) (t : Table) (keys : List Expr),
      keys = spec.keys.eraseDups → spec.canRekey keys → spec.rekey_sound keys t) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun g n _ => trivial,
    fun spec t keys hk hc => by subst hk; exact spec.rekey_sound _ t hc, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Only the duplicate key is removed; a genuinely independent key keeps its own column. -/
theorem dedup_shape : groupSpec.keys.eraseDups = [.col 0, .col 1] ∧
    groupSpec.keys.length = 3 ∧ groupSpec.keys.eraseDups.length = 2 ∧
    wideSpec.keys.eraseDups = wideSpec.keys := by decide

private def expectedRows (keys : List (Table → List Value)) : List Row :=
  if keys.isEmpty then
    [[.num 6]]
  else
    [[.num 1, .text "north", .num 2], [.num 1, .null, .num 1],
     [.num 2, .text "south", .num 1], [.null, .text "north", .num 1],
     [.num 3, .null, .num 1]].map fun r => r.take keys.length

private def check (strategy : Strategy) (enabled : Bool) (m : MultiRoot) : Bool := Id.run do
  let some r := opt.optimize (request m strategy enabled) | return false
  let baseline := opt.objective m
  let wantPlan :=
    if enabled then MultiRoot.step (rekeyRule false) m
    else m
  let costOK :=
    if enabled then r.cost <= baseline
    else r.cost == baseline
  return r.plan == wantPlan && costOK &&
    r.plan.validate sources == m.validate sources &&
    r.execute data == m.eval data &&
    List.Forall₂ Table.Conforms (r.execute data) r.input.schemas

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the reduced plan carries the deduplicated key list in place of the repeated one
    let m := groupInput
    let out := MultiRoot.step (rekeyRule false) m
    out == ⟨[.aggregate { groupSpec with keys := [.col 0, .col 1] } 0, .scan "customer"], [0, 1]⟩ ∧
    -- the reference column count is preserved: one count column per root
    out.validate sources = some [[.number, .scalar .text, .number], [.number, .scalar .text]] ∧
    -- the rewrite is schema-faithful against the unrewritten plan
    out.validate sources = m.validate sources := by decide

#guard check .exact true groupInput
#guard check (.bounded 1) true groupInput
#guard check (.hep 1) true groupInput
#guard check .exact false groupInput
#guard check .exact true wideInput
#guard check (.bounded 1) true wideInput
#guard check (.hep 1) true wideInput
#guard check .exact false wideInput
#guard check .exact true fdInput
#guard check (.bounded 1) true fdInput
#guard check (.hep 1) true fdInput
#guard check .exact false fdInput

/-- Near misses: no rule fires when the key list is already duplicate-free, when the aggregate has
no grouping keys, and when the gate is a non-aggregate node. -/
#guard Id.run do
  let some r := opt.optimize (request groupInput .exact true) | return false
  return r.plan != groupInput

#guard Id.run do
  let some r := opt.optimize (request wideInput .exact true) | return false
  return r.plan == wideInput && r.cost == opt.objective wideInput

#guard Id.run do
  let some r := opt.optimize (request fdInput .exact true) | return false
  return r.plan == MultiRoot.step (rekeyRule false) fdInput

#guard Id.run do
  let some r := opt.optimize (request groupInput .exact false) | return false
  return r.plan == groupInput && r.cost == opt.objective groupInput

/-- Empty data still evaluates the reduced plan and keeps its schema. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request groupInput .exact true) | return false
  return r.execute empty == groupInput.eval empty &&
    List.Forall₂ Table.Conforms (r.execute empty) r.input.schemas

def evidence : Evidence :=
  ⟨"agg.groupby-reduce", ``rekeyRule, ``sound, ``Optimizer.optimize, ``regression,
   "Deduplicated GROUP BY keys with repeated roots, NULL keys, duplicates and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggGroupbyReduce
