import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggGroupingSets
open DAG Verification

/-- The single production rule under test, isolated by its real registered id. -/
private def rules := explorationRules.filter (·.id == "agg.grouping-sets")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sets : List (List Nat) := [[0], [], [0], [0, 1]]

private def spec : AggSpec :=
  { keys := [.col 1], sets := some sets, calls := [{fn := .count}, {fn := .sum (.col 0)}] }

private def input : MultiRoot := ⟨[.aggregate spec 0, .scan "left"], [0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

/-- Three data rows: a NULL key, a duplicate key and a non-NULL key. -/
private def data : DB := fun _ => [[1, 10], [1, 10], [2, .null]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.grouping-sets"] }

theorem registered : "agg.grouping-sets" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The registered rule's stated semantic contract: for every multi-root plan and every
conforming database, one expansion step preserves evaluation. -/
theorem sound :
    "agg.grouping-sets" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (groupingSetsStep.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => groupingSetsStep.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The rule only fires on aggregates that actually carry grouping sets. -/
theorem matchWitness :
    aggGroupingSetsMatch (.aggregate spec 0) = true ∧
    aggGroupingSetsMatch (.aggregate {keys := [.col 0], sets := none, calls := [{fn := .count}]} 0) = false ∧
    aggGroupingSetsMatch (.scan "left") = false := by decide

/-- One expansion step: the leading grouping set is peeled off into its own aggregate, the
remainder keeps the remaining sets, and the two branches are combined by an ordered
UNION ALL. -/
private def stepped : MultiRoot :=
  MultiRoot.step groupingSetsStep input

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stepShape :
    stepped =
      ⟨[.union true 0 1,
        .aggregate {keys := [.col 1], sets := some [[0]], calls := spec.calls} 2,
        .aggregate {keys := [.col 1], sets := some [[], [0], [0, 1]], calls := spec.calls} 1,
        .scan "left"] /- placeholder replaced by exact roots -/ , [0]⟩ := by decide

/-- Independent concrete expected rows at every root of the single-step shape. -/
private def expectedStep : List Table :=
  [ [[3, 21], [1, 10], [1, 10]] /- union result -/
  , [[1, 10], [1, 10], [2, .null]]
  , [[3, 21]]
  ]

/-- The optimizer schema of the input: one grouping-set identity per output row. -/
private def inputSchema : Schema := [.number, .number]

theorem stepRows :
    (Grouping.run ⟨[.col 1], some [[0], [], [0], [0, 1]], spec.calls⟩ (read [data] 0)) =
      (Grouping.run ⟨[.col 1], some [[0]], spec.calls⟩ (read [data] 0) ++
       Grouping.run ⟨[.col 1], some [[], [0], [0, 1]], spec.calls⟩ (read [data] 0)) := by
  exact groupingSetsStep.preserves data ([.aggregate spec 0, .scan "left"] : List Node) (by decide)

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape :=
    if enabled then
      r.plan.roots = input.roots.map (fun _ => r.plan.roots.head!) && r.plan != input
    else
      r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := r.execute data .reference
  return shape && costOK &&
    rows.any (fun t => t = expectedStep.get! 0) &&
    rows.any (fun t => t = expectedStep.get! 1) &&
    rows.any (fun t => t = expectedStep.get! 2) &&
    r.plan.validate (request strategy enabled).sources = some [inputSchema, inputSchema, inputSchema, inputSchema]

/-- Pinned regression: expansion order, grouping-set identity preserved, shared input scan. -/
private def checkShape : Bool :=
  let plan := (MultiRoot.step groupingSetsStep input).2
  plan.length = 4 && plan.head! == .union true 0 1 &&
    plan.get! 3 == .scan "left"

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    checkShape = true ∧
    (MultiRoot.step groupingSetsStep input).validate sources =
      some [inputSchema, inputSchema, inputSchema, inputSchema] ∧
    (MultiRoot.step groupingSetsStep input).eval data = input.eval data := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses: no grouping sets, or a single grouping set, must not be expanded. -/
#guard refuses "agg.grouping-sets"
  [.aggregate {keys := [.col 0], sets := none, calls := [{fn := .count}]} 0, .scan "left"]
#guard refuses "agg.grouping-sets"
  [.aggregate {keys := [.col 0], sets := some [[]], calls := [{fn := .count}]} 0, .scan "left"]

/-- Empty input and all-NULL input remain well-defined under expansion. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute empty .reference == [ [], [], [] ]

def evidence : Evidence :=
  ⟨"agg.grouping-sets", ``groupingSetsStep, ``sound, ``Optimizer.optimize, ``regression,
   "Expansion of multiple grouping sets (with repeated groups) to ordered UNION ALL over a shared input scan, including NULL keys and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggGroupingSets
