import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `agg.grouping-sets` — single-scan grouping-sets expansion

Suite for the registered aggregate rewrite `agg.grouping-sets`, which is the
production counterpart of the *grouping-sets cascade* topic: it evaluates
`ROLLUP` / `CUBE` / `GROUPING SETS` by reading the base input **once** and
emitting a logical cascade of aggregates over that single shared scan, instead
of re-scanning and re-aggregating the base table once per grouping set.

`expandGroupingSetsRule` peels the head grouping set `a` off the set list and
emits

```
UNION ALL  <- aggregate (sets := [a])     <- scan          (branch 0)
           <- aggregate (sets := [b, ...]) <- scan          (branch 1)
```

Each branch is a plain single-set `Grouping`; the shared `scan` node is reused
by both branches and by every root, so the base table is aggregated once per
grouping set (one `Grouping.run` per set) rather than once per scan.

`-- GAP:` the production registry registers only this single-set-per-branch
expansion. The state-export cascade described in the topic (`EXPORT_STATE` /
`COMBINE` partial-state merging along a containment hierarchy, with a shared
materialized input fallback for non-combinable aggregates such as
`COUNT(DISTINCT ...)`), and the corresponding `GROUPING SETS` / `CUBE` surface
syntax, are not implemented by `expandGroupingSetsRule`; there is no exported
state IR constructor to exercise. The test below therefore pins the real
registered behavior: one shared base scan, per-set branch aggregates, shared
consumers, and an explicit expected table for a repeated-grouping-set plan.
-/

namespace SummonDB.Tests.Coverage.AggGroupingSetsCascade
open DAG Verification

/-- Only the registered grouping-sets expansion is available to the optimizer. -/
private def rules := aggregateFamily.filter (·.id == "agg.grouping-sets")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `GROUPING SETS ({(region)}, {()}, {(region)})` over `orders(region, amount)`.
The set list repeats the region set so branch order and duplicates are visible. -/
private def spec : Grouping :=
  { keys := [.col 1], sets := some [[0], [], [0]], calls := [{fn := .count}] }

private def input : MultiRoot := ⟨[.aggregate spec 0, .scan "orders"], [0, 2, 0]⟩

private def data : DB := fun name =>
  if name == "orders" then [[1, 10], [2, 20], [1, 30], [.null, 40], [2, .null]] else []

private def sources : Schemas := fun _ => some [.number, .number]

/-- Hand-written expected results for the ordered roots `[0, 2, 0]`:
  * root 0: the grouping-selections table
      `{1}` -> `(1, count 2)`; `{}` -> `(null, count 5)`; `{1}` again -> `(1, count 2)`
    (NULL region forms its own group; the `region` key is NULL for the empty set),
  * root 2: the base scan table `orders` verbatim, including the duplicate and
    the NULL cells (the shared consumer still reads the untouched input),
  * root 0 repeated: the identical grouping-selections table. -/
private def expected : List Table :=
  [ [[1, 2], [.null, 5], [1, 2]],
    [[1, 10], [2, 20], [1, 30], [.null, 40], [2, .null]],
    [[1, 2], [.null, 5], [1, 2]] ]

/-- Explicit expected root schemas: two aggregate columns per branch of the union
for root 0 (key width 1 + one call), the two-column scan schema for root 2. -/
private def expectedSchemas : List Schema :=
  [[.number, .number], [.number, .number], [.number, .number]]

/-- The rewrite applied to the single grouping-selections aggregate: branch 0 is
the first set alone, branch 1 carries the remaining two sets, both over the one
shared scan. -/
private def step (i : Nat) : MultiRoot :=
  ⟨[.union true 0 1,
     .aggregate {spec with sets := some [[0]]} (i),
     .aggregate {spec with sets := some [[], [0]]} i,
     .scan "orders"],
    [0, 3, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.grouping-sets"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.grouping-sets" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The registered ID is offered by the real registry, and the expansion is
evaluation-sound for every database and every node of every graph. -/
theorem sound :
    "agg.grouping-sets" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (expandGroupingSetsRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, expandGroupingSetsRule.sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  exact r.execute_typed hd backend

/-- Near-miss and boundary behavior of the expansion, independent of the optimizer:
a global aggregate (no `sets`) and an empty set list are both left untouched,
while a two-set list expands into ordered branches whose concatenation keeps
the repeated set and its position. -/
theorem substitution :
    expandGroupingSetsRule.match? spec = some spec ∧
    (expandGroupingSetsRule.apply [.scan "orders"]
      (.aggregate {keys := [], sets := none, calls := [{fn := .count}]} 0)).nodes =
        [.aggregate {keys := [], sets := none, calls := [{fn := .count}]} 0] ∧
    (expandGroupingSetsRule.apply [.scan "orders"]
      (.aggregate spec 0)).nodes =
        [.union true 0 1,
         .aggregate {spec with sets := some [[0]]} 2,
         .aggregate {spec with sets := some [[], [0]]} 1,
         .scan "orders"] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == step 0 else r.plan == input
  let base := opt.objective input
  let rows := r.execute data
  return shape && r.execute data == expected &&
    r.plan.validate (request strategy enabled).sources ==
      if enabled then some expectedSchemas
      else input.validate (request strategy enabled).sources &&
    (if enabled then r.cost < base else r.cost == base)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step expandGroupingSetsRule input = step 0 ∧
    (step 0).roots = [0, 3, 0] ∧
    (step 0).validate sources = some expectedSchemas ∧
    (step 0).eval data = expected := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Disabled, the registered ID is not scheduled for this request. -/
#guard !(standardRegistry.schedule (request .exact false).disabled).any
  (·.id == "agg.grouping-sets")

/-- Near miss: a plan whose only aggregate has no grouping-set list leaves the
registry's offer empty, so the optimizer cannot apply the rule there. -/
#guard Id.run do
  let some p := CertifiedPlan.check sources
    (⟨[.aggregate {keys := [], sets := none, calls := [{fn := .count}]} 0,
       .scan "orders"], [0]⟩ : MultiRoot) | return false
  let some reg := Registry.create rules | return false
  let some rule := reg.rules.find? (·.id == "agg.grouping-sets") | return false
  return (rule.offer p).isEmpty

/-- Near miss: a grouping-selections aggregate over an empty set list is left
alone and still evaluates to the empty table. -/
#guard Id.run do
  let plan : MultiRoot :=
    ⟨[.aggregate {keys := [.col 1], sets := some [], calls := [{fn := .count}]} 0,
      .scan "orders"], [0]⟩
  let some r := opt.optimize
    { plan, sources, strategy := .exact } | return false
  return r.plan == plan && r.execute data == [[]]

def evidence : Evidence :=
  ⟨"agg.grouping-sets-cascade", ``expandGroupingSetsRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "Single-scan expansion of a repeated grouping-set list into ordered UNION ALL branches over one shared scan, with shared consumers, NULL keys, duplicates and disabled/near-miss boundaries"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggGroupingSetsCascade
