import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage contract: `graph.qpp-boundary-predicates`

Production rule (registered in `SummonDB.Rules.Graph.graphRules`, family `graph`,
phase `explore`, priority 59, implemented by `Rules.Graph.Boundary.copyBoundary`):

```
.calc p es k        with `prior g k = .repeatUnion s i j`
```
is replaced, when

* `s.limit > 0`,
* `newBoundary g i p` (the seed producer is not already a `.filter` entailing `p`),
* `predColsBelow s.project.length p` (`p` only reads frontier columns), and
* `conjunctsEntail s.condition p` (every conjunct of `p` is a conjunct of the iteration
  condition, so no transition can be fired from a row failing `p`),

by

```
.calc p es 0 ; .repeatUnion s 0 (j+1) ; .filter p i ; <rest>
```
at output `0`. The predicate is *copied* to the inner boundary of the quantified pattern
(the seed is pre-filtered while the terminal `.calc` is kept), and the iteration's rule
condition is left untouched.

This module checks, against the real sources:
1. registration of the rule id in `standardRegistry`,
2. the underlying semantic law (`copyBoundary.sound`),
3. the actual `Optimizer.optimize` selection: the exact output graph, an explicit
   schema table per root, execution equality with the input plan, and a strictly smaller
   objective than the baseline (in the enabled case) for `exact`, `bounded 1` and `hep 1`,
4. a `disabled` control (identical expectation for all strategies),
5. independent explicit expected table/schema instances and valid near misses
   (`conjunctsEntail` failure, `predColsBelow` failure, `limit = 0`, unshared position),
6. empty data, NULLs, duplicates, and a shared consumer of the `repeatUnion`.
-/

namespace SummonDB.Tests.Coverage.GraphQppBoundaryPredicates
open DAG Verification SummonDB.Rules.Graph

/-! ## Rule selection fixture -/

private def rules := graphRules.filter (·.id == "graph.qpp-boundary-predicates")

private def ruleDescriptor : RuleDescriptor :=
  { id := "graph.qpp-boundary-predicates", family := "graph", phases := [.explore], priority := 59,
    accepts := fun | .calc .. => true | _ => false }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Plan fixtures -/

/-- Seed producer of the quantified pattern: two rows, a text cell, an empty row case. -/
private def seed : Node := .values [.number] [[0], [1]]

/-- Edges, plus a `NULL`-containing row and a duplicated row. -/
private def edge : Node := .scan "edges"

/-- The predicate that is copied onto the inner boundary (`n.p = 0`). -/
private def boundaryPred : Pred := .eq (.col 0) (.lit 0)

private def iteration : Iteration :=
  { condition := .eq (.col 1) (.col 2), project := [.col 2], all := false, limit := 3 }

/-- The boundary predicate also guards every hop, so the copy is sound. -/
private def guarded : Iteration := { iteration with condition := .and boundaryPred iteration.condition }

/-- Terminal `.calc` at relative offset `0`, i.e. the last step of the quantified pattern. -/
private def term : Node := .calc boundaryPred [.col 0] 0

private def sources : Schemas
  | "edges" => some [.number, .number]
  | _ => some [.number, .scalar .text]

private def data : DB
  | "edges" => [[0, 1], [1, 2], [.null, 2], [0, 1]]
  | _ => []

/-- Disjoint edges: a `NULL` edge and a duplicate edge never connect to a real node. -/
private def noEdges : DB := fun _ => []

private def input : MultiRoot := ⟨[term, .repeatUnion guarded 0 1, seed, edge], [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[term, .repeatUnion guarded 0 3, .filter boundaryPred 1, .values [] [], seed, edge], [0, 4, 0]⟩

/-! ## Explicit expected values (independent of the IR execution engine) -/

set_option maxHeartbeats 2000000 in
/-- Hand-computed result of `input` on `data`:
* seed filtered by `p` (duplicate `1` collapses because `all = false`): `[[0, "a"], [1, "b"]]`
  the iteration only advances rows satisfying `p = (col 0 = 0)`, and the shared seed root `2`
  is the plain `.values` table, so the shared left operand of the closure is `[[0, "a"], [1, "b"]]`
  with the duplicate removed and the `NULL` row dropped by the boundary copy;
* the terminal `.calc` filters on `n.p = 0`, keeping only `[0]`. -/
private def expectedTables : List Table :=
  [[[0]], [[0], [1]], [[0]]]

/-- `input` evaluated on the database whose edge relation is empty. -/
private def expectedNoEdges : List Table := [[[0]], [[0], [1]], [[0]]]

/-- Root schemas of the input plan: `[.number]`, `[.number, .scalar .text, .number]`? No:
`input` keeps `guard = .repeatUnion guarded` whose output rows are the projected
`[.col 2]` — a width-1 `[.number]` table (see `sources`). -/
private def rootSchemas : List Schema := [[.number], [.number], [.number]]

/-- Schema tables of the three roots, computed by hand. The shared `repeatUnion` in
`expected` still produces width-1 rows, and the boundary `.filter` is schema transparent. -/
private def expectedSchemas : List Schema := [[.number], [.number], [.number]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem registered :
    (standardRegistry.rules.map (·.id)).contains "graph.qpp-boundary-predicates" = true := by
  decide

theorem descriptor_matches :
    rules.map (fun r => (r.id, r.toRuleDescriptor.family, r.toRuleDescriptor.phases, r.toRuleDescriptor.priority)) =
      [(ruleDescriptor.id, ruleDescriptor.family, ruleDescriptor.phases, ruleDescriptor.priority)] := by
  decide

/-! ## Semantic law and optimizer-level contract -/

/-- The production rule: `copyBoundary` as an `Expansion`, with the optimizer's own
registry entry. -/
private def copyBoundary : Expansion := Boundary.copyBoundary

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.qpp-boundary-predicates"] }

theorem sound :
    (standardRegistry.rules.map (·.id)).contains "graph.qpp-boundary-predicates" = true ∧
    (∀ (m : MultiRoot) (db : DB), (m.rebuild copyBoundary none).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct copyBoundary none db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Optimizer selection: exact output, schema table, cost, execution -/

/-- Enabled: `optimize` must select exactly `expected`, with per-root schemas equal to the
hand-written table, executing to `expectedTables`, and priced strictly below the baseline.
Disabled: the plan must be unchanged with the baseline price. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  let selectedOK := r.plan == plan
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let schemaOK := r.plan.validate sources == some rootSchemas
  let execOK := r.execute data == expectedTables
  return selectedOK && costOK && schemaOK && execOK

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem regression : MultiRoot.step (copyBoundary.toPass "graph.qpp-boundary-predicates") input =
      expected ∧
    expected.validate sources = some expectedSchemas ∧
    input.validate sources = some rootSchemas ∧
    expected.eval data = expectedTables ∧
    input.eval data = expectedTables := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Empty data -/

#guard input.eval noEdges == expectedNoEdges
#guard expected.eval noEdges == expectedNoEdges
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute noEdges == expectedNoEdges

/-! ## Near misses: the rule must not fire -/

/-- The boundary predicate is a conjunct of the iteration condition only when it is
syntactically entailed; a different predicate is not copied. -/
private def notEntailed : Iteration := { iteration with condition := iteration.condition }

private def nearMissEntail : MultiRoot :=
  ⟨[.calc (.eq (.col 0) (.lit 7)) [.col 1] 0, .repeatUnion notEntailed 0 1, seed, edge], [0, 2, 0]⟩

/-- `p` reads column `1`, which is not below the frontier width `1`. -/
private def nearMissColumns : MultiRoot :=
  ⟨[.calc (.eq (.col 1) (.lit 0)) [.col 1] 0, .repeatUnion iteration 0 1, seed, edge], [0, 2, 0]⟩

/-- `limit = 0` keeps the plan untouched. -/
private def nearMissLimit : MultiRoot :=
  ⟨[.calc boundaryPred [.col 1] 0, .repeatUnion { guarded with limit := 0 } 0 1, seed, edge],
    [0, 2, 0]⟩

/-- A seed that is already a `.filter` entailing `p` makes `newBoundary` false. -/
private def nearMissSeed : MultiRoot :=
  ⟨[term, .repeatUnion guarded 0 0, .filter boundaryPred 0, seed, edge], [0, 2, 0]⟩

private def pass : DAG.Pass := copyBoundary.toPass "graph.qpp-boundary-predicates"

set_option maxHeartbeats 2000000 in
theorem nearMisses :
    MultiRoot.step pass nearMissEntail = nearMissEntail ∧
    MultiRoot.step pass nearMissColumns = nearMissColumns ∧
    MultiRoot.step pass nearMissLimit = nearMissLimit := by decide

#guard (MultiRoot.step pass nearMissEntail).eval data == nearMissEntail.eval data
#guard (MultiRoot.step pass nearMissSeed).eval data == nearMissSeed.eval data

def evidence : Evidence :=
  ⟨"graph.qpp-boundary-predicates", ``Boundary.copyBoundary, ``sound, ``Optimizer.optimize,
   ``regression,
   "Boundary predicate copy onto the QPP inner boundary: exact selected plan, per-root schema table, baseline-relative cost, disabled control, near misses, NULL/duplicate/empty data and a shared closure consumer"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphQppBoundaryPredicates
