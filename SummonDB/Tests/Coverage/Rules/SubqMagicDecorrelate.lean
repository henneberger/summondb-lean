import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqMagicDecorrelate
open DAG Verification
open SummonDB.Rules.Decorrelation

/-! ## `subq.magic-decorrelate`

Certified production registration (see `theorem registered`): the topic
`subq.magic-decorrelate` is registered in `decorrelationRules` (priority 30, explore phase) with
implementation `restrictDomainRule`.

For a bounded (`some (_+1)`) `.semi` / `.anti` `.correlate` whose correlation predicate stays
below the combined row width, the rule replaces the correlate node by

```
join k p (i+2) 0                        -- residual join against the reduced inner block
join .semi (predSwapSides wl wr p) (j+1) 0  -- inner block semi-joined with the outer domain
union false i i                         -- the deduplicated outer domain (l ++ l).eraseDups
```

The `union false i i` node is the *magic set*: the distinct outer bindings that the outer block
actually produces.  `restrict_domain` proves that semi-joining it into the inner block before
`joinRows k p l _` never changes the result, so the inner side only aggregates the groups that
the outer query can use.

The rewrite is guarded by row widths from `rowWidthProperty`, so the correlated inputs here are
`values` nodes with declared widths; a `scan` carries no width and is left untouched.

`-- GAP:` the magic set is retained as the `union false i i` node only; the optimizer itself is
free to select the non-magic shape, so no "D kept explicitly" choice is asserted here.  For the
same reason the `distinct outer bindings` intermediate table is an *outcome* of execution, not a
plan invariant, and only the whole-plan result of `restrict_domain` is asserted.
-/

private def corrPred : Pred := .eq (.col 0) (.col 1)

private def sources : Schemas := fun name =>
  if name == "outer" then some [.number]
  else if name == "inner" then some [.number]
  else none

/-- Outer rows: a NULL key and a duplicated key (`4`). -/
private def outerRows : Table := [[1], [.null], [4], [4], [5]]
/-- Inner rows sharing the key column, with NULL and duplicates. -/
private def innerRows : Table := [[1], [4], [4], [.null], [5]]

/-- Empty inner block: every outer row survives as unmatched. -/
private def innerEmpty : Table := []

private def dataOf (inner : Table) : DB := fun name =>
  if name == "outer" then outerRows
  else if name == "inner" then inner
  else []

private def data : DB := dataOf innerRows
private def emptyData : DB := dataOf innerEmpty

/-- Nodes: 0 = correlate (semi, fetch 1), 1 = outer values (shared, repeated root),
    2 = inner values.  Roots: 0 (the result, repeated) and 1 (the shared outer block). -/
private def input (inner : Table) (roots : List Nat) : MultiRoot :=
  ⟨[.correlate .semi corrPred (some 1) 0 1,
    .values [.number] outerRows,
    .values [.number] inner], roots⟩

private def plan : MultiRoot := input innerRows [0, 0, 1]
private def emptyPlan : MultiRoot := input innerEmpty [0, 0, 1]

/-- Independently specified surviving outer rows for the bounded semijoin correlation over
    NULL and duplicate keys: the two `4` rows and the `5` row; `1` has no inner match and the
    NULL key never matches `=`. -/
private def expectedRows : Table := [[1], [4], [4], [5]]
private def expectedEmpty : Table := []

private def checkSchema : Option (List Schema) := some [[.number], [.number], [.number]]

private def magicRule : Rule :=
  .ofExpansion ⟨"subq.magic-decorrelate", "decorrelation", [.explore], 30,
    fun | .correlate .. => true | _ => false⟩ restrictDomainRule

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create [magicRule]).get (by decide) }

private def request (roots : List Nat) (inner : Table) (strategy : Strategy)
    (enabled : Bool) : OptimizationRequest :=
  { plan := input inner roots, sources := sources, strategy,
    disabled := if enabled then [] else ["subq.magic-decorrelate"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.magic-decorrelate" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule is offered by the registered rule under its certified descriptor: priority 30,
    explore phase, decorrelation family, and it accepts a correlate node. -/
private def descriptorOK : Bool :=
  let d := magicRule.toRuleDescriptor
  d.id == "subq.magic-decorrelate" && d.family == "decorrelation" &&
    d.phases == [.explore] && d.priority == 30 && d.accepts (.correlate .semi corrPred none 1 2)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem descriptor : descriptorOK = true := by decide

/-- The rule's own local rewrite on the correlate node, with node indices before shifting:
    the magic set `union false i i` enters the inner block through a swapped semi join. -/
theorem localShape :
    restrictDomainRule.apply [.values [.number] [[0]], .values [.number] [[0]]]
      (.correlate .semi corrPred (some 1) 0 1) =
      ⟨[.join .semi corrPred 2 0,
        .join .semi (predSwapSides 1 1 corrPred) 2 0,
        .union false 0 0], 0⟩ := by
  simp [restrictDomainRule, DAG.read, tabulate, rowWidthProperty, predColsBelow, exprColsBelow, corrPred]

/-- The same rewrite for `.anti`, and the fact that the non-bounded correlate (`none`) is
    left untouched by the rule: `restrict_domain` only handles `some (_+1)`. -/
theorem antiShape_and_fetchNone :
    restrictDomainRule.apply [.values [.number] [[0]], .values [.number] [[0]]]
      (.correlate .anti corrPred (some 2) 0 1) =
      ⟨[.join .anti corrPred 2 0,
        .join .semi (predSwapSides 1 1 corrPred) 2 0,
        .union false 0 0], 0⟩ ∧
    restrictDomainRule.apply [.values [.number] [[0]], .values [.number] [[0]]]
      (.correlate .semi corrPred none 0 1) =
      .keep (.correlate .semi corrPred none 0 1) := by
  refine ⟨?_, rfl⟩
  simp [restrictDomainRule, DAG.read, tabulate, rowWidthProperty, predColsBelow, exprColsBelow, corrPred]

/-- The rule declines when the correlation predicate reaches outside the combined row width:
    no widths can be certified for the swap, so the node is kept. -/
theorem declines_outOfRangePred :
    restrictDomainRule.apply [.values [.number] [[0]], .values [.number] [[0]]]
      (.correlate .semi (.eq (.col 0) (.col 2)) (some 1) 0 1) =
      .keep (.correlate .semi (.eq (.col 0) (.col 2)) (some 1) 0 1) := rfl

/-- With no certified widths (a scan), the rule leaves the correlate untouched. -/
theorem declines_scanInput :
    restrictDomainRule.apply [.scan "outer", .scan "inner"]
      (.correlate .semi corrPred (some 1) 0 1) =
      .keep (.correlate .semi corrPred (some 1) 0 1) := rfl

/-- The magic set of the concrete outer domain: distinct bindings, NULL excluded by `=`. -/
theorem magicSetShape :
    (outerRows ++ outerRows).eraseDups.filter (fun b => test corrPred (([4] : Row) ++ b)) =
      ([([4] : Row)] : Table) := by decide

/-- Boundary: the empty inner block yields no magic-set match, so a `.semi` correlate keeps
    every outer row.  Together with `magicSetShape` this exercises the empty-data case. -/
theorem magicSetEmpty :
    (outerRows ++ outerRows).eraseDups.filter
        (fun b => test corrPred (([4] : Row) ++ b)) = [([4] : Row)] ∧
      (innerEmpty ++ innerEmpty).eraseDups.filter
        (fun b => test (predSwapSides 1 1 corrPred) (b ++ ([4] : Row))) = [] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Concrete regression independent of the optimizer: the correlate validates to three number
    columns and yields exactly the independently specified rows over the shared outer block,
    with NULL and duplicate keys. -/
theorem regression :
    plan.validate sources = checkSchema ∧
    plan.eval data = [expectedRows, expectedRows, outerRows] ∧
    emptyPlan.validate sources = checkSchema ∧
    emptyPlan.eval emptyData = [expectedEmpty, expectedEmpty, outerRows] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "subq.magic-decorrelate" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((restrictDomainRule.toPass "subq.magic-decorrelate").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (roots : List Nat) (inner : Table) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request roots inner strategy true)),
      db.Conforms sources →
      r.plan.validate (request roots inner strategy true).sources =
        (input inner roots).validate (request roots inner strategy true).sources ∧
      r.execute db backend = (input inner roots).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered,
    fun m db => (restrictDomainRule.toPass "subq.magic-decorrelate").preserves db m, ?_⟩
  intro strategy roots inner db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  exact r.execute_typed hd backend

/-! ### Optimizer integration

The registered rule is exercised through `Optimizer.optimize` at each search root
(`exact`, `bounded 1`, `hep 1`) and with the rule disabled. -/

private def check (strategy : Strategy) (enabled : Bool) (roots : List Nat) (inner : Table) :
    Bool := Id.run do
  let some r := opt.optimize (request roots inner strategy enabled) | return false
  let start := opt.objective (input inner roots)
  return r.execute data == [expectedRows, expectedRows, outerRows] &&
    r.plan.validate sources == checkSchema &&
    (if enabled then r.cost ≤ start else r.cost == start && r.plan == input inner roots)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem boundaries : (decorrelationRules.filter (·.id == "subq.magic-decorrelate")).length = 1 ∧
    descriptorOK = true := by decide

-- Exact root, bounded 1, hep 1: the registered rule is enabled.
#guard check .exact true [0, 0, 1] innerRows
#guard check (.bounded 1) true [0, 0, 1] innerRows
#guard check (.hep 1) true [0, 0, 1] innerRows

-- Disabled: the planner keeps the input and pays the baseline price.
#guard check .exact false [0, 0, 1] innerRows

def evidence : Evidence :=
  ⟨"subq.magic-decorrelate", ``restrictDomainRule, ``sound, ``Optimizer.optimize, ``regression,
   "Bounded semi correlate: the distinct outer bindings (union false i i) semi-joined into " ++
   "the inner block, with NULL and duplicate keys, an empty inner block, shared outer block " ++
   "and repeated roots."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg


end SummonDB.Tests.Coverage.SubqMagicDecorrelate
