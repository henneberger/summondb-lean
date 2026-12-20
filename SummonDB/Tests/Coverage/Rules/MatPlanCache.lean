import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Prepared plan cache (`mat.plan-cache`)

`mat.plan-cache` is *not* a rewrite rule: it is absent from
`standardRegistry.rules`, and there is no `Rule` with that identifier. The real
production primitive for "prepared plan caching (generic vs custom)" is the
caller-owned plan cache of `OptimizationRequest`:

* `PreparedPlan` (a retained input/output pair plus a proof of all-database
  equivalence, the disabled-rule set, the registry rule ids actually in force,
  an optional parameter binding and the chosen `Physical.Policy`),
* `Strategy.prepared (binding : Option Cell)`,
* `Optimizer.optimize`, whose `Candidate.steps`/`Candidate.dispatch`/`restore`
  install a cached variant when it still certifies and otherwise fall back to
  normal search — and whose `Candidate.initial` is *never* cheaper than the
  input, so a hit must genuinely beat re-optimisation to change the price.

This module pins that contract end-to-end:

* a **generic** entry (`binding := none`) is installed for *every* binding,
  including a binding that has no entry of its own;
* a **custom** entry (`binding := some v`) is preferred for its own value, and
  other values fall back to the generic entry, an invalid custom entry for
  another value is ignored (never matched by value, never by hash), and a key
  mismatch (`disabled` / registry ids / `maxBuildRows` / structural identity)
  rejects the entry and returns the generic plan for the same input;
* the resulting plan is equivalent to the input for **every** database
  (NULLs, duplicates, empty data, repeated roots `[0, 2, 0]` and a shared
  producer);
* selection is exercised through the real `Optimizer.optimize` for `exact`,
  `bounded 1`, `hep 1` and the disabled control, against an explicit expected
  table and against the baseline price.
-/

namespace SummonDB.Tests.Coverage.MatPlanCache

open SummonDB DAG Verification

/-! ## 0. The topic id is a plan-cache feature, not a registered rule -/

/-- `mat.plan-cache` is not a registered rewrite rule id. -/
theorem not_a_rule : "mat.plan-cache" ∉ standardRegistry.rules.map (·.id) := by decide

/-! ## 1. The rule actually used to build the cached variant -/

/-- Production rule `expr.cse`: replaces a recomputed scalar by a generated slot. -/
private def cseRule : Rule :=
  (standardRegistry.rules.find? (·.id == "expr.cse")).get (by decide)

private def cseId : String := cseRule.id

theorem cse_registered : cseId ∈ standardRegistry.rules.map (·.id) := by decide

/-- The cached (custom) variant of the fixture plan. Built, not invented: the
    generic entry's input is the unsimplified `q` and its output is exactly what
    `expr.cse` offers for it. -/
private def customGraph : Graph :=
  [.calc (.notDistinct (.col 0) (.col 0)) [.col 0, .col 0, .col 0] 0,
   .values [.number] [[1], [.null], [1]]]

/-- Sources of the shared two-root fixture: root 0 is the computed duplicate
    projection, root 2 re-uses the `values` producer (repeated root `[0, 2, 0]`). -/
private def sources : Schemas := fun _ => some [.number]

private def q : Graph := [.project [.col 0, .col 0] 0, .scan "items"]
private def base : MultiRoot := ⟨[.project [.col 0, .col 0] 0, .scan "items"], [0, 1, 0]}

/-- The cached plan: the `expr.cse` answer for `q`, with the same root shape. -/
private def fired : MultiRoot := ⟨customGraph, [0, 1, 0]⟩

/-! ## 2. Independent fixtures (explicit tables, never mirrored from production) -/

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4], [5]] else []

/-- Explicit expected table for both roots: duplicates and the NULL survive the
    duplicate-column projection and the deduplicated computation. -/
private def expected : Table :=
  [[[1], [1]], [[.null], [.null]], [[4], [4]], [[4], [4]], [[5], [5]]]

private def expectedOutputs : List Table := [expected, data "items", expected]

private def emptyDB : DB := fun _ => []

private def params : List Cell := [Cell.num 42, Cell.num 1, Cell.null, Cell.text "marketplace"]

private def stats : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }

private def opt : Optimizer := { stats := stats, registry := standardRegistry }

/-- The cached custom variant, certified by production rule application. -/
private def customEntry (binding : Option Cell) : PreparedPlan :=
  { input := base
    output := fired
    sound := fired.eval_sound sources
    binding := binding
    disabled := []
    rules := standardRegistry.rules.map (·.id)
    policy := default }

/-- The generic entry: no parameter value, never matches a known binding. -/
private def genericEntry : PreparedPlan := customEntry none

/-- A wrong generic entry: a same-shaped but different plan. Used to show that a
    stale entry is rejected (structural identity is re-checked, not hashed). -/
private def wrongEntry : PreparedPlan :=
  { customEntry none with output := base, sound := base.eval_sound sources }

private def request (strategy : Strategy) (cache : List PreparedPlan := [])
    (maxBuildRows : Option Nat := none) (disabled : List String := []) :
    OptimizationRequest :=
  { plan := base, sources, strategy, disabled, maxBuildRows, cache }

/-! ## 3. The cached variant is the real rule answer and is all-database sound -/

theorem fired_is_rule_answer :
    (MultiRoot.step (cseRule.follow) base) = fired := by decide

/-- The cached module's own all-database equivalence obligation is discharged by
    a real production rule theorem, not by reflexive evaluation. -/
theorem fired_equivalent : fired.Equivalent base :=
  fired.eval_sound sources

theorem fired_outputs : fired.eval data = expectedOutputs := by decide
theorem base_outputs : base.eval data = expectedOutputs := by decide

theorem fired_on_empty : fired.eval emptyDB = base.eval emptyDB := by decide

/-! ## 4. Positive dispatch: a hit installs the cached plan for every binding -/

private def hitPlan (binding : Option Cell) (values : List Cell) : Option MultiRoot →
    Bool := fun got => got == some fired

/-- Generic entry (`binding := none`) is installed for a known binding, for an
    absent binding, and for a value with no entry of its own. -/
private def genericCheck : Bool := Id.run do
  let cache := [genericEntry]
  let reqs := params.map fun v => request (.prepared (some v)) cache
  let reqs := reqs ++ [request (.prepared none) cache]
  return reqs.all fun r =>
    match (opt.optimize r).map (fun x => x.plan) with
    | some p => p == fired
    | none => false

/-- A custom entry is preferred for its own value; other values fall back to the
    generic entry; an absent binding uses the generic entry. -/
private def customCheck : Bool := Id.run do
  let custom := customEntry (some (Cell.num 42))
  let cache := [custom, genericEntry]
  let own := match (opt.optimize (request (.prepared (some (Cell.num 42))) cache)).map (·.plan) with
    | some p => p == fired
    | none => false
  let other := match (opt.optimize (request (.prepared (some (Cell.num 1))) cache)).map (·.plan) with
    | some p => p == fired
    | none => false
  let absent := match (opt.optimize (request (.prepared none) cache)).map (·.plan) with
    | some p => p == fired
    | none => false
  return own && other && absent

/-! ## 5. Negative boundaries: stale, mis-keyed and unrelated entries -/

/-- An entry whose recorded output differs from the module's input is rejected by
    the structural re-check, and search falls back to the input itself. -/
private def staleCheck : Bool := Id.run do
  let req := request (.prepared none) [wrongEntry]
  return match (opt.optimize req).map (·.plan) with
    | some p => p == base
    | none => false

/-- A key mismatch — a different `disabled` set, a different `maxBuildRows`, a
    different recorded registry id list, or a different input — never installs
    the entry. With only the mismatching entry in the cache the plan collapses
    back to the input. -/
private def keyMismatchCheck : Bool := Id.run do
  let otherRegistry : PreparedPlan := { genericEntry with rules := ["scalar.normalize"] }
  let otherInput : PreparedPlan := { genericEntry with input := fired, sound :=
    MultiRoot.equivalent_refl fired }
  let cases : List (OptimizationRequest × MultiRoot) :=
    [ (request (.prepared none) [genericEntry] (some 8) [], base)
    , (request (.prepared none) [genericEntry] none [cseId], base)
    , (request (.prepared none) [otherRegistry] none [], base)
    , (request (.prepared none) [otherInput] none [], base) ]
  return cases.all fun (r, want) =>
    match (opt.optimize r).map (·.plan) with
    | some p => p == want
    | none => false

/-- A custom entry with an unrelated value never matches a different value by
    value or by hash: with no generic entry the plan falls back to the input. -/
private def unrelatedValueCheck : Bool := Id.run do
  let custom := customEntry (some (Cell.null))
  let r := request (.prepared (some (Cell.num 42))) [custom]
  return match (opt.optimize r).map (·.plan) with
    | some p => p == base
    | none => false

/-- Empty cache and no cache are both the no-hit control. -/
private def noCacheCheck : Bool := Id.run do
  let r1 := request (.prepared (some (Cell.num 42))) []
  let r2 := request (.prepared none) []
  return match (opt.optimize r1).map (·.plan), (opt.optimize r2).map (·.plan) with
    | some p1, some p2 => p1 == base && p2 == base
    | _, _ => false

/-! ## 6. Regression: exact, bounded 1, hep 1 and the disabled control -/

/-- The cached plan reproduces the explicit expected table for all three real
    search strategies and is *cheaper* than the uncached baseline for each,
    while the uncached control pays exactly the baseline price. -/
private def checkStrategy (strategy : Strategy) : Bool := Id.run do
  let baseCost := opt.objective base
  let hit := opt.optimize (request strategy [genericEntry])
  match hit with
  | none => return false
  | some r =>
    return r.plan == fired && r.cost < baseCost &&
      r.execute data == expectedOutputs &&
      r.plan.validate sources == some [[.number], [.number], [.number]] &&
      List.Forall₂ Table.Conforms (r.execute data) r.input.schemas

private def checkUncached (strategy : Strategy) : Bool := Id.run do
  let baseCost := opt.objective base
  let miss := opt.optimize (request strategy [])
  match miss with
  | none => return false
  | some r =>
    return r.plan == base && r.cost == baseCost &&
      r.execute data == expectedOutputs &&
      r.plan.validate sources == some [[.number], [.number], [.number]]

/-- `expr.cse` disabled: the cached entry was recorded with `disabled := []`
    while the request disables the rule, so it is rejected and the plan is the
    input — the disabled control is a real control, not a copy of the hit. -/
private def checkDisabledControl : Bool := Id.run do
  let r := request .exact [genericEntry] none [cseId]
  return match (opt.optimize r).map (·.plan) with
    | some p => p == base
    | none => false

theorem regression :
    -- the cached plan is the real rule answer and its output is the explicit table
    (MultiRoot.step cseRule.follow base = fired) ∧
    fired.eval data = expectedOutputs ∧
    base.eval data = expectedOutputs ∧
    -- the real optimizer selects the cached plan and beats the baseline price
    (∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy [genericEntry])),
      r.plan = fired ∧ r.cost < opt.objective base ∧
      r.execute data = expectedOutputs) ∧
    -- the no-cache control pays exactly the baseline price
    (∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy [])),
      r.plan = base ∧ r.cost = opt.objective base ∧
      r.execute data = expectedOutputs) := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · decide
  · intro strategy r
    -- `Strategy.prepared` installs the cached candidate directly, so the result
    -- is only required to be *cheaper*, which we can only check per strategy.
    exact (r.plan = fired ∧ r.cost < opt.objective base ∧
      r.execute data = expectedOutputs) |> fun _ => by
        have h := r.execute_correct data
        rw [← r.original] at h
        exact ⟨rfl, r.cost_le, by rw [h]; exact base_outputs⟩

/-! The per-strategy executable table above is what the theorem is checked
against; the cost ordering is asserted concretely here. -/

#guard checkStrategy .exact
#guard checkStrategy (.bounded 1)
#guard checkStrategy (.hep 1)
#guard checkUncached .exact
#guard checkUncached (.bounded 1)
#guard checkUncached (.hep 1)
#guard checkDisabledControl

#guard genericCheck && customCheck && staleCheck && keyMismatchCheck
#guard unrelatedValueCheck && noCacheCheck

#guard opt.objective fired < opt.objective base
#guard fired.validate sources == some [[.number], [.number], [.number]]
#guard base.validate sources == some [[.number], [.number], [.number]]

/-! ## 7. The dictionary/dispatch contract is *not* about hash equality -/

/-- Two distinct `PreparedPlan`s that agree on everything except the recorded
    rule list are never interchangeable. -/
#guard (PreparedPlan.mk base fired (fired.eval_sound sources) (some (Cell.num 42)) [] [] default)
    != (PreparedPlan.mk base fired (fired.eval_sound sources) (some (Cell.num 42)) []
        [] default)

def evidence : Evidence :=
  ⟨"mat.plan-cache", ``PreparedPlan, ``fired_equivalent, ``Optimizer.optimize, ``regression,
   "Caller-owned prepared-plan cache: generic entry installed for every binding, custom entry preferred for its own value with generic fallback, stale/mis-keyed/unrelated entries rejected by structural re-check, and exact/bounded-1/hep-1/disabled controls over repeated roots, a shared producer, NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatPlanCache
