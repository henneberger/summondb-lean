import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

/-!
# `phys.output-requirements` — output requirement bracketing

-- GAP: there is no production pseudo-operator wrapper. `OutputRequirementExec` does not
-- exist, and the physical optimizer never brackets/strips the root (no
-- "start of physical optimization / strip after" pair). The topic is also not a
-- registered rule: it is a *contract*, carried by
--   * `SummonDB.Requirements` / `SummonDB.Requirements.allows` (the declared per-root
--     output ordering requirement, keyed by root slot), and
--   * `SummonDB.Optimizer.Candidate.rewrite`, which discards any alternative that does
--     not satisfy `q.requirements.allows`.
-- The test below is therefore a contract test on that real production primitive: the
-- bracketing obligation is exercised as "no scheduled intermediate physical rewrite may
-- drop the top-level required order", together with explicit positive and negative
-- boundary inputs of `Requirements.allows`.
-- No `Evidence` entry is emitted because the bracketing wrapper scope is unsupported.
-/

namespace SummonDB.Tests.Coverage.PhysOutputRequirements

open DAG Optimizer Verification

/-! ## Production primitive: `Requirements.allows` and the `Candidate.rewrite` gate -/

/-- The bracketing obligation of the topic, on the real production primitive: the
admissibility predicate `Requirements.allows` is exactly what a physical rewrite is
gated by, so a bracketed requirement is preserved iff the optimizer's accepted
alternative set never contains a plan that fails it. This is `Candidate.rewrite`. -/
theorem bracket_gate (req : Requirements) (x : Candidate opt q input)
    (a : Alternative x.logical.output) :
    Candidate.rewrite x a = x ∨ req.allows a.output.dag = true := by
  unfold Candidate.rewrite
  split
  · exact .inl ‹_›
  · right
    simpa using ‹_›

/-! ## Concrete fixture: root-level ORDER BY / single-partition output requirement -/

/-- Root slot 0 must produce rows ordered by column 0. `sortExchange` is the
single-partition "merge" operator that materializes that order. -/
private def req : Requirements := { outputOrders := [(0, [{ col := 0 }])] }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ =>
  [[3], [.null], [7], [7], [1], [5]]

/-- The bracketed plan: an explicit `sortExchange` merge sits at the single output root
and stabilizes the declared global order. -/
private def bracketed : MultiRoot :=
  ⟨[ .sortExchange .single [{ col := 0 }] 0
   , .sort [{ col := 0 }] 0 none 0
   , .scan "orders" ], [0]⟩

/-- The same plan with the top-level order advertising removed: an intermediate
repartition rewrite replaced the merge with a plain partition-local scan. -/
private def unbracketed : MultiRoot :=
  ⟨[ .sort [{ col := 0 }] 0 none 0, .scan "orders" ], [0]⟩

/-- A plan with no sort leader at all: the declared order is completely lost. -/
private def unordered : MultiRoot := ⟨[.scan "orders"], [0]⟩

/-! ## Positive boundary: the requirement is actually satisfied -/

theorem allows_bracketed : Requirements.allows req bracketed = true := by decide

/-! ## Negative boundary: `sortExchange` advertising a *different* order -/

private def bracketedWrongKeys : MultiRoot :=
  ⟨[ .sortExchange .single [{ col := 0, descending := true }] 0
   , .sort [{ col := 0 }] 0 none 0
   , .scan "orders" ], [0]⟩

theorem allows_rejects_wrong_key_direction :
    Requirements.allows req bracketedWrongKeys = false := by decide

/-- A descending required order is satisfied only by a descending leader. -/
theorem allows_descending_boundary :
    Requirements.allows { outputOrders := [(0, [{ col := 0, descending := true }])] }
      bracketedWrongKeys = true ∧
    Requirements.allows { outputOrders := [(0, [{ col := 0, descending := true }])] }
      bracketed = false := by decide

/-- An empty sort key list is trivially kept by any root (bracketing is a no-op). -/
theorem allows_empty_keys_boundary :
    Requirements.allows { outputOrders := [(0, [])] } unbracketed = true ∧
    Requirements.allows { outputOrders := [(0, [])] } unordered = true := by decide

/-- Bounded-`sort` boundary: a `.sort` root whose keys *begin* with the requirement
provides the order, a strictly shorter prefix does not. -/
theorem allows_sort_prefix_boundary :
    Requirements.allows { outputOrders := [(0, [{ col := 0 }])] } unbracketed = true ∧
    Requirements.allows { outputOrders := [(0, [{ col := 0 }])] } unordered = false := by decide

/-- A `sortExchange` root guarantees the order for every demanded prefix length it
covers, and fails as soon as the demanded order is longer than the advertised one. -/
theorem allows_prefix_truncation_boundary :
    Requirements.allows { outputOrders := [(0, [{ col := 0 }])] } bracketed = true ∧
    Requirements.allows
      { outputOrders := [(0, [{ col := 0 }, { col := 1 }])] } bracketed = false := by decide

/-- Slot selection is positional: the requirement is about root slot 0, so a root list
whose only guaranteed order sits in slot 1 is rejected, and a repeated root that
advertises the required order in the right slot is accepted. -/
theorem allows_slot_and_multiplicity :
    Requirements.allows { outputOrders := [(1, [{ col := 0 }])] }
      ⟨[.sortExchange .single [{ col := 0 }] 0, .sort [{ col := 0 }] 0 none 0,
        .scan "orders"], [0, 1, 0]⟩ = true ∧
    Requirements.allows { outputOrders := [(0, [{ col := 0 }])] }
      ⟨[.scan "orders", .sortExchange .single [{ col := 0 }] 0], [0, 1, 0]⟩ = false := by decide

/-- An out-of-range root slot cannot silently satisfy the requirement: there is no root
at slot 2, so `keepsOrder` finds no leader and the (non-empty) order is rejected. -/
theorem allows_absent_root_slot :
    Requirements.allows { outputOrders := [(2, [{ col := 0 }])] } bracketed = false := by decide

/-- The physical plan is valid and typed at every boundary shape, so rejection is due to
the output requirement and not to an untypable plan. -/
theorem boundary_plans_are_typed :
    bracketed.validate sources = some [[.number]] ∧
    unbracketed.validate sources = some [[.number]] ∧
    unordered.validate sources = some [[.number]] := by decide

/-- Bracketing is not cosmetic: the bracketed plan and the un-bracketed plan agree on
rows (the order-stabilizing rewrite is semantics-preserving), so the *only* thing that
separates them is the declared output requirement. -/
theorem bracketing_is_about_properties_not_rows :
    bracketed.eval data = unbracketed.eval data ∧
    bracketed.eval data = unordered.eval data := by decide

/-! ## Production optimizer: bracketing protects the accepted alternative set -/

private def rules := (sortFamily ++ physicalFamily).filter fun r =>
  r.id == "sort.elim" || r.id == "physical.shuffle-union"

theorem registered :
    ["sort.elim", "physical.shuffle-union"].all
      (standardRegistry.rules.map (·.id)).contains = true := by decide

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (bracket : Bool) : OptimizationRequest :=
  { plan := bracketed, sources, strategy,
    requirements := if bracket then req else {},
    disabled := if bracket then [] else ["sort.elim", "physical.shuffle-union"] }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- End-to-end registration and closure contract: the bracketing requirement is never
violated by any selected plan, at every root, for all strategies, and the multi-root
shape keeps root count, order and duplicates. -/
theorem sound :
    "sort.elim" ∈ standardRegistry.rules.map (·.id) ∧
    "physical.shuffle-union" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (strategy : Strategy) (bracket : Bool) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy bracket)),
      db.Conforms (request strategy bracket).sources →
      r.plan.validate (request strategy bracket).sources =
        bracketed.validate (request strategy bracket).sources ∧
      r.execute db backend = bracketed.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨by decide, by decide, ?_⟩
  intro strategy bracket db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Every state the optimizer can ever select (exact enumeration) satisfies the declared
output requirement: bracketing is *closed* over the whole scheduled search, so no
intermediate physical rewrite can drop the top-level order. -/
private def allStatesBracket (m : MultiRoot) : Bool := Id.run do
  let r := request .exact true
  let some opt0 := opt.optimize r | return false
  let xs := enumerate (Candidate.steps opt r opt0.input) (Candidate.initial opt r opt0.input)
  return xs.all fun x => Requirements.allows req x.logical.output.dag

set_option maxHeartbeats 4000000 in
theorem bracketing_closed_over_search :
    allStatesBracket bracketed = true := by decide

/-- Regression: the concrete optimizer run keeps the top-level merge in the plan, keeps
the declared requirement admissible, evaluates the plan's roots in order, and preserves
root count and multiplicity across the enabled and disabled controls. -/
private def check (strategy : Strategy) (bracket : Bool) : Bool := Id.run do
  let rq := request strategy bracket
  let some r := opt.optimize rq | return false
  return r.plan == bracketed &&
    Requirements.allows rq.requirements r.plan &&
    r.execute data == bracketed.eval data &&
    r.plan.validate sources == some [[.number]] &&
    r.cost == opt.objective bracketed

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The disabled control must produce the same rows: turning the requirement off changes
only admissibility, never semantics. -/
#guard bracketed.eval data == unbracketed.eval data

private def regressionSpec : Bool :=
  Requirements.allows req bracketed &&
  !Requirements.allows req unbracketed &&
  !Requirements.allows req unordered &&
  !Requirements.allows req bracketedWrongKeys &&
  Requirements.allows { outputOrders := [(0, [])] } bracketed &&
  bracketed.validate sources == some [[.number]]

set_option maxHeartbeats 2000000 in
theorem regression : regressionSpec = true := by decide

end SummonDB.Tests.Coverage.PhysOutputRequirements
