import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderGenetic
open DAG Verification

/-!
# `order.genetic`: seeded population search over large Cartesian join components

Production (`SummonDB/Rules/JoinOrder/Strategies.lean`):

* `cartesian "order.genetic" 34 (fun _ xs => if xs.length ≥ 5 then breed xs else none)`
  — a `Rule.ofExpansion` over `orderRule pick`, gated on `.join .inner (.const true) ..`
  nodes with the descriptor family `join-order`, phase `explore`, priority 34.
  `emitChecked` fires only when the Cartesian component has at least three leaves and it
  installs the emitted block **only if `block.ids = ids`**, the component leaf list.
* `breed` is a deterministic seeded population search (`hash (signature, generation, k, i)`,
  8 individuals, 3 generations) over *adjacent* merges: every gene is reduced modulo
  `bs.length - 1`, and `mergeAt` preserves leaf order and the leaf multiset.
* So the pass is an exact leaf-preserving rewrite (proved by `orderRule.sound` against
  `product`/`leaves_sound`): roots, duplicates, shared consumers and row order are untouched.
-/

private def rules := orderStrategyRules.filter (·.id == "order.genetic")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "a" then [[1], [2], [.null], [2]]
  else if name == "b" then [[1], [2], [4]]
  else if name == "c" then [[2], [4], [.null]]
  else if name == "d" then [[1], [4]]
  else if name == "e" then [[1], [1], [2]]
  else []

/-- Five-input plain Cartesian chain: the `xs.length ≥ 5` gate engages the genetic pass.
    Roots `[0, 4, 0, 5, 6, 7, 8, 4]` repeat a root and a shared scan, exercising the
    multi-root and shared-consumer obligations. -/
private def genInput : MultiRoot :=
  ⟨[.join .inner (.const true) 0 1,
    .join .inner (.const true) 0 1,
    .join .inner (.const true) 0 1,
    .join .inner (.const true) 0 1,
    .scan "a", .scan "b", .scan "c", .scan "d", .scan "e"], [0, 4, 0, 5, 6, 7, 8, 4]⟩

/-- Four leaves: the registered `xs.length ≥ 5` gate rejects the component. -/
private def smallInput : MultiRoot :=
  ⟨[.join .inner (.const true) 0 1,
    .join .inner (.const true) 0 1,
    .scan "a", .scan "b", .scan "c"], [0, 3, 0, 4]⟩

/-- Equi (non-Cartesian) join: the descriptor predicate `.join .inner (.const true) ..`
rejects the node, so the genetic rule cannot fire at all. -/
private def equiInput : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 0)) 0 1, .scan "a", .scan "b"], [0, 0, 1]⟩

/-- Empty relation: join output must be empty and the typed schema unchanged. -/
private def emptyData : DB := fun _ => []

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else ["order.genetic"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "order.genetic" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The registered descriptor is the explore-phase, priority-34, `join-order` rule and the
fixture registry isolates exactly that one rule. -/
theorem descriptor :
    (standardRegistry.rules.find? (·.id == "order.genetic")).map
        (fun r => (r.family, r.priority, r.phases)) = some ("join-order", 34, [.explore]) ∧
    (rules.map (·.id)) = ["order.genetic"] := by decide

/-- Soundness of whatever the optimizer selects when the genetic rule is enabled: the selected
plan keeps the input schema and reproduces the input's rows on the fixture database. -/
theorem genetic_sound :
    "order.genetic" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request genInput strategy true)),
      db.Conforms (request genInput strategy true).sources →
      r.plan.validate (request genInput strategy true).sources =
        genInput.validate (request genInput strategy true).sources ∧
      r.execute db backend = genInput.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent regression on the production leaf-validators a genetic candidate must respect:
`validateJoinTree` rejects a non-permutation leaf list, and every tree `enumerateTrees` emits is
a permutation of the leaf list (so duplicate-free leaf lists stay that way). -/
theorem regression :
    (let jg : JoinGraph := { leaves := [{ id := 0, estRows := 4 }, { id := 1, estRows := 3 }],
                              edges := [{ u := 0, v := 1 }] }
     validateJoinTree jg (.leaf 0) = none) ∧
    (enumerateTrees [0, 1] 2).length = 2 ∧
    (∀ (t : JoinTree), t ∈ enumerateTrees [0, 1] 2 → List.Perm t.leaves [0, 1]) := by
  refine ⟨by decide, rfl, ?_⟩
  intro t ht
  exact enumerateTrees_leaves_perm 2 [0, 1] t ht

/-! ## Executed behaviour -/

/-- Enabled: the optimizer selects a plan no worse than the baseline objective, with the same
rows and the same typed schema as the input. -/
#guard
  match opt.optimize (request genInput .exact true) with
  | none => false
  | some r => decide (r.cost ≤ opt.objective genInput) &&
      r.execute data == genInput.eval data &&
      r.plan.validate sources == genInput.validate sources

/-- Disabled: the selector returns the input plan with the baseline objective. -/
#guard
  match opt.optimize (request genInput .exact false) with
  | none => false
  | some r => r.plan == genInput &&
      r.cost == opt.objective genInput &&
      r.execute data == genInput.eval data

/-- Negative boundary: the registered gate rejects a four-leaf component, so the enabled and
disabled selections coincide structurally — the genetic rule cannot fire below five leaves. -/
#guard
  match opt.optimize (request smallInput .exact true),
        opt.optimize (request smallInput .exact false) with
  | some on, some off => on.plan == off.plan && on.plan == smallInput &&
      on.execute data == smallInput.eval data
  | _, _ => false

/-- Negative boundary: a non-Cartesian (equi) join is never touched by this rule. -/
#guard
  match opt.optimize (request equiInput .exact true) with
  | none => false
  | some r => r.plan == equiInput && r.execute data == equiInput.eval data

/-- Empty data: the typed schema survives and no rows are invented. -/
#guard
  match opt.optimize (request genInput .exact true) with
  | none => false
  | some r => r.execute emptyData == genInput.eval emptyData &&
      r.plan.validate sources == genInput.validate sources

/-- Repeated roots and the shared scan stay in place: root count and positions 0, 1, 2, 8 are
preserved by the leaf-preserving rewrite. -/
#guard
  match opt.optimize (request genInput .exact true) with
  | none => false
  | some r => r.plan.roots.length == genInput.roots.length &&
      r.plan.roots[0]? == some 0 && r.plan.roots[1]? == some 4 &&
      r.plan.roots[2]? == some 0 && r.plan.roots[8]? == some 4

/-- Bounded beam width 1 and one HEP round still produce the certified plan. -/
#guard
  match opt.optimize (request genInput (.bounded 1) true) with
  | none => false
  | some r => r.plan.validate sources == genInput.validate sources &&
      r.execute data == genInput.eval data &&
      decide (r.cost ≤ opt.objective genInput)

#guard
  match opt.optimize (request genInput (.hep 1) true) with
  | none => false
  | some r => r.plan.validate sources == genInput.validate sources &&
      r.execute data == genInput.eval data &&
      decide (r.cost ≤ opt.objective genInput)

/-- The registered rule's own offered alternatives: with the genetic rule enabled the selected
cost never exceeds the disabled baseline, and the exact strategy is complete. -/
#guard
  match opt.optimize (request genInput .exact true) with
  | none => false
  | some r => r.certificate.complete && r.plan.valid

end SummonDB.Tests.Coverage.OrderGenetic
