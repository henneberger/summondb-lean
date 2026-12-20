import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MergeSetopFlatten
open DAG Verification

/-! ## `merge.setop-flatten` — flatten nested UNION ALL trees

`SummonDB.DAG.FlattenTopicRule` is both the production topic id and the registered
rule id (`SummonDB.Rules.SetOperation.Flatten`), registered in `standardRegistry`
through `setOperationFamily`.

Only `union true` (UNION ALL) roots are handled: `flattenUnionAll` rewrites
`i UNION ALL j` when `j` is itself a UNION ALL into a left-deep chain of
UNION ALL nodes, leaving UNION DISTINCT, INTERSECT, EXCEPT, and non-UNION roots
untouched.

In `nested` below, offsets are relative to the remaining tail (`DAG.prior`):
- node 0: `.union true 1 0` reads node 2 (`.scan "a"`) and node 1 (the inner union)
- node 1: `.union true 1 0` reads node 3 (`.scan "b"`) and node 2 (`.scan "a"`)
- node 2: `.scan "a"`
- node 3: `.scan "b"`
- node 4: `.scan "c"`
With roots `[0, 4]`, this is a valid multi-root DAG whose root 0 evaluates to
`a ++ (b ++ a)` and root 4 evaluates to `c`. -/

private def rules : List Rule := [FlattenTopicRule]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def nested : Graph :=
  [.union true 1 0, .union true 1 0, .scan "a", .scan "b", .scan "c"]

private def input : MultiRoot := ⟨nested, [0, 4]⟩

private def sources : Schemas := fun name =>
  if name == "a" then some [.number]
  else if name == "b" then some [.number]
  else if name == "c" then some [.number]
  else none

private def data : DB := fun name =>
  if name == "a" then [[1], [.null], [4]]
  else if name == "b" then [[4], [7]]
  else [[7], [9], [.null]]

/-- Independently specified expected rows for root 0: `a ++ (b ++ a)`. -/
private def expectedRows : Table := data "a" ++ (data "b" ++ data "a")

/-- Independently specified expected rows for root 4: `c`. -/
private def expectedC : Table := data "c"

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["merge.setop-flatten"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "merge.setop-flatten" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ### Independent expected rewrite

`flattenUnionAllRule.apply` on the outer `.union true 1 0` over the tail of `nested`
produces the left-deep replacement `[.union true 0 2, .union true 1 2]` over the tail
`[.union true 1 0, .scan "a", .scan "b", .scan "c"]`. -/
private def tail : Graph :=
  [.union true 1 0, .scan "a", .scan "b", .scan "c"]

private def flatGraph : Graph :=
  [.union true 0 2, .union true 1 2] ++ tail

private def flatPlan : MultiRoot := ⟨flatGraph, [0, 5]⟩

/-! ### Soundness of the registered rule, its all-database semantics and typed execution -/

theorem flatten_sound (db : DB) (g : Graph) (n : Node) :
    (flattenUnionAllRule.apply g n).result db g = n.exec db (read (tables db g)) :=
  flattenUnionAllRule.sound db g n

theorem sound :
    "merge.setop-flatten" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (flattenUnionAllRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, flatten_sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Independent regression: nested UNION ALL flattens, order preserved -/

private def distinctGraph : Graph :=
  [.union false 1 0, .union true 1 0, .scan "a", .scan "b", .scan "c"]

private def filterGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 1)) 0, .scan "a"]

theorem regression :
    -- metadata of the production topic rule
    FlattenTopicRule.id = "merge.setop-flatten" ∧
    FlattenTopicRule.phases = [.explore] ∧
    FlattenTopicRule.priority = 45 ∧
    -- the production rewrite produces the expected left-deep replacement
    (flattenUnionAllRule.apply tail (.union true 1 0)).nodes =
      [.union true 0 2, .union true 1 2] ∧
    -- input and flatPlan validate to the same multi-root schemas
    flatPlan.validate sources = input.validate sources ∧
    input.validate sources = some [[.number], [.number]] ∧
    -- row order is preserved exactly, including NULL and duplicate rows
    input.eval data = [expectedRows, expectedC] ∧
    flatPlan.eval data = [expectedRows, expectedC] ∧
    -- DISTINCT union is not flattened (bag/set semantics respected)
    (flattenUnionAllRule.apply tail (.union false 1 0)).nodes = [.union false 1 0] ∧
    -- a non-set-operation root is untouched
    (flattenUnionAllRule.apply [.scan "a"] (.filter (.gt (.col 0) (.lit 1)) 0)).nodes =
      [.filter (.gt (.col 0) (.lit 1)) 0] := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-! ### Optimizer behaviour: enabled vs disabled controls -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := r.execute data
  let schema := r.plan.validate sources
  return rows == input.eval data &&
    rows == [expectedRows, expectedC] &&
    schema == some [[.number], [.number]] &&
    r.cost ≤ opt.objective input

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! The rule offers a changed flattened candidate on the nested UNION ALL input,
and offers no changed candidate on DISTINCT union or non-UNION filter plans. -/
#guard Id.run do
  let some p := CertifiedPlan.check sources input | return false
  let offers := FlattenTopicRule.offer p.val
  let changed := offers.filter fun a => a.output.dag != input
  return !changed.isEmpty &&
    changed.all (fun a =>
      a.output.dag.eval data == [expectedRows, expectedC] &&
      a.output.dag.validate sources == some [[.number], [.number]])

#guard Id.run do
  let m : MultiRoot := ⟨[.union false 1 0, .scan "a", .scan "b"], [0]⟩
  let some p := CertifiedPlan.check sources m | return false
  return (FlattenTopicRule.offer p.val).all (fun a => a.output.dag == m)

#guard Id.run do
  let m : MultiRoot := ⟨filterGraph, [0]⟩
  let some p := CertifiedPlan.check sources m | return false
  return (FlattenTopicRule.offer p.val).all (fun a => a.output.dag == m)

/-! Disabled control keeps the original nested plan. -/
#guard Id.run do
  let some off := opt.optimize (request .exact false) | return false
  return off.plan == input &&
    off.execute data == [expectedRows, expectedC]

def evidence : Evidence :=
  ⟨"merge.setop-flatten", ``FlattenTopicRule, ``sound, ``Optimizer.optimize, ``regression,
   "Right-nested UNION ALL over shared scans with NULL and duplicate rows; DISTINCT and non-UNION roots left alone"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MergeSetopFlatten
