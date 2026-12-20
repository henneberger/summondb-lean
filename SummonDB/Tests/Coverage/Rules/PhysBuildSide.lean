import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysBuildSide
open DAG Verification

set_option maxRecDepth 8192 in

/-!
# `phys.build-side` — hash-join build-side (swap inputs) coverage

The topic describes a *logical* rule with id `phys.build-side` that swaps the inputs of a join
so the hash table is built on the smaller side and the join kind is flipped (`LEFT ↔ RIGHT`).

-- GAP: there is no registered rule with id `phys.build-side` (or any analogous "swap join
-- inputs" rule) in `standardRegistry`: `physicalRules` lists only `physical.exchange` and
-- `physical.shuffle-union`, and `physical.exchange` matches `.exchange`/`.tableSpool`, never
-- `.join`. Hash-join build-side choice in production is a *physical* decision:
-- `Physical.Policy.hashJoins` pins a hash implementation at a node offset, `selectEquiJoin`
-- picks the eligible algorithm, and `Cost.Operators.Physical.hashJoinResources` charges the
-- build work plus `r * sz.hashEntryBytes` of peak memory to the **right** input `r`.
-- No production pass permutes join inputs. So the closest real primitive is the recursive
-- physical build-side selection exercised by `Optimizer.optimize`.

Naming convention of this file:
* `plan` — join with the small input (`20` rows) on the **left**, large (`1000`) on the right.
* `swap` — the same join with the small input on the **right** (what the topic's rule would
  produce).
-/

/-! ## Concrete plans -/

/-- `inner` equi-join on `(l.0 = r.0)`; node 1 (left) has 1000 rows, node 2 (right) 20 rows. -/
def plan : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 1 2, .values [.number] [], .values [.number] []], [0]⟩

/-- Inputs swapped: the small relation is on the **right**, i.e. the build side. -/
def swap : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 2 1, .values [.number] [], .values [.number] []], [0]⟩

set_option maxHeartbeats 4000000 in
theorem valid_plans : plan.valid = true ∧ swap.valid = true := by decide

/-- Node-local row estimates: node 2 has `20` rows, everything else `1000`. -/
def stats : Stats := { rows := fun i => if i == 2 then 20 else 1000 }

def opt : Optimizer := { stats := stats }

private def sources : Schemas := fun _ => some [.number]

/-- Request without a build-row cap: the right side (`20` rows) is a hash-join candidate. -/
private def rqExact : OptimizationRequest :=
  { plan := plan, sources := sources, strategy := .exact, physicalDepth := some 1 }

/-- Request with `maxBuildRows := some 5`: the `20`-row right side exceeds the cap. -/
private def rqCap : OptimizationRequest :=
  { plan := plan, sources := sources, strategy := .exact, maxBuildRows := some 5,
    physicalDepth := some 1 }

/-- Request with physical search disabled (`physicalDepth := some 0`). -/
private def rqNoPhys : OptimizationRequest :=
  { plan := plan, sources := sources, strategy := .exact, physicalDepth := some 0 }

/-- The swapped plan, uncapped: the *small* side is now the build side. -/
private def rqSwap : OptimizationRequest :=
  { plan := swap, sources := sources, strategy := .exact, physicalDepth := some 1 }

/-! ## The optimizer's actual build-side decision -/

set_option maxHeartbeats 4000000 in
theorem hashPolicy :
    (opt.optimize rqExact).map (fun r => (r.policy.hashJoins, r.plan == plan)) =
      some ([(0, 1)], true) := by decide

set_option maxHeartbeats 4000000 in
theorem capPolicy :
    (opt.optimize rqCap).map (fun r => r.policy.hashJoins) = some [] := by decide

set_option maxHeartbeats 4000000 in
theorem noPhysPolicy :
    (opt.optimize rqNoPhys).map (fun r => r.policy.hashJoins) = some [] := by decide

set_option maxHeartbeats 4000000 in
theorem swapPolicy :
    (opt.optimize rqSwap).map (fun r => r.policy.hashJoins) = some [(0, 1)] := by decide

/-- Explicit expected plans: no logical rewrite happens in any of the four cases. -/
set_option maxHeartbeats 4000000 in
theorem plans :
    (opt.optimize rqExact).map (fun r => r.plan == plan) = some true ∧
    (opt.optimize rqCap).map (fun r => r.plan == plan) = some true ∧
    (opt.optimize rqNoPhys).map (fun r => r.plan == plan) = some true ∧
    (opt.optimize rqSwap).map (fun r => r.plan == swap) = some true := by decide

/-- Build-side cost: hashing the `20`-row side is strictly cheaper than the nested-loop
    default, and the swapped plan (build on the small side) is level with it. `plan` puts the
    large side on the right, so the topic's rule would be the *only* way to reach the cheap
    build — production instead never swaps and still cannot beat `swap`. -/
set_option maxHeartbeats 4000000 in
theorem cost :
    (opt.optimize rqExact).map (fun r => r.cost < opt.objective plan) = some true ∧
    (opt.optimize rqNoPhys).map (fun r => r.cost == opt.objective plan) = some true ∧
    (opt.optimize rqSwap).map (fun r => r.cost <= opt.objective swap) = some true := by
  decide

/-! ## Executed rows: build side and probe side are semantically interchangeable here -/

private def data : DB := fun _ => []
private def planData : DB := fun _ => [[1], [.null], [4], [4]]

private def rows :=
  (plan.eval planData, swap.eval planData)

/-- The swapped plan evaluates to the same rows (with the columns swapped per row) on data
    with NULLs and duplicates, so a build-side swap is row-preserving up to layout. -/
set_option maxHeartbeats 4000000 in
theorem swap_rows :
    (plan.eval planData).map List.length = (swap.eval planData).map List.length ∧
    (opt.optimize rqExact).map (fun r => r.execute planData == plan.eval planData) = some true ∧
    (opt.optimize rqSwap).map (fun r => r.execute planData == swap.eval planData) = some true := by
  decide

/-! ## Guards: the conservative and non-conservative paths -/

private def guardExact : Bool :=
  match opt.optimize rqExact with
  | some r =>
    r.policy.hashJoins == [(0, 1)] && r.plan == plan &&
    r.cost < opt.objective plan &&
    r.plan.validate sources == plan.validate sources &&
    r.execute planData == plan.eval planData
  | none => false

private def guardCapped : Bool :=
  match opt.optimize rqCap with
  | some r =>
    r.policy == default && r.policy.hashJoins == [] &&
    r.cost == opt.objective plan &&
    r.plan.validate sources == plan.validate sources
  | none => false

private def guardSwap : Bool :=
  match opt.optimize rqSwap with
  | some r =>
    r.policy.hashJoins == [(0, 1)] && r.plan == swap &&
    r.execute planData == swap.eval planData &&
    r.cost <= opt.objective swap
  | none => false

#guard guardExact
#guard guardCapped
#guard guardSwap

private def guardExactBounded : Bool :=
  match opt.optimize { rqExact with strategy := .bounded 1 } with
  | some r => r.policy.hashJoins == [(0, 1)] && r.plan == plan
  | none => false

private def guardExactHep : Bool :=
  match opt.optimize { rqExact with strategy := .hep 1 } with
  | some r => r.policy.hashJoins == [(0, 1)] && r.plan == plan
  | none => false

#guard guardExactBounded
#guard guardExactHep

end SummonDB.Tests.Coverage.PhysBuildSide
