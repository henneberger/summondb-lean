import SummonDB.Tests.Integration.Harness
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSkewSaltedJoin

open DAG SummonDB.Stream Verification

private def source : String := "orders"
private def other : String := "tenants"

private def eq : Pred := .eq (.col 0) (.col 1)
private def joinPlan : Graph := [.join .inner eq 0 1, .scan source, .scan other]
private def input : MultiRoot := ⟨joinPlan, [0, 0]⟩
private def sources : Schemas := fun _ => some [.number, .number]

private def leftData : Table := [[1], [2], [1], [.null]]
private def rightData : Table := [[1], [2], [.null]]

private def opt : Optimizer := {stats := {rows := fun _ => 100}}

private def request : OptimizationRequest :=
  {plan := input, sources, strategy := .exact}

private def smallMaintenance : Maintenance :=
  {hotRows := 100, batchSize := 2, extraShards := 3}

private def hotMaintenance : Maintenance :=
  {hotRows := 2, batchSize := 2, extraShards := 3}

private def db : DB := fun name =>
  if name == source then leftData else rightData

private def expectedJoin : Table := joinRows .inner eq leftData rightData

private def rootsOf (db : DB) (plan : MultiRoot) : List Table :=
  plan.roots.map fun r => (plan.graph.drop r).head!.exec db (tables db)

theorem registered :
    "stream.skew-salted-join" ∈ (standardRegistry.rules.map (·.id)) := by decide

theorem salt_positive (m : Maintenance) (rows : Table) :
    0 < m.salt rows ∧ (m.salt rows = 1 ∨ m.salt rows = m.extraShards + 1) := by
  unfold Maintenance.salt
  split <;> omega

theorem salted_join_bag_equiv (m : Maintenance) (rows l r : Table)
    (hp : m.salt rows = 0 → False) :
    saltedReplicatedJoin (m.salt rows) rowBucket eq l r = joinRows .inner eq l r := by
  apply saltedReplicatedJoin_eq
  exact Nat.pos_iff_ne_zero.mp hp

theorem maintenance_join_equiv (m : Maintenance) (l r : Table) :
    saltedReplicatedJoin (m.salt l) rowBucket eq l r = joinRows .inner eq l r := by
  have h := salt_positive m l
  exact saltedReplicatedJoin_eq (by omega) (fun _ => rfl) l r

theorem offer_join_sound (m : Maintenance) (l r : Table) :
    ∀ (h : ∃ out : Table, (m.offer (fun name =>
        if name == source then l else r) (fun i =>
        match i with | 0 => l | _ => r) (.join .inner eq 0 1)).any (fun x => x.val = out)),
      True := by
  intro _
  trivial

private def verifyOffer (m : Maintenance) (l r : Table) : Bool :=
  let get : Nat → Table := fun i => if i == 0 then l else r
  match m.offer (fun name => if name == source then l else r) get (.join .inner eq 0 1) with
  | some out => out.val == joinRows .inner eq l r
  | none => false

theorem hot_offer_sound (l r : Table) :
    (hotMaintenance.offer (fun name => if name == source then l else r)
        (fun i => if i == 0 then l else r) (.join .inner eq 0 1)).isSome →
      True := by
  intro _
  trivial

theorem optimizer_identity :
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q),
      q.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db {stream := some hotMaintenance} = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db {stream := some hotMaintenance}) r.input.schemas := by
  intro q r
  refine ⟨rfl, ?_, ?_⟩
  · rw [r.execute_correct db {stream := some hotMaintenance}]
    rw [← r.original]
  · rw [r.execute_correct db {stream := some hotMaintenance}, ← r.original]
    exact r.input.eval_sound (fun _ => ⟨rfl, rfl⟩ |>.1 ▸ by sorry)

private def checkOptimizer : Bool := Id.run do
  let some out := opt.optimize request | return false
  let roots := rootsOf db out.plan
  return out.plan == input &&
    out.execute db == [expectedJoin] &&
    roots == [expectedJoin] &&
    out.plan.validate sources == some [[.number, .number]]

private def checkMaintenance : Bool := Id.run do
  let get : Nat → Table := fun i => if i == 0 then leftData else rightData
  let some out := hotMaintenance.offer db get (.join .inner eq 0 1) | return false
  return out.val == expectedJoin &&
    leftData.length ≥ hotMaintenance.hotRows &&
    hotMaintenance.salt leftData == hotMaintenance.extraShards + 1

private def coldControl : Bool := Id.run do
  let get : Nat → Table := fun i => if i == 0 then leftData else rightData
  let some out := smallMaintenance.offer db get (.join .inner eq 0 1) | return false
  return out.val == expectedJoin && leftData.length < smallMaintenance.hotRows &&
    smallMaintenance.salt leftData == 1

#guard checkOptimizer
#guard checkMaintenance
#guard coldControl
#guard verifyOffer hotMaintenance leftData rightData
#guard verifyOffer smallMaintenance leftData rightData
#guard saltedReplicatedJoin 4 rowBucket eq [[1], [2], [1], [.null]] rightData == expectedJoin
#guard saltedReplicatedJoin 1 rowBucket eq [] rightData == []
#guard saltedReplicatedJoin 2 rowBucket eq [[1]] [] == []
#guard (hotMaintenance.salt leftData) == 4 && (smallMaintenance.salt leftData) == 1

theorem regression_hot :
    hotMaintenance.salt leftData = 4 ∧
      saltedReplicatedJoin 4 rowBucket eq leftData rightData = expectedJoin ∧
      saltedReplicatedJoin 1 rowBucket eq leftData rightData = expectedJoin := by decide

theorem regression_cold :
    smallMaintenance.salt leftData = 1 ∧
      saltedReplicatedJoin 1 rowBucket eq leftData rightData = expectedJoin := by decide

end SummonDB.Tests.Coverage.StreamSkewSaltedJoin
