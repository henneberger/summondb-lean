import SummonDB.Storage.Connector
import SummonDB.Stream.Maintenance
import SummonDB.Physical.Join.FirstMatch
import SummonDB.Storage.Encoding.Shared
import SummonDB.DAG.Traversal.Indexed
import SummonDB.Optimizer.Result.Core
import SummonDB.Storage.Pruning

namespace SummonDB
open DAG Physical Storage

structure Execution where
  connector : Option Connector := none
  stream : Option Stream.Maintenance := none
  index : IndexProvider := fun _ => none
  segments : (t : Table) → Option {ss : List Segment //
    concatSegments ss = t ∧ ∀ s ∈ ss, s.Valid} := fun _ => none

  columnar : ColumnarProvider := fun _ => none
  encoded : (rows : Table) → Option (FilterAccess rows) := fun _ => none
  ordered : OrderProvider := fun _ _ => none
  counts : CountsProvider := fun _ _ => none

namespace Execution

private def seek (x : Execution) (t : Table) (p : Pred) :
    Option {out : Table // out = t.filter (test p)} := do
  let key ← x.index t
  pointProbe key.val key.property p

private def runBatch (x : Execution) (p : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) : Table :=
  match n with
  | .filter pred i =>
    match x.encoded (get i) with
    | some access => access.selectRows pred
    | none =>
      match x.seek (get i) pred with
      | some hit => hit.val
      | none =>
        match x.segments (get i) with
        | some ss => scanSegments pred ss.val
        | none => execFilterWithColumnar x.columnar pred (get i)
  | .project es i =>
    match projectCodes x.encoded es (get i) with
    | some hit => hit.val
    | none => n.exec db get
  | .calc pred es i => execFilterProjectWithColumnar x.columnar pred es (get i)
  | .sort keys skip take i => orderedSlice x.ordered keys skip take (get i)
  | .aggregate spec i =>
    match countFromIndex x.encoded spec (get i) <|> dictGroup x.encoded spec (get i) with
    | some result => result.val
    | none => metadataAggregate x.counts spec (get i)
  | .join .inner (.notDistinct (.col 0) (.col 1)) i j =>
    match sharedJoin x.encoded (get i) (get j) with
    | some hit => hit.val
    | none => runNodeWithIndex x.index p offset db get n
  | .correlate .semi pred (some 1) i j => cachedFirstMatch pred (get i) (get j)
  | _ => runNodeWithIndex x.index p offset db get n

private theorem runBatch_correct (x : Execution) (p : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) :
    x.runBatch p offset db get n = n.exec db get := by
  unfold runBatch
  split
  · split
    · exact FilterAccess.correct _ _
    · split
      · next hit _ => exact hit.property
      · split
        · next ss _ =>
          rw [scanSegments_eq_filter _ _ ss.property.2, ss.property.1]
          rfl
        · exact execFilterWithColumnar_correct _ _ _
  · split
    · next hit _ => exact hit.property
    · rfl
  · exact exec_calc_withColumnar _ _ _ _ _ _
  · exact orderedSlice_correct _ _ _ _ _
  · split
    · next result _ => exact result.property
    · exact metadataAggregate_correct _ _ _
  · split
    · next hit _ => exact hit.property
    · exact runNodeWithIndex_correct _ _ _ _ _ _
  · exact cachedFirstMatch_correct _ _ _
  · exact runNodeWithIndex_correct _ _ _ _ _ _

def runNode (x : Execution) (p : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) : Table :=
  match x.stream.bind (fun m => m.offer db get n) <|>
      x.connector.bind (fun c => c.offer db get n) with
  | some out => out.val
  | none => x.runBatch p offset db get n

theorem runNode_correct (x : Execution) (p : Policy) (offset : Nat)
    (db : DB) (get : Nat → Table) (n : Node) :
    x.runNode p offset db get n = n.exec db get := by
  unfold runNode
  split
  · next out _ => exact out.property
  · exact runBatch_correct ..

def materialize (x : Execution) (p : Policy) (db : DB) :=
  tabulateAt (fun i => x.runNode p i db)

theorem materialize_correct (x : Execution) (p : Policy) (db : DB) (g : Graph) (i : Nat) :
    x.materialize p db g i = tables db g :=
  tabulateAt_eq _ _ (fun j => x.runNode_correct p j db) g i

end Execution

namespace OptimizationResult
variable {o : Optimizer} {q : OptimizationRequest}

def execute (r : OptimizationResult o q) (db : DB) (backend : Execution := {}) :=
  let cache := backend.materialize r.policy db r.plan.graph 0
  r.plan.roots.map (read cache)

theorem execute_correct (r : OptimizationResult o q) (db : DB) (backend : Execution := {}) :
    r.execute db backend = q.plan.eval db := by
  unfold execute
  rw [Execution.materialize_correct]
  exact r.sound db

end OptimizationResult
end SummonDB
