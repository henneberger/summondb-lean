import SummonDB.Optimizer.Outputs
import SummonDB.Storage.Pruning
import SummonDB.Physical.Join

namespace SummonDB
open DAG Physical Storage

structure Execution where
  leftSchema : Node → Option Schema := fun _ => none
  maxBuildRows : Option Nat := none
  index : (t : Table) → Option {idx : EquiIndex // idx.Matches t} := fun _ => none
  segments : (t : Table) → Option {ss : List Segment //
    concatSegments ss = t ∧ ∀ s ∈ ss, s.Valid} := fun _ => none

namespace Execution

def runNode (x : Execution) (w : Weights) (prices : Cost.ResourceWeights) (sizing : Cost.RowSizing)
    (db : DB) (get : Nat → Table) (n : Node) : Table :=
  match n with
  | .join .inner p i j =>
    match x.leftSchema n with
    | none => n.exec db get
    | some s =>
      let index := (x.index (get j)).map Subtype.val
      let caps : JoinCapabilities := {
        prices := prices, sizing := sizing, maxBuildRows := x.maxBuildRows
        hasRightIndex := fun cols => index.any fun idx => idx.cols == cols }
      let chosen := selectInnerJoin w caps s (get i).length (get j).length p
      execInnerJoin chosen.algo index p (get i) (get j)
  | .filter p i =>
    match x.segments (get i) with
    | none => n.exec db get
    | some ss => scanSegments p ss.val
  | _ => n.exec db get

theorem runNode_correct (x : Execution) (w : Weights) (prices : Cost.ResourceWeights) (sizing : Cost.RowSizing)
    (db : DB) (get : Nat → Table)
    (n : Node) : x.runNode w prices sizing db get n = n.exec db get := by
  unfold runNode
  split
  · split
    · rfl
    · apply selectInnerJoin_node_exec_eq
      intro idx h
      obtain ⟨sub, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact sub.property
  · split
    · rfl
    · next ss _ =>
      rw [scanSegments_eq_filter _ _ ss.property.2, ss.property.1]
      rfl
  · rfl

def run (x : Execution) (w : Weights) (db : DB) (m : MultiRoot)
    (prices : Cost.ResourceWeights := .legacy) (sizing : Cost.RowSizing := {}) : List Table :=
  let cache := tabulate (x.runNode w prices sizing db) m.graph
  m.roots.map (read cache)

theorem run_correct (x : Execution) (w : Weights) (db : DB) (m : MultiRoot)
    (prices : Cost.ResourceWeights := .legacy) (sizing : Cost.RowSizing := {}) :
    x.run w db m prices sizing = m.eval db := by
  have eq : x.runNode w prices sizing db = Node.exec db :=
    funext fun get => funext (x.runNode_correct w prices sizing db get)
  unfold run
  rw [eq]
  rfl

end Execution

def Optimizer.execute (o : Optimizer) (x : Execution) (db : DB)
    (m : MultiRoot) (width : Option Nat := none) : List Table :=
  x.run o.weights db (o.outputs m width) o.prices o.sizing

theorem Optimizer.execute_correct (o : Optimizer) (x : Execution) (db : DB)
    (m : MultiRoot) (width : Option Nat) :
    o.execute x db m width = m.eval db :=
  (x.run_correct _ _ _ _ _).trans ((o.outputs_correct m width).1 db)

end SummonDB
