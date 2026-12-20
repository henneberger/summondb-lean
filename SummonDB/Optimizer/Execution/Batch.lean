import SummonDB.Optimizer.Execution.Backend

namespace SummonDB.Execution
open DAG Physical Storage

private def seek (x : Execution) (t : Table) (p : Pred) :
    Option {out : Table // out = t.filter (test p)} := do
  if let some key := x.index t then
    if let some result := pointProbe key.val key.property p then return result
  bloomProbe x.bloomBits t p

def runBatch (x : Execution) (p : Policy) (offset : Nat)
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
  | .correlate .anti pred (some 1) i j => cachedAntiMatch pred (get i) (get j)
  | _ => runNodeWithIndex x.index p offset db get n

theorem runBatch_correct (x : Execution) (p : Policy) (offset : Nat)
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
  · exact cachedAntiMatch_correct _ _ _
  · exact runNodeWithIndex_correct _ _ _ _ _ _

end SummonDB.Execution
