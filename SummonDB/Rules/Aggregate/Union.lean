import SummonDB.Rules.Aggregate.Partial
import SummonDB.DAG.Evaluation

namespace SummonDB.DAG

def numericResult (rows : Table) : List (Option ℚ) :=
  (rows.headD []).map Cell.number?

theorem numeric_call (f : Aggregate) (t : Table) :
    (AggCall.run {fn := f} t).number? = f.eval t := by
  have h : t.filter (test (.const true)) = t := List.filter_eq_self.mpr (by intros; rfl)
  simp only [AggCall.run, h, orderRows, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true]
  cases f.eval t <;> rfl

theorem global_result (fs : List Aggregate) (g : Graph) (db : DB) :
    numericResult (eval db (globalAggregate fs g)) = fs.map (Aggregate.eval (eval db g)) := by
  change numericResult ((globalGroup fs).run (eval db g)) = _
  simp [globalGroup, Grouping.run, project, numericResult, List.map_map, Function.comp_def, numeric_call]

def aggregateResult (db : DB) (g : Graph) : List (Option ℚ) :=
  match g with
  | .aggregate spec 0 :: .union true i j :: rest =>
    let fs := spec.calls.map AggCall.fn
    if spec = globalGroup fs then
      let cache := tables db rest
      fs.map fun f => f.partition (read cache i) (read cache j)
    else numericResult (eval db g)
  | _ => numericResult (eval db g)

theorem aggregateResult_sound (db : DB) (g : Graph) :
    aggregateResult db g = numericResult (eval db g) := by
  unfold aggregateResult
  split
  · next spec i j rest =>
    dsimp only
    split
    · next h =>
      let fs := spec.calls.map AggCall.fn
      have he : spec = globalGroup fs := h
      change fs.map _ = numericResult (eval db (.aggregate spec 0 :: .union true i j :: rest))
      conv => rhs; rw [he]
      rw [← globalAggregate, global_result]
      simp only [Aggregate.partition_sound]
      rfl
    · rfl
  · rfl

end SummonDB.DAG
