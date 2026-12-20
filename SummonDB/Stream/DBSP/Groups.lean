import SummonDB.Stream.DBSP.Totals
import SummonDB.Semantics.Refinement.Aggregates

namespace SummonDB.Stream.DBSP

def Fits (s : Snapshot) (t : Table) : Prop := ∀ r, s.weight r = (t.count r : Int)

private def linear (s : Snapshot) (d : Delta) (p : Pred) (rows : Table) : Aggregate → Option ℚ
  | .count => some ((Delta.aggCount p s.entries + Delta.aggCount p d : Int) : ℚ)
  | .countExpr e => some ((Delta.aggCountExpr p e s.entries + Delta.aggCountExpr p e d : Int) : ℚ)
  | .sum e => finishSum (Delta.aggNumCount p e s.entries + Delta.aggNumCount p e d).toNat
      (Delta.aggSum p e s.entries + Delta.aggSum p e d)
  | .avg e => finishAvg (Delta.aggNumCount p e s.entries + Delta.aggNumCount p e d).toNat
      (Delta.aggSum p e s.entries + Delta.aggSum p e d)
  | f => f.eval (rows.filter (test p))

private def updateCall (s : Snapshot) (d : Delta) (rows : Table) (a : AggCall) : Cell :=
  if a.distinct || !a.order.isEmpty then a.run rows
  else ((linear s d a.filter rows a.fn).map Cell.num).getD .null

private theorem updateCall_sound {s : Snapshot} {d : Delta} {rows : Table}
    (hf : Fits (s.apply d) rows) (a : AggCall) : updateCall s d rows a = a.run rows := by
  have hd : d.Applicable s := fun r => by
    rw [← Snapshot.weight_apply, hf]
    simp
  have hp : (s.apply d).toTable.Perm rows := by
    rw [Snapshot.perm_iff_count_row]
    exact fun r => Int.ofNat_inj.mp ((Snapshot.count_toTable (Snapshot.apply_valid hd) r).trans (hf r))
  have he (p : Pred) (f : Aggregate) :
      linear s d p rows f = f.eval (rows.filter (test p)) := by
    have h := f.eval_bag_congr (hp.filter (test p))
    cases f with
    | count => exact (Snapshot.aggCount_incremental_sound p hd).trans h
    | countExpr e => exact (Snapshot.aggCountExpr_incremental_sound p e hd).trans h
    | sum e => exact (Snapshot.aggSum_incremental_sound p e hd).trans h
    | avg e => exact (Snapshot.aggAvg_incremental_sound p e hd).trans h
    | _ => rfl
  unfold updateCall
  split
  · rfl
  · rename_i h
    simp at h
    simp [he, AggCall.run, h.1, h.2, orderRows]


open Arrangement

def finish (fn : Aggregate) (v : Int × ℚ) : Option ℚ :=
  match fn with
  | .sum _ => finishSum v.1.toNat v.2
  | .avg _ => finishAvg v.1.toNat v.2
  | _ => some v.1

private theorem measure_count (p : Pred) (d : Delta) :
    (measure {fn := .count, filter := p} d).1 = Delta.aggCount p d := by
  unfold Arrangement.measure Delta.aggCount
  dsimp only
  congr 1
  apply List.map_congr_left
  intro c _
  cases h : test p c.row <;> simp [units, h]

private theorem measure_expr (p : Pred) (e : Expr) (d : Delta) :
    (measure {fn := .countExpr e, filter := p} d).1 = Delta.aggCountExpr p e d := by
  unfold Arrangement.measure Delta.aggCountExpr
  dsimp only
  congr 1
  apply List.map_congr_left
  intro c _
  cases h : test p c.row <;> by_cases he : e.eval c.row = .null <;> simp [units, h, he]

private theorem measure_numbers (p : Pred) (e : Expr) (d : Delta) (fn : Aggregate)
    (h : fn = .sum e ∨ fn = .avg e) :
    measure {fn, filter := p} d = (Delta.aggNumCount p e d, Delta.aggSum p e d) := by
  unfold Arrangement.measure Delta.aggNumCount Delta.aggSum
  congr 2 <;> apply List.map_congr_left <;> intro c _ <;>
    rcases h with rfl | rfl <;> cases hp : test p c.row <;>
      cases he : (e.eval c.row).number? <;> simp [units, amount, hp, he]

theorem measure_sound {d : Delta} {rows : Table} (hf : Fits (Snapshot.empty.apply d) rows)
    (a : AggCall) (ha : supports a) :
    ((finish a.fn (measure a d)).map Cell.num).getD .null = a.run rows := by
  rw [← updateCall_sound hf]
  rcases a with ⟨f, distinct, p, order⟩
  simp only [supports, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at ha
  obtain ⟨⟨rfl, rfl⟩, hf⟩ := ha
  cases f <;> try contradiction
  · simp [updateCall, linear, finish, measure_count, Snapshot.empty, Delta.aggCount]
  · rename_i e
    simp [updateCall, linear, finish, measure_expr, Snapshot.empty, Delta.aggCountExpr]
  all_goals
    rename_i e
    rw [measure_numbers p e d _ (by first | exact Or.inl rfl | exact Or.inr rfl)]
    simp [updateCall, linear, finish, Snapshot.empty, Delta.aggNumCount, Delta.aggSum]

def rowCount : AggCall := {fn := .count}

theorem measure_size {d : Delta} {rows : Table} (hf : Fits (Snapshot.empty.apply d) rows) :
    (measure rowCount d).1 = rows.length := by
  have h := measure_sound hf rowCount rfl
  simp [rowCount, finish, AggCall.run, Aggregate.eval, orderRows, count, test,
    Pred.eval, Truth.accept] at h
  obtain he : ((Arrangement.measure rowCount d).1 : ℚ) = rows.length := by
    unfold Cell.num at h
    injection h with h
    injection h
  exact_mod_cast he

end SummonDB.Stream.DBSP
