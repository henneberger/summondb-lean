import SummonDB.Stream.Updates
import SummonDB.Semantics.Refinement.Aggregates

namespace SummonDB.Stream.DBSP

def Fits (s : Snapshot) (t : Table) : Prop := ∀ r, s.weight r = (t.count r : Int)

private def restrict (q : Row → Bool) (d : Delta) := d.filter fun c => q c.row

private theorem weight_restrict (q : Row → Bool) (d : Delta) (x : Row) :
    Delta.weight (restrict q d) x = if q x then Delta.weight d x else 0 := by
  induction d with
  | nil => simp [restrict]
  | cons c cs ih =>
    unfold restrict at *
    simp only [List.filter_cons, Delta.weight_cons]
    by_cases h : c.row = x
    · subst x
      cases hq : q c.row <;> simp [hq, ih]
    · cases hq : q c.row <;> simp [hq, ih, h]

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

structure Bucket where
  calls : List AggCall
  rows : Table
  cells : Row

def Cached (cache : List Bucket) : Prop :=
  ∀ b ∈ cache, b.cells = b.calls.map (fun a => a.run b.rows)

private def refresh (cache : List Bucket) (s : Snapshot) (d : Delta) (calls : List AggCall)
    (t : Table) (q : Row → Bool) : Bucket :=
  let rows := t.filter q
  let cells := match cache.find? (fun b => b.calls == calls && b.rows == rows) with
    | some b => b.cells
    | none => calls.map (updateCall ⟨restrict q s.entries⟩ (restrict q d) rows)
  ⟨calls, rows, cells⟩

private theorem refresh_cells {cache : List Bucket} {s : Snapshot} {d : Delta} {t : Table}
    (hc : Cached cache) (hf : Fits (s.apply d) t) (calls : List AggCall) (q : Row → Bool) :
    (refresh cache s d calls t q).cells = calls.map (fun a => a.run (t.filter q)) := by
  simp only [refresh]
  split
  · rename_i b h
    have he := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    rw [hc b (List.mem_of_find?_eq_some h), he.1, he.2]
  · apply List.map_congr_left
    intro a _
    apply updateCall_sound
    intro r
    rw [Snapshot.weight_apply, Snapshot.count_filter_eq]
    simp only [Snapshot.weight, weight_restrict]
    have h := hf r
    rw [Snapshot.weight_apply, Snapshot.weight] at h
    split <;> simp [h]

def regroup (cache : List Bucket) (s : Snapshot) (d : Delta) (spec : Grouping) (t : Table) :
    List (Row × Bucket) :=
  (spec.sets.getD [List.range spec.keys.length]).flatMap fun indices =>
    let key := fun r => (project spec.keys r).zipIdx.map fun (x,i) =>
      if indices.contains i then x else Cell.null
    let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                  else (t.map key).eraseDups
    groups.map fun k => (k, refresh cache s d spec.calls t (fun r => key r == k))

def render (groups : List (Row × Bucket)) : Table :=
  groups.map fun (k,b) => k ++ b.cells

theorem render_regroup {cache : List Bucket} {s : Snapshot} {d : Delta} {t : Table}
    (hc : Cached cache) (hf : Fits (s.apply d) t) (spec : Grouping) :
    render (regroup cache s d spec t) = spec.run t := by
  simp [render, regroup, Grouping.run, List.map_flatMap, Function.comp_def, refresh_cells hc hf]

theorem cached_regroup {cache : List Bucket} {s : Snapshot} {d : Delta} {t : Table}
    (hc : Cached cache) (hf : Fits (s.apply d) t) (spec : Grouping) :
    Cached ((regroup cache s d spec t).map Prod.snd) := by
  intro b hb
  simp only [regroup, List.mem_map, List.mem_flatMap] at hb
  obtain ⟨_, ⟨_, _, _, _, rfl⟩, rfl⟩ := hb
  exact refresh_cells hc hf _ _

end SummonDB.Stream.DBSP
