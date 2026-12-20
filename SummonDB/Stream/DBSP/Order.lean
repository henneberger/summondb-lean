import SummonDB.Stream.DBSP.Groups

namespace SummonDB.Stream.DBSP

/-- Inserts append in delivery order. Each retraction removes the oldest matching
    occurrence. A batch may retract its own inserts. -/
def applyRows (t : Table) (d : Delta) : Table :=
  (t ++ d.flatMap Change.replicateRow).diff ((Delta.neg d).flatMap Change.replicateRow)

def applyDB (db : DB) (d : DBDelta) : DB := fun k => applyRows (db k) (d k)

private theorem count_diff (t u : Table) (r : Row) :
    (t.diff u).count r = t.count r - u.count r := by
  induction u generalizing t with
  | nil => simp
  | cons a u ih =>
    rw [List.diff_cons, ih, List.count_erase, List.count_cons]
    split <;> omega

private theorem signed_count (d : Delta) (r : Row) :
    ((d.flatMap Change.replicateRow).count r : Int) -
      ((Delta.neg d).flatMap Change.replicateRow).count r = Delta.weight d r := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    simp only [Delta.neg, List.map_cons, List.flatMap_cons, List.count_append, Int.natCast_add,
      Change.replicateRow, Change.neg, List.count_replicate, beq_iff_eq, Delta.weight_cons] at *
    split <;> omega

theorem fits_apply {s : Snapshot} {t : Table} {d : Delta} (hs : Fits s t)
    (hd : d.Applicable s) : Fits (s.apply d) (applyRows t d) := by
  intro r
  have h := hd r
  rw [hs] at h
  rw [applyRows, count_diff, List.count_append, Snapshot.weight_apply, hs]
  have := signed_count d r
  omega

end SummonDB.Stream.DBSP
