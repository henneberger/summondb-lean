import SummonDB.Stream.Updates.Delivery
import SummonDB.Stream.Updates.Filter

namespace SummonDB.Stream

/-! ## Multi-Table Database Snapshots and DAG Integration -/

/-- A multi-table signed delta keyed by relation name. -/
abbrev DBDelta := String → Delta

/-- A multi-table committed snapshot keyed by relation name. -/
abbrev DBSnapshot := String → Snapshot

namespace DBSnapshot

def ofDB (db : DB) : DBSnapshot :=
  fun name => Snapshot.ofTable (db name)

def toDB (s : DBSnapshot) : DB :=
  fun name => (s name).toTable

def apply (s : DBSnapshot) (d : DBDelta) : DBSnapshot :=
  fun name => (s name).apply (d name)

def Valid (s : DBSnapshot) : Prop :=
  ∀ name, (s name).Valid

def Applicable (d : DBDelta) (s : DBSnapshot) : Prop :=
  ∀ name, (d name).Applicable (s name)

theorem valid_ofDB (db : DB) : (ofDB db).Valid :=
  fun name => Snapshot.valid_ofTable (db name)

theorem apply_valid {s : DBSnapshot} {d : DBDelta} (hd : Applicable d s) :
    (apply s d).Valid :=
  fun name => Snapshot.apply_valid (hd name)

end DBSnapshot

/-- Incremental filter correctness directly against SummonDB's frozen `DAG.Node.exec`. -/
theorem exec_filter_incremental (db : DB) (get : Nat → Table) (i : Nat) (p : Pred)
    {s : Snapshot} {d : Delta}
    (hget : get i = (s.apply d).toTable) (hd : d.Applicable s) :
    ((s.filter p).apply (Delta.filterPred p d)).toTable.Perm
      (DAG.Node.exec db get (.filter p i)) := by
  simp only [DAG.Node.exec, hget]
  exact Snapshot.filter_incremental_perm p hd

/-- Incremental filter correctness directly against SummonDB's frozen `DAG.eval` on
`[.filter p 0, .scan name]`. -/
theorem eval_filter_scan_incremental (s : DBSnapshot) (d : DBDelta) (name : String) (p : Pred)
    (hd : (d name).Applicable (s name)) :
    (((s name).filter p).apply (Delta.filterPred p (d name))).toTable.Perm
      (DAG.eval (DBSnapshot.toDB (DBSnapshot.apply s d)) [.filter p 0, .scan name]) := by
  simp only [DAG.eval, DAG.tables, DAG.tabulate, DAG.read, DAG.Node.exec,
    DBSnapshot.toDB, DBSnapshot.apply]
  exact Snapshot.filter_incremental_perm p hd

/-- `FilterView.step` correctness directly against `DAG.eval` on `[.filter p 0, .scan name]`. -/
theorem FilterView.step_eval_scan_sound (s : DBSnapshot) (d : DBDelta) (name : String)
    (v : FilterView)
    (hd : (d name).Applicable (s name)) (hinv : v.Invariant (s name)) :
    (v.step (d name)).1.output.toTable.Perm
      (DAG.eval (DBSnapshot.toDB (DBSnapshot.apply s d)) [.filter v.pred 0, .scan name]) := by
  simp only [DAG.eval, DAG.tables, DAG.tabulate, DAG.read, DAG.Node.exec,
    DBSnapshot.toDB, DBSnapshot.apply]
  exact FilterView.step_sound hd hinv

/-- Two incremental filter views sharing the same source snapshot and delta stream both
preserve exact bag agreement with batch evaluation on the updated source snapshot. -/
theorem FilterView.shared_source_sound {s : Snapshot} {v₁ v₂ : FilterView} {d : Delta}
    (hd : d.Applicable s) (h₁ : v₁.Invariant s) (h₂ : v₂.Invariant s) :
    (v₁.step d).1.output.toTable.Perm ((s.apply d).toTable.filter (test v₁.pred)) ∧
    (v₂.step d).1.output.toTable.Perm ((s.apply d).toTable.filter (test v₂.pred)) :=
  ⟨FilterView.step_sound hd h₁, FilterView.step_sound hd h₂⟩

end SummonDB.Stream
