import SummonDB.Stream.Updates.Delivery
import SummonDB.Stream.Updates.Filter
import SummonDB.Stream.Updates.Join
import SummonDB.Stream.Updates.Distinct
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Stream.Updates.Arrangement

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

/-- Incremental inner-join correctness directly against `DAG.Node.exec` for `.join .inner p i j`. -/
theorem exec_join_incremental (db : DB) (get : Nat → Table) (i j : Nat) (p : Pred)
    {sL sR : Snapshot} {dL dR : Delta}
    (hL : get i = (sL.apply dL).toTable) (hR : get j = (sR.apply dR).toTable)
    (hdL : dL.Applicable sL) (hdR : dR.Applicable sR) :
    ((Snapshot.join p sL sR).apply (Delta.joinDelta p sL sR dL dR)).toTable.Perm
      (DAG.Node.exec db get (.join .inner p i j)) := by
  simp only [DAG.Node.exec, hL, hR]
  exact Snapshot.join_incremental_perm p hdL hdR

/-- `JoinView.step` correctness directly against `DAG.eval` on
`[.join .inner p 0 1, .scan leftName, .scan rightName]`. -/
theorem JoinView.step_eval_scans_sound (s : DBSnapshot) (d : DBDelta)
    (leftName rightName : String) (v : JoinView)
    (hdL : (d leftName).Applicable (s leftName))
    (hdR : (d rightName).Applicable (s rightName))
    (hinv : v.Invariant (s leftName) (s rightName)) :
    (v.step (d leftName) (d rightName)).1.output.toTable.Perm
      (DAG.eval (DBSnapshot.toDB (DBSnapshot.apply s d))
        [.join .inner v.pred 0 1, .scan leftName, .scan rightName]) := by
  simp only [DAG.eval, DAG.tables, DAG.tabulate, DAG.read, DAG.Node.exec,
    DBSnapshot.toDB, DBSnapshot.apply]
  exact JoinView.step_sound hdL hdR hinv

/-- Incremental projection correctness directly against `DAG.Node.exec` for `.project es i`. -/
theorem exec_project_incremental (db : DB) (get : Nat → Table) (i : Nat) (es : List Expr)
    {s : Snapshot} {d : Delta}
    (hget : get i = (s.apply d).toTable) (hd : d.Applicable s) :
    ((s.project es).apply (Delta.project es d)).toTable.Perm
      (DAG.Node.exec db get (.project es i)) := by
  simp only [DAG.Node.exec, hget]
  have hv1 : ((s.project es).apply (Delta.project es d)).Valid := by
    refine ⟨Delta.canonical_compact _, fun r => ?_⟩
    have hEq := (Snapshot.project_apply_equiv es s d r).symm
    rw [Snapshot.weight_apply] at hEq
    rw [Snapshot.weight_apply, hEq]
    exact (Snapshot.valid_project es (Snapshot.apply_valid hd)).2 r
  have hv2 : ((s.apply d).project es).Valid :=
    Snapshot.valid_project es (Snapshot.apply_valid hd)
  have hperm1 : ((s.project es).apply (Delta.project es d)).toTable.Perm
      ((s.apply d).project es).toTable :=
    (Snapshot.toTable_perm_iff_equiv hv1 hv2).mpr (fun r => (Snapshot.project_apply_equiv es s d r).symm)
  exact hperm1.trans (Snapshot.toTable_project_perm es (Snapshot.apply_valid hd))

/-- Exact order restoration against `DAG.Node.exec` for `.sort keys offset fetch i`
when the maintained snapshot is bag-equivalent to `get i` and `keys` are comparable and unique. -/
theorem exec_sort_restore_exact (db : DB) (get : Nat → Table) (i : Nat)
    (keys : List SortKey) (offset : Nat) (fetch : Option Nat)
    {s : Snapshot}
    (hc : KeysComparable (· ∈ s.toTable) keys)
    (huniq : KeyUniqueOn keys s.toTable)
    (hperm : s.toTable.Perm (get i)) :
    limitRows fetch ((orderRows keys s.toTable).drop offset) =
      DAG.Node.exec db get (.sort keys offset fetch i) := by
  simp only [DAG.Node.exec]
  exact Snapshot.sort_restore_exact offset fetch hc huniq hperm

end SummonDB.Stream
