import SummonDB.Rules.Graph.Reachability.Iteration
import SummonDB.Rules.Graph.Reachability.Conditions

namespace SummonDB.Rules.Graph.Reachability
open SummonDB.DAG

/-! ## Certified DAG Properties (via `Property.correct`) -/

private theorem matchBag_nil_right (ys : Table) : matchBag true ys [] = [] := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simpa [matchBag] using ih

theorem matchBag_mem_left (keep : Bool) :
    ∀ (xs ys : Table) {z : Row}, z ∈ matchBag keep xs ys → z ∈ xs
  | [], _, _, hz => by nomatch hz
  | x :: xs, ys, z, hz => by
    simp only [matchBag] at hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (matchBag_mem_left keep xs (ys.erase x) hz')
    · exact List.mem_cons_of_mem x (matchBag_mem_left keep xs (ys.erase x) hz)

theorem matchBag_nodup_of_nodup (keep : Bool) :
    ∀ (xs ys : Table), xs.Nodup → (matchBag keep xs ys).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, ys, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    simp only [matchBag]
    split
    · refine List.nodup_cons.mpr ⟨?_, matchBag_nodup_of_nodup keep xs (ys.erase x) hxs⟩
      intro hmem
      exact hx (matchBag_mem_left keep xs (ys.erase x) hmem)
    · exact matchBag_nodup_of_nodup keep xs (ys.erase x) hxs

/-- Certified emptiness property over relational DAG nodes. -/
def emptyTableProperty : Property Bool where
  derive get
    | .values _ rows => rows.isEmpty
    | .tableFunctionScan fn => fn.size == 0
    | .filter p i => get i || predUnsatisfiable p
    | .project _ i => get i
    | .calc p _ i => get i || predUnsatisfiable p
    | .join k p i j => match k with
      | .inner | .semi => get i || get j || predUnsatisfiable p
      | .anti | .left _ => get i
      | .right _ => get j
      | .full _ _ => get i && get j
    | .correlate k p fetch i j => match k with
      | .inner | .semi => get i || get j || predUnsatisfiable p || fetch == some 0
      | .anti | .left _ => get i
      | .right _ => get j
      | .full _ _ => get i && get j
    | .sort _ _ fetch i => get i || fetch == some 0
    | .window _ i => get i
    | .union _ i j => get i && get j
    | .intersect _ i j => get i || get j
    | .minus _ i _ => get i
    | .exchange _ i | .sortExchange _ _ i | .tableSpool i
    | .uncollect _ _ i | .snapshot _ _ _ i | .matchRows _ i
    | .repeatUnion _ i _ | .asofJoin _ i _ => get i
    | .aggregate spec i => get i && !spec.keys.isEmpty && spec.sets.isNone
    | .scan _ | .tableModify _ _ _ => false
  holds flag t := flag = true → t = []
  empty := by intro h; cases h
  sound := by
    intro db _ a b hab n h
    cases n with
    | scan _ => cases h
    | tableModify _ _ _ => cases h
    | values _ rows =>
      simpa [Node.exec] using List.isEmpty_iff.mp h
    | tableFunctionScan fn =>
      cases fn with
      | series start stop step =>
        have hsz : (TableFunction.series start stop step).size = 0 := eq_of_beq h
        simp [Node.exec, TableFunction.run, hsz]
    | filter p i =>
      simp only [Bool.or_eq_true] at h
      rcases h with hi | hu
      · simp [Node.exec, hab i hi]
      · simp [Node.exec, List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
    | project es i =>
      simp [Node.exec, hab i h]
    | «calc» p es i =>
      simp only [Bool.or_eq_true] at h
      rcases h with hi | hu
      · simp [Node.exec, hab i hi]
      · have hfilt : (b i).filter (test p) = [] := by
          simp [List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
        simp [Node.exec, hfilt]
    | join k p i j =>
      cases k with
      | inner =>
        simp only [Bool.or_eq_true] at h
        rcases h with (hi | hj) | hu
        · simp [Node.exec, joinRows, hab i hi]
        · simp [Node.exec, joinRows, hab j hj]
        · simp [Node.exec, joinRows, List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
      | semi =>
        simp only [Bool.or_eq_true] at h
        rcases h with (hi | hj) | hu
        · simp [Node.exec, joinRows, hab i hi]
        · simp [Node.exec, joinRows, hab j hj, limitRows]
        · simp [Node.exec, joinRows, limitRows, List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
      | anti =>
        simp [Node.exec, joinRows, hab i h]
      | left w =>
        simp [Node.exec, joinRows, hab i h]
      | right w =>
        simp [Node.exec, joinRows, hab j h, limitRows, extend]
      | full u v =>
        simp only [Bool.and_eq_true] at h
        simp [Node.exec, joinRows, hab i h.1, hab j h.2]
    | correlate k p fetch i j =>
      cases k with
      | inner =>
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ((hi | hj) | hu) | hf
        · cases fetch <;> simp [Node.exec, joinRows, hab i hi]
        · cases fetch <;> simp [Node.exec, joinRows, hab j hj, limitRows, extend]
        · cases fetch with
          | none =>
            simp [Node.exec, joinRows, List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
          | some m =>
            have hfilt : ∀ x, (b j).filter (fun y => test p (x ++ y)) = [] := fun x => by
              simp [List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
            simp [Node.exec, joinRows, hfilt, limitRows, extend]
        · subst hf
          simp [Node.exec, joinRows, limitRows, extend]
      | semi =>
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ((hi | hj) | hu) | hf
        · simp [Node.exec, joinRows, hab i hi]
        · cases fetch <;> simp [Node.exec, joinRows, hab j hj, limitRows]
        · have hfilt : ∀ x, (b j).filter (fun y => test p (x ++ y)) = [] := fun x => by
            simp [List.filter_eq_nil_iff, predUnsatisfiable_sound p hu]
          cases fetch <;> simp [Node.exec, joinRows, hfilt, limitRows]
        · subst hf
          simp [Node.exec, joinRows, limitRows]
      | anti =>
        simp [Node.exec, joinRows, hab i h]
      | left w =>
        simp [Node.exec, joinRows, hab i h]
      | right w =>
        cases fetch <;> simp [Node.exec, joinRows, hab j h, limitRows, extend]
      | full u v =>
        simp only [Bool.and_eq_true] at h
        simp [Node.exec, joinRows, hab i h.1, hab j h.2]
    | sort keys offset fetch i =>
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with hi | hf
      · have hbi := hab i hi
        have hord : orderRows keys (b i) = [] := by
          rw [hbi]
          exact (List.Perm.nil_eq (orderRows_perm keys []).symm).symm
        cases fetch <;> simp [Node.exec, hord, limitRows]
      · subst hf
        simp [Node.exec, limitRows]
    | window spec i =>
      simp [Node.exec, Window.run, hab i h, eraseDups_nil]
    | union all i j =>
      simp only [Bool.and_eq_true] at h
      cases all <;> simp [Node.exec, setRows, hab i h.1, hab j h.2, eraseDups_nil]
    | intersect all i j =>
      simp only [Bool.or_eq_true] at h
      rcases h with hi | hj
      · cases all <;> simp [Node.exec, setRows, matchBag, hab i hi, eraseDups_nil]
      · simp [Node.exec, hab j hj, matchBag_nil_right]
    | minus all i j =>
      cases all <;> simp [Node.exec, setRows, matchBag, hab i h, eraseDups_nil]
    | exchange _ i =>
      exact hab i h
    | tableSpool i =>
      exact hab i h
    | sortExchange _ keys i =>
      simp only [Node.exec, hab i h]
      exact (List.Perm.nil_eq (orderRows_perm keys []).symm).symm
    | uncollect c ord i =>
      simp [Node.exec, hab i h]
    | snapshot s e t i =>
      simp [Node.exec, hab i h]
    | matchRows ps i =>
      simp [Node.exec, matchSequence, hab i h]
      rfl
    | repeatUnion spec i j =>
      simp [Node.exec, Iteration.run, hab i h, iterateRows_nil_seed]
    | asofJoin spec i j =>
      simp [Node.exec, AsOf.run, hab i h]
    | aggregate spec i =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        Option.isNone_iff_eq_none] at h
      rcases h with ⟨⟨hi, hkeys⟩, hsets⟩
      simp [Node.exec, Grouping.run, hab i hi, hsets, hkeys, eraseDups_nil]

end SummonDB.Rules.Graph.Reachability
