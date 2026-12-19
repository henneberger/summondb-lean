import SummonDB.Metadata.Cardinality.Transfer

namespace SummonDB.DAG
open CardinalityLemmas
/-! ## Per-Operator Soundness Proofs -/

theorem filterCardBound_sound (p : Pred) {b : CardBound} {t : Table} (hb : b.holds t) :
    (filterCardBound p b).holds (t.filter (test p)) := by
  unfold filterCardBound
  by_cases ht : p.staticStatus.isTrue = true
  · simp only [ht, ↓reduceIte]
    have hfilt : t.filter (test p) = t :=
      List.filter_eq_self.mpr (fun r _ => Pred.test_of_alwaysTrue ht r)
    rw [hfilt]; exact hb
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : p.staticStatus.isUnsat = true
    · simp only [hu, ↓reduceIte]
      have hfilt : t.filter (test p) = [] :=
        List.filter_eq_nil_iff.mpr (fun r _ => by simp [Pred.test_of_alwaysUnsat hu r])
      rw [hfilt]; exact CardBound.holds_exact []
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, fun u hbu => Nat.le_trans (List.length_filter_le _ _) (hb.2 u hbu)⟩

theorem sortCardBound_sound (keys : List SortKey) (offset : Nat) (fetch : Option Nat)
    {b : CardBound} {t : Table} (hb : b.holds t) :
    (sortCardBound offset fetch b).holds (limitRows fetch ((orderRows keys t).drop offset)) := by
  have hord : (orderRows keys t).length = t.length := (orderRows_perm keys t).length_eq
  have hdrop : ((orderRows keys t).drop offset).length = t.length - offset := by
    rw [List.length_drop, hord]
  cases fetch with
  | none =>
    simp only [sortCardBound, limitRows]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hdrop]; exact Nat.sub_le_sub_right hb.1 offset
    · cases hbu : b.upper with
      | none => simp [hbu] at hu
      | some ub =>
        simp [hbu] at hu; subst hu
        rw [hdrop]; exact Nat.sub_le_sub_right (hb.2 ub hbu) offset
  | some n =>
    simp only [sortCardBound, limitRows, CardBound.holds, List.length_take, hdrop]
    refine ⟨?_, fun u hu => ?_⟩
    · exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le_sub_right hb.1 offset)⟩
    · cases hbu : b.upper with
      | none =>
        simp [hbu, Option.elim] at hu; subst hu
        exact Nat.min_le_left _ _
      | some ub =>
        simp [hbu, Option.elim] at hu; subst hu
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le_sub_right (hb.2 ub hbu) offset)⟩

theorem unionCardBound_sound (all : Bool) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (unionCardBound all bl br).holds (setRows all (l ++ r)) := by
  cases all
  · refine ⟨?_, fun u hu => ?_⟩
    · simp only [unionCardBound, Bool.false_eq_true, ↓reduceIte, setRows]
      have h1 := min_one_le_length_eraseDups (l ++ r)
      have h2 : min 1 (bl.lower + br.lower) ≤ min 1 (l ++ r).length := by
        rw [List.length_append]
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add hl.1 hr.1)⟩
      exact Nat.le_trans h2 h1
    · have hle : (setRows false (l ++ r)).length ≤ l.length + r.length := by
        simpa [List.length_append] using length_setRows_le false (l ++ r)
      exact Nat.le_trans hle (optAdd_sound hl.2 hr.2 hu)
  · refine ⟨?_, fun u hu => ?_⟩
    · simp only [unionCardBound, ↓reduceIte, setRows, List.length_append]
      exact Nat.add_le_add hl.1 hr.1
    · simp only [setRows, ↓reduceIte, List.length_append]
      exact optAdd_sound hl.2 hr.2 hu

theorem intersectCardBound_sound (all : Bool) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (intersectCardBound all bl br).holds (matchBag true (setRows all l) r) := by
  refine ⟨Nat.zero_le _, fun u hu => ?_⟩
  have h1 : (matchBag true (setRows all l) r).length ≤ l.length :=
    Nat.le_trans (length_matchBag_le_left true _ _) (length_setRows_le all l)
  have h2 : (matchBag true (setRows all l) r).length ≤ r.length :=
    length_matchBag_true_le_right _ _
  exact optMin_sound h1 h2 hl.2 hr.2 hu

theorem minusCardBound_sound (all : Bool) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (minusCardBound all bl br).holds (matchBag false (setRows all l) r) := by
  refine ⟨?_, fun u hu => ?_⟩
  · cases all
    · simp only [minusCardBound, Bool.false_eq_true, ↓reduceIte, setRows]
      split
      · rename_i hr0
        have hru : br.upper = some 0 := by simpa using hr0
        have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
        rw [hrnil, matchBag_false_nil]
        have h1 := min_one_le_length_eraseDups l
        exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) hl.1⟩) h1
      · exact Nat.zero_le _
    · simp only [minusCardBound, ↓reduceIte, setRows]
      cases hru : br.upper with
      | none => exact Nat.zero_le _
      | some ur =>
        simp only [hru]
        have hsub := sub_le_length_matchBag_false l r
        have hlle := hl.1
        have hrle := hr.2 ur hru
        omega
  · have h1 : (matchBag false (setRows all l) r).length ≤ l.length :=
      Nat.le_trans (length_matchBag_le_left false _ _) (length_setRows_le all l)
    exact Nat.le_trans h1 (hl.2 u hu)

private theorem aggregate_fold_sound (spec : Grouping) (b : CardBound) (t : Table)
    (hb : b.holds t) (sets : List (List Nat)) :
    ∀ (acc : CardBound) (prefixRows : Table),
      acc.holds prefixRows →
      (sets.foldl (fun acc indices =>
        let part := if indices.isEmpty then CardBound.exact 1
                    else { lower := min 1 b.lower, upper := b.upper }
        CardBound.add acc part) acc).holds
      (prefixRows ++ sets.flatMap fun indices =>
        let key := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
          if indices.contains i then x else Cell.null
        let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                      else (t.map key).eraseDups
        groups.map fun k =>
          let group := t.filter fun r => key r == k
          k ++ spec.calls.map (fun a => a.run group)) := by
  induction sets with
  | nil =>
    intro acc prefixRows hacc
    simpa using hacc
  | cons indices rest ih =>
    intro acc prefixRows hacc
    simp only [List.foldl_cons, List.flatMap_cons]
    have hassoc : prefixRows ++ (
        (if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
         else (t.map (fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
           if indices.contains i then x else Cell.null)).eraseDups).map (fun k =>
             let group := t.filter fun r =>
               ((project spec.keys r).zipIdx.map fun (x, i) =>
                 if indices.contains i then x else Cell.null) == k
             k ++ spec.calls.map (fun a => a.run group)) ++
        rest.flatMap fun indices =>
          let key := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
            if indices.contains i then x else Cell.null
          let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                        else (t.map key).eraseDups
          groups.map fun k =>
            let group := t.filter fun r => key r == k
            k ++ spec.calls.map (fun a => a.run group)) =
      (prefixRows ++ (if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
         else (t.map (fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
           if indices.contains i then x else Cell.null)).eraseDups).map (fun k =>
             let group := t.filter fun r =>
               ((project spec.keys r).zipIdx.map fun (x, i) =>
                 if indices.contains i then x else Cell.null) == k
             k ++ spec.calls.map (fun a => a.run group))) ++
      rest.flatMap fun indices =>
        let key := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
          if indices.contains i then x else Cell.null
        let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                      else (t.map key).eraseDups
        groups.map fun k =>
          let group := t.filter fun r => key r == k
          k ++ spec.calls.map (fun a => a.run group) := by
      rw [List.append_assoc]
    rw [hassoc]
    apply ih
    have hpart : (if indices.isEmpty then CardBound.exact 1
                  else { lower := min 1 b.lower, upper := b.upper }).holds
        ((if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
          else (t.map (fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
            if indices.contains i then x else Cell.null)).eraseDups).map (fun k =>
              let group := t.filter fun r =>
                ((project spec.keys r).zipIdx.map fun (x, i) =>
                  if indices.contains i then x else Cell.null) == k
              k ++ spec.calls.map (fun a => a.run group))) := by
      cases hi : indices.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, CardBound.holds, List.length_map]
        refine ⟨?_, fun u hu => ?_⟩
        · have h1 := min_one_le_length_eraseDups (t.map fun r =>
            (project spec.keys r).zipIdx.map fun (x, i) =>
              if indices.contains i then x else Cell.null)
          rw [List.length_map] at h1
          exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
            Nat.le_trans (Nat.min_le_right _ _) hb.1⟩) h1
        · have hle := length_eraseDups_le (t.map fun r =>
            (project spec.keys r).zipIdx.map fun (x, i) =>
              if indices.contains i then x else Cell.null)
          rw [List.length_map] at hle
          exact Nat.le_trans hle (hb.2 u hu)
      · simp only [↓reduceIte, CardBound.holds, CardBound.exact, List.length_map, List.length_singleton]
        exact ⟨Nat.le_refl 1, fun u hu => by cases hu; exact Nat.le_refl 1⟩
    refine ⟨?_, fun u hu => ?_⟩
    · simp only [CardBound.add, List.length_append]
      exact Nat.add_le_add hacc.1 hpart.1
    · simp only [List.length_append]
      exact optAdd_sound hacc.2 hpart.2 hu

theorem aggregateCardBound_sound (spec : Grouping) {b : CardBound} {t : Table} (hb : b.holds t) :
    (aggregateCardBound spec b).holds (spec.run t) := by
  unfold aggregateCardBound Grouping.run
  have h := aggregate_fold_sound spec b t hb (spec.sets.getD [List.range spec.keys.length])
    (CardBound.exact 0) [] (CardBound.holds_exact [])
  simpa using h

end SummonDB.DAG
