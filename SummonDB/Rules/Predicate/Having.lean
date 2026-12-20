import SummonDB.Rules.Predicate.Remap
import SummonDB.Semantics.Refinement.Sets
import SummonDB.Metadata.Lineage.Projection
import SummonDB.Rewrite.Pattern

namespace SummonDB

theorem test_take_prefix (p : Pred) (w : Nat) (hp : predColsBelow w p)
    (r : Row) (hr : w ≤ r.length) : test p r = test p (r.take w) := by
  have h := pred_eval_append_left (r.take w) (r.drop w) p (by simpa [Nat.min_eq_left hr] using hp)
  rw [List.take_append_drop] at h
  simp [test, h]

private theorem having_filter (p : Pred) (t : Table) (key : Row → Row)
    (suffix : Table → Row) (h : ∀ r tail, test p (key r ++ tail) = test p (key r)) :
    let emit := fun (xs : Table) k => k ++ suffix (xs.filter fun r => key r == k)
    let kept := t.filter (test p ∘ key)
    ((kept.map key).eraseDups.map (emit kept)) =
      ((t.map key).eraseDups.map (emit t)).filter (test p) := by
  intro emit kept
  have hm : kept.map key = (t.map key).filter (test p) := List.filter_map.symm
  rw [hm, ← FilterLaws.filter_eraseDups, List.filter_map]
  have hf : (t.map key).eraseDups.filter (test p ∘ emit t) =
      (t.map key).eraseDups.filter (test p) := by
    apply List.filter_congr
    intro k hk
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp (SetEq.mem_eraseDups.mp hk)
    exact h r _
  rw [hf]
  apply List.map_congr_left
  intro k hk
  have hp := (List.mem_filter.mp hk).2
  have he : kept.filter (fun r => key r == k) = t.filter (fun r => key r == k) := by
    unfold kept
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    by_cases hr : key r = k <;> simp [hr, hp]
  simp only [emit, he]

def Grouping.havingSafe (s : Grouping) (p : Pred) (w : Nat) : Bool :=
  predColsBelow w p && decide (w ≤ s.keys.length) &&
    (s.sets.getD [List.range s.keys.length]).all fun idx =>
      !idx.isEmpty && (List.range w).all (idx.contains ·)

theorem Grouping.having_push (s : Grouping) (p : Pred) (w : Nat)
    (h : s.havingSafe p w) (t : Table) :
    s.run (t.filter (test ((Lineage.projection s.keys).predicate p))) =
      (s.run t).filter (test p) := by
  simp only [havingSafe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hp, hw⟩, hi⟩ := h
  rw [Lineage.test_predicate, Grouping.run, Grouping.run, List.filter_flatMap]
  apply List.flatMap_congr
  intro idx hidx
  obtain ⟨hne, hcols⟩ := hi idx hidx
  let key := fun r => (project s.keys r).zipIdx.map fun (x,i) =>
    if idx.contains i then x else Cell.null
  have hl (r) : (key r).length = s.keys.length := by simp [key, project]
  have he : test p ∘ project s.keys = test p ∘ key := by
    funext r
    simp only [Function.comp_apply]
    rw [test_take_prefix p w hp _ (by simpa [project] using hw),
        test_take_prefix p w hp (key r) (by rwa [hl])]
    congr 1
    apply List.ext_getElem
    · simp [hl, project]
    · intro i hi _
      have hiw : i < w := by simp at hi; omega
      have hm := hcols i (List.mem_range.mpr hiw)
      simp only [List.getElem_take, key, List.getElem_map, List.getElem_zipIdx,
        Nat.zero_add, hm, ↓reduceIte]
  have hne' : idx.isEmpty = false := by simpa using hne
  simp only [hne', Bool.false_eq_true, ↓reduceIte, he]
  apply having_filter p t key (fun group => s.calls.map (fun a => a.run group))
  intro r tail
  have hr : w ≤ (key r).length := by rwa [hl]
  rw [test_take_prefix p w hp _ (by simp; omega), List.take_append_of_le_length hr,
    ← test_take_prefix p w hp _ hr]

namespace DAG

def filterThroughGrouping : FilterRule where
  match? p
    | .aggregate s i =>
      if (List.range (s.keys.length + 1)).any (s.havingSafe p) then
        some [.aggregate s 0, .filter ((Lineage.projection s.keys).predicate p) i]
      else none
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case aggregate s i =>
      obtain ⟨⟨w, _, hw⟩, rfl⟩ := h
      exact s.having_push p w hw (read (tables db g) i)

end DAG
end SummonDB
