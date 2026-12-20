import SummonDB.Rules.Predicate.Having
import SummonDB.Metadata.Width

namespace SummonDB

private theorem partition_filter (p : Pred) (t : Table) (key : Row → Row)
    (emit : Table → Table) (h : ∀ r ∈ t, ∀ tail, test p (r ++ tail) = test p (key r))
    (he : ∀ xs y, y ∈ emit xs → ∃ x ∈ xs, ∃ tail, y = x ++ tail) :
    let run := fun (xs : Table) =>
      (xs.map key).eraseDups.flatMap fun k => emit (xs.filter (fun a => key a == k))
    run (t.filter (test p)) = (run t).filter (test p) := by
  intro run
  have hp (r) (hr : r ∈ t) : test p r = test p (key r) := by simpa using h r hr []
  have hf : t.filter (test p) = t.filter (test p ∘ key) := List.filter_congr hp
  unfold run
  rw [hf, ← List.filter_map, ← FilterLaws.filter_eraseDups, List.filter_flatMap]
  generalize (t.map key).eraseDups = keys
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    let rows := t.filter (fun a => key a == k)
    have hout (y) (hy : y ∈ emit rows) : test p y = test p k := by
      obtain ⟨x, hx, tail, rfl⟩ := he _ _ hy
      obtain ⟨hm, heq⟩ := List.mem_filter.mp hx
      rw [h x hm, beq_iff_eq.mp heq]
    cases hk : test p k with
    | false =>
      have hn : (emit rows).filter (test p) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [hout y hy, hk]
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, ih]
      rw [hn, List.nil_append]
    | true =>
      have hy : (emit rows).filter (test p) = emit rows :=
        List.filter_eq_self.mpr fun y hy => (hout y hy).trans hk
      have hr : (t.filter (test p ∘ key)).filter (fun a => key a == k) = rows := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro r _
        by_cases heq : key r = k <;> simp [heq, hk]
      simp only [List.filter_cons, hk, ↓reduceIte, List.flatMap_cons, ih, hr]
      rw [hy]

theorem Window.pushdown (s : Window) (p : Pred) (t : Table) (width : Nat)
    (hwidth : ∀ r ∈ t, r.length = width)
    (hw : s.partitionBy.length ≤ width)
    (hr : s.partitionBy = List.range s.partitionBy.length)
    (hp : predColsBelow s.partitionBy.length p) :
    s.run (t.filter (test p)) = (s.run t).filter (test p) := by
  let emit := fun xs =>
    let rows := orderRows s.order xs
    rows.zipIdx.map fun (r,i) => r ++ s.functions.map (WindowFn.run s.order rows r i)
  apply partition_filter p t (fun r => s.partitionBy.map (Row.atCol r)) emit
  · intro r h tail
    have hw' := hw.trans (hwidth r h).symm.le
    rw [test_take_prefix p _ hp _ (by simp; omega), List.take_append_of_le_length hw']
    congr 1
    apply List.ext_getElem
    · simp [Nat.min_eq_left hw']
    · intro i hi _
      have hlt : i < r.length := by simp at hi; omega
      have hidx : s.partitionBy[i]'(by simp at hi; omega) = i := by
        have get_range (xs : List Nat) (n : Nat) (h : xs = List.range n)
            (hi : i < xs.length) : xs[i] = i := by subst xs; simp
        exact get_range _ _ hr _
      simp only [List.getElem_take, List.getElem_map, hidx, Row.atCol, List.getElem?_eq_getElem hlt]
      rfl
  · intro xs y hy
    obtain ⟨⟨x,i⟩, hx, rfl⟩ := List.mem_map.mp hy
    have hmem := List.mem_of_getElem? (DAG.mem_zipIdx_getElem _ _ hx).2
    exact ⟨x, (orderRows_perm s.order xs).mem_iff.mp hmem, _, rfl⟩

namespace DAG

def filterWindow : Expansion where
  apply g n := match n with
    | .filter p i =>
      match prior g i with
      | .window w j =>
        match read (tabulate rowWidthProperty.derive g) j with
        | some width =>
          if w.partitionBy.length ≤ width ∧ w.partitionBy = List.range w.partitionBy.length ∧
              predColsBelow w.partitionBy.length p then
            ⟨[.window w 0, .filter p j], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      dsimp only
      cases hi : prior g i with
      | window w j =>
        dsimp only
        cases hw : read (tabulate rowWidthProperty.derive g) j with
        | some width =>
          dsimp only
          split
          · next h =>
            have hnode := (prior_exec db g i).symm
            rw [hi] at hnode
            change w.run ((read (tables db g) j).filter (test p)) =
              (read (tables db g) i).filter (test p)
            rw [hnode]
            exact w.pushdown p _ width (rowWidthProperty.correct db trivial g j width hw)
              h.1 h.2.1 h.2.2
          · rfl
        | none => rfl
      | _ => rfl
    | _ => rfl

end DAG
end SummonDB
