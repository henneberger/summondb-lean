import SummonDB.Rules.Window.Simplify
import SummonDB.Metadata.Width

namespace SummonDB.DAG

private def firstRow (w : Nat) : Pred := .eq (.col w) (.lit (.num 1))

private theorem firstRow_test (r : Row) (w i : Nat) (hw : r.length = w) :
    test (firstRow w) (r ++ [Cell.num (i + 1)]) = true ↔ i = 0 := by
  subst w
  simp [test, firstRow, Pred.eval, Truth.accept, Cell.sqlEq, Expr.eval, Row.atCol,
    List.getElem?_append_right, Cell.num, Cell.null]

theorem windowFirst_sound (t : Table) (keys : List SortKey) (w : Nat)
    (hw : ∀ r ∈ t, List.length r = w) :
    (Window.run {order := keys, functions := [.rowNumber]} t).filter (test (firstRow w)) =
      Window.run {functions := [.rowNumber]} ((orderRows keys t).take 1) := by
  rw [Window.run_unpartitioned, Window.run_unordered]
  have hs : ∀ r ∈ orderRows keys t, List.length r = w :=
    fun r hr => hw r ((orderRows_perm keys t).mem_iff.mp hr)
  generalize orderRows keys t = rows at hs ⊢
  cases rows with
  | nil => rfl
  | cons r rs =>
    let number := fun (p : Row × Nat) => p.1 ++ [Cell.num (p.2+1)]
    have hnil : ((rs.zipIdx 1).map number).filter (test (firstRow w)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [number, List.getElem_zipIdx]
      rw [firstRow_test _ w _ (hs _ (List.mem_cons_of_mem _ (List.getElem_mem _)))]
      omega
    change (number (r, 0) :: (rs.zipIdx 1).map number).filter (test (firstRow w)) = [number (r,0)]
    rw [List.filter_cons, hnil, if_pos ((firstRow_test r w 0 (hs _ (by simp))).mpr rfl)]

def windowFirstRule : Expansion where
  apply g n := match n with
    | .filter p i =>
      match prior g i with
      | .window ⟨[], keys, [.rowNumber]⟩ j =>
        match read (tabulate rowWidthProperty.derive g) j with
        | some w =>
          if p = firstRow w then
            ⟨[.window {functions := [.rowNumber]} 0, .sort keys 0 (some 1) j], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next p i =>
      split
      · next keys j hi =>
        split
        · next w hw =>
          split
          · next h =>
            subst p
            simp only [Node.exec, ← prior_exec db g i, hi]
            exact (windowFirst_sound _ keys w (rowWidthProperty.correct db trivial g j w hw)).symm
          · rfl
        · rfl
      · rfl
    · rfl

end SummonDB.DAG
