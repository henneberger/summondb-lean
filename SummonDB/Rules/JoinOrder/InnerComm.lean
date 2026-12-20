import SummonDB.DAG.BagReplacement
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.JoinOrder.Algebra

namespace SummonDB.DAG

private def widthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

private theorem inner_comm_result (db : DB) (g : Graph) (p : Pred) (wl wr i j : Nat) :
    Replacement.result
      ⟨[.project (swapColsExprs wr wl) 0,
        .join .inner (p.mapExpr (Expr.substCols (swapColsExprs wr wl))) j i], 0⟩ db g =
      (joinRows .inner (p.mapExpr (Expr.substCols (swapColsExprs wr wl)))
        (read (tables db g) j) (read (tables db g) i) none).map
        (SummonDB.project (swapColsExprs wr wl)) := by
  simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons, read_cons, Node.exec]
  rfl

private theorem joinRows_inner_comm_subst_bag (wl wr : Nat) (p : Pred) (l r : Table)
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr) :
    BagEq ((joinRows .inner (p.mapExpr (Expr.substCols (swapColsExprs wr wl))) r l none).map
            (SummonDB.project (swapColsExprs wr wl)))
          (joinRows .inner p l r none) := by
  have hbase : BagEq ((joinRows .inner (.const true) r l none).map
      (SummonDB.project (swapColsExprs wr wl)))
      (joinRows .inner (.const true) l r none) := by
    have h := joinRows_inner_comm_bag wl wr (.const true) l r hl hr (by simp [predColsBelow])
    exact h
  have hfilt := BagEq.filter (test p) hbase
  have hleft :
      ((joinRows .inner (.const true) r l none).map
        (SummonDB.project (swapColsExprs wr wl))).filter (test p) =
      (joinRows .inner (p.mapExpr (Expr.substCols (swapColsExprs wr wl))) r l none).map
        (SummonDB.project (swapColsExprs wr wl)) := by
    simp only [joinRows, List.filter_map, Function.comp_def,
      List.filter_eq_self.mpr (show ∀ x ∈ _, test (.const true) x = true from fun _ _ => rfl)]
    congr 1
    apply List.filter_congr
    intro x _
    exact (Pred.test_substCols (swapColsExprs wr wl) p x).symm
  have hright :
      (joinRows .inner (.const true) l r none).filter (test p) =
      joinRows .inner p l r none := by
    simp [joinRows, List.filter_eq_self.mpr (fun _ _ => rfl)]
  rw [hleft, hright] at hfilt
  exact hfilt

/-- Verified `BagExpansion` for inner join commutativity:
swaps `A ⋈_p B` to `project (swapColsExprs wr wl) (B ⋈_{p'} A)` when `A` and `B`
have certified uniform row widths `wl` and `wr`. -/
def innerCommBagExpansion : BagExpansion where
  apply g n := match n with
    | .join .inner p i j =>
      match widthAt g i, widthAt g j with
      | some wl, some wr =>
        ⟨[.project (swapColsExprs wr wl) 0,
          .join .inner (p.mapExpr (Expr.substCols (swapColsExprs wr wl))) j i], 0⟩
      | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      cases k with
      | inner =>
        dsimp only
        cases hwl : widthAt g i with
        | none => exact BagEq.refl _
        | some wl =>
          cases hwr : widthAt g j with
          | none => exact BagEq.refl _
          | some wr =>
            rw [inner_comm_result]
            exact joinRows_inner_comm_subst_bag wl wr p _ _
              (rowWidthProperty.correct db trivial g i wl hwl)
              (rowWidthProperty.correct db trivial g j wr hwr)
      | _ => exact BagEq.refl _
    | _ => exact BagEq.refl _

/-- Bag-preserving inner join commutativity rule (`order.inner-comm`). -/
def innerCommRule : Rule :=
  .ofBagExpansion ⟨"order.inner-comm", "join-order", [.explore], 31,
    fun | .join .inner .. => true | _ => false⟩ innerCommBagExpansion

end SummonDB.DAG
