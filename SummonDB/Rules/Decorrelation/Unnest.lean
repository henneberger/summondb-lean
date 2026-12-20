import SummonDB.Metadata.Cardinality.Singleton
import SummonDB.Metadata.Width
import SummonDB.Rules.Join.Elimination
import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

theorem uncollect_singleton (a : Row) (rs : Table) (c : Nat) (ord : Bool) (h : a.length ≤ c) :
    rs.flatMap (unnest (c - a.length) ord) =
      (joinRows .inner (.const true) [a] rs).flatMap (unnest c ord) := by
  rw [joinRows_inner_singleton_left, List.filter_eq_self.mpr (by intros; rfl), List.flatMap_map]
  congr 1
  funext b
  simp [unnest, Function.comp_def, Row.atCol, List.getElem?_append_right h]

def uncollectCorrelate : Expansion where
  apply g n := match n with
    | .uncollect c ord k =>
      match prior g k with
      | .correlate .inner (.const true) none i j =>
        match read (tabulate rowWidthProperty.derive g) i with
        | some w =>
          if isExactOneRow g i ∧ w ≤ c then .keep (.uncollect (c - w) ord j) else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next c ord k =>
      split
      · next i j hk =>
        split
        · next w hw =>
          split
          · next h =>
            change (read (tables db g) j).flatMap _ = (read (tables db g) k).flatMap _
            rw [← prior_exec db g k, hk]
            simp only [Node.exec]
            obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (isExactOneRow_sound db g i h.1)
            have len := rowWidthProperty.correct db trivial g i w hw a (by rw [ha]; simp)
            rw [ha, ← len]
            exact uncollect_singleton a _ c ord (len.trans_le h.2)
          · rfl
        · rfl
      · rfl
    · rfl

def uncollectRule : Rule :=
  .ofExpansion ⟨"subq.unnest-uncollect", "decorrelation", cleanupPhases, 27,
    fun | .uncollect .. => true | _ => false⟩ uncollectCorrelate

end SummonDB.DAG
