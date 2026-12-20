import SummonDB.DAG.Inputs
import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Ordering.TopK

namespace SummonDB
namespace DAG

def topFetchExpansion : Expansion where
  apply g n := match n with
    | .sort (k :: ks) offset (some fetch) i =>
      match prior g i with
      | .tableSpool j => ⟨[.tableSpool 0, .sort (k :: ks) offset (some fetch) j], 0⟩
      | .values s rows =>
        if s.sortable (k :: ks) && rows.all s.accepts then
          .keep (.values s (topKSlice (k :: ks) offset fetch rows))
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | sort keys offset fetch i =>
      cases keys with
      | nil => rfl
      | cons k ks =>
        cases fetch with
        | none => rfl
        | some count =>
          dsimp only
          cases hpr : prior g i with
          | tableSpool j =>
            change limitRows (some count) ((orderRows (k :: ks) (read (tables db g) j)).drop offset) =
              limitRows (some count) ((orderRows (k :: ks) (read (tables db g) i)).drop offset)
            rw [← prior_exec db g i, hpr]
            rfl
          | values s rows =>
            dsimp only
            split
            · next hok =>
              simp only [Bool.and_eq_true] at hok
              have hchild : read (tables db g) i = rows := by
                have := prior_exec db g i
                rw [hpr] at this
                exact this.symm
              have hc : KeysComparable (· ∈ rows) (k :: ks) :=
                keysComparable_of_sortable_accepts s (k :: ks) rows hok.1 hok.2
              change topKSlice (k :: ks) offset count rows =
                limitRows (some count) ((orderRows (k :: ks) (read (tables db g) i)).drop offset)
              rw [hchild]
              exact topKSlice_eq_sort_slice (List.cons_ne_nil k ks) offset count rows hc
            · rfl
          | _ => rfl
    | _ => rfl

def TopFetchTopicRule : Rule :=
  .ofExpansion
    ⟨"access.topn-pushdown", "access", [.explore], 45,
      fun | .sort (_ :: _) _ (some _) _ => true | _ => false⟩
    topFetchExpansion

end DAG
end SummonDB
