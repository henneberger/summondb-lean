import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

theorem singletonPattern (p : Pred) (rows : Table) :
    matchSequence [p] rows = rows.filter (test p) := by
  let select := fun (rs : Table) (i : Nat) =>
    let group := (rs.drop i).take 1
    if (!([test p].isEmpty) && group.length == 1 &&
        ([test p].zip group).all (fun (f, r) => f r))
    then some group.flatten else none
  change (List.range rows.length).filterMap (select rows) = _
  induction rows with
  | nil => rfl
  | cons a rs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
        List.filterMap_map, List.filter_cons]
    have h : (select (a :: rs) ∘ Nat.succ) = select rs := by
      funext i
      simp [select, List.drop_succ_cons]
    rw [h, ih]
    cases hp : test p a <;> simp [select, hp]

def singleRowPattern : Rule :=
  .ofExpansion ⟨"win.row-pattern-optimize", "window", cleanupPhases, 35,
    fun | .matchRows [_] _ => true | _ => false⟩ {
      apply := fun _ n => match n with
        | .matchRows [p] i => .keep (.filter p i)
        | _ => .keep n
      sound := by
        intro db g n
        split
        · exact (singletonPattern _ _).symm
        · rfl }

end SummonDB.DAG
