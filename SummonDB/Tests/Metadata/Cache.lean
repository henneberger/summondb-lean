import SummonDB.Metadata.Cache.Plan

namespace SummonDB.Tests.Metadata.Cache
open DAG

private def sources : Schemas := fun name => if name = "input" then some [.number] else none
private def tailGraph : Graph := [.filter (.const true) 0, .values [.number] [[1],[2]]]
private def base : MultiRoot := ⟨.union true 0 0 :: tailGraph, [0, 1, 0]⟩
private def cached := Analysis.build sources base
private def edit : MultiRoot := ⟨.project [] 0 :: .tableSpool 0 :: tailGraph, [0, 2, 0]⟩
private def reroot : MultiRoot := ⟨base.graph, [2, 0, 2, 1]⟩
private def replaced : MultiRoot := ⟨[.filter (.const true) 0, .scan "input"], [0]⟩

#guard cached.validate == some [[.number], [.number], [.number]]
#guard (cached.lookup 2).2.1 == .exact 2
#guard (cached.lookup 2).2.2.1 == some 1
#guard (cached.lookup 2).2.2.2.2
#guard Transfer.sharedLength base.graph edit.graph == 2
#guard Transfer.sharedLength base.graph reroot.graph == 3
#guard Transfer.sharedLength base.graph replaced.graph == 0
#guard (cached.refresh reroot).entries == cached.entries
#guard (cached.refresh edit).entries.drop 2 == cached.entries.drop 1
#guard (cached.refresh edit).validate == some [[], [.number], []]
#guard (cached.refresh replaced).lookup 0 == (Analysis.build sources replaced).lookup 0
#guard (cached.refresh ⟨base.graph, [3]⟩).validate == none
#guard (cached.refresh ⟨.scan "missing" :: tailGraph, [1]⟩).validate == none
#guard (cached.refresh ⟨[.tableSpool 1], []⟩).validate == none
#guard (cached.refresh .empty).validate == some []

example (m u : MultiRoot) (a : Analysis sources m) :
    (a.refresh u).validate = u.validate sources :=
  (a.refresh u).validate_eq

example (m u : MultiRoot) (a : Analysis sources m) (i : Nat) (db : DB) :
    ((a.refresh u).lookup i).2.1.holds (read (tables db u.graph) i) :=
  ((a.refresh u).lookup_sound db i).1

example (xs ys zs : Graph) :
    (ys ++ zs).length - Transfer.sharedLength (xs ++ zs) (ys ++ zs) ≤ ys.length :=
  Transfer.changedLength_le xs ys zs

end SummonDB.Tests.Metadata.Cache
