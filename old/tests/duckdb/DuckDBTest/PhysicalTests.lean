import SummonDB.Rules.Predicate.Implication
import DuckDBTest.Physical
import SummonDB.Rules.Stream.JoinWidth
import SummonDB.Statistics.Provider

open DuckDBTest.Native SummonDB.DAG

#guard (List.range 256 |>.filterMap Operator.ofCode).eraseDups.length == 89
#guard Operator.ofCode 0 == none
#guard Operator.ofCode 256 == none
#guard scanPrefixes ⟨[.project [.col 0] 0, .scan "a"],[0]⟩ (fun _ => some [.number,.number]) (fun _ => true) == [(0,1,1)]
#guard scanPrefixes ⟨[.union true 0 1, .project [.col 0] 0, .scan "a"],[0]⟩ (fun _ => some [.number,.number]) (fun _ => true) == []

#guard scanPrefixes ⟨[.project [.col 0] 0, .scan "a"],[0,1]⟩ (fun _ => some [.number,.number]) (fun _ => true) == []

#guard sharedTotals [{fn := .avg (.col 0)}, {fn := .sum (.col 0)}] [0] == [(0,1)]
#guard sharedTotals [{fn := .avg (.col 0)}, {fn := .sum (.col 1)}] [0] == [(0,0)]
#guard sharedTotals [{fn := .avg (.col 0), distinct := true}] [0] == []
#guard sharedTotals [{fn := .avg (.col 0)}] [] == []

open SummonDB SummonDB.Statistics
private def stats (_ : Nat) : ColumnStats :=
  { distinct := some 1000000, lower := some 0, upper := some 1000000 }
#guard columnRows stats (.eq (.col 0) (.lit (.num 7))) 6000000 == some 6
#guard columnRows stats (.eq (.col 0) (.lit (.num (-1)))) 6000000 == some 0
#guard columnRows stats (.gt (.lit (.scalar (.date 250000))) (.col 0)) 6000000 == some 1500000

#guard safeScale (stats 0) (-7)
#guard !safeScale (stats 0) 2148
#guard !safeScale {} 2
#guard !safeScale {lower := some (-2147483648), upper := some 10} (-1)

private def band : Pred :=
  .and (.neg (.gt (.lit (.num 250000)) (.col 0))) (.gt (.lit (.num 350000)) (.col 0))
#guard columnRows stats band 6000000 == some 600000

private def key : Pred := .eq (.col 0) (.col 1)
private def alternatives : Pred :=
  .or (.and key (.isNull (.col 2)))
      (.or (.and (.gt (.col 3) (.lit 0)) key) (.and key (.isNull (.col 4))))
#guard (DAG.splitConjuncts alternatives.factorFilter).contains key

private def localA : Pred := .eq (.col 0) (.lit 1)
private def localB : Pred := .eq (.col 0) (.lit 2)
private def mixed : Pred :=
  .or (.and localA (.isNull (.col 1))) (.and (.isNull (.col 2)) localB)
#guard mixed.localCondition (predColsBelow 1) == .or localA localB
#guard (Pred.or localA (.isNull (.col 1))).localCondition (predColsBelow 1) == .const true
