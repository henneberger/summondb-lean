import SummonDB.Statistics.Collection
import SummonDB.Statistics.Propagation

namespace SummonDB.Tests.Distributions
open Statistics DAG

private def rows : Table := [[1, 5], [1, 5], [2, 8], [.null, 8]]
private def db : DB := fun n => if n = "A" then rows else [[9], [9]]
private def base := Stats.collect db
private def d := collectColumnDistribution rows 0 2
private def stale := {d with provenance := { d.provenance with stale := true }}
private def refreshed := (collectTableProfile "B" [[10],[11],[12]]).applyToStats base

#guard d.consistent && !stale.consistent
#guard d.nullCount == 1 && d.ndv == 2 && d.maxFreq == 2
#guard d.filterEqInterval 1 == CardInterval.exact 2
#guard d.filterEqInterval .null == CardInterval.exact 0
#guard d.equiJoinInterval d == CardInterval.exact 5
#guard (collectColumnDistribution [] 0).ndv == 0
#guard (collectColumnDistribution [[.null],[.null]] 0).nullCount == 2
#guard compositeNDV rows [0,1] == 2
#guard (base.columns "A" 0).distinct == some 2
#guard (base.columns "B" 0).distinct == some 1
#guard (refreshed.columns "A" 0).lower == some 1
#guard (refreshed.columns "B" 0).distinct == some 3
#guard (Expr.stats refreshed "B" (.col 0)).upper == some 12
#guard (Expr.stats refreshed "A" (.lit .null)).distinct == some 0

theorem rangeRegression :
    (d.filterGtInterval 1).Contains (rows.filter (test (.gt (.col 0) (.lit 1)))).length :=
  (collectColumnDistribution_filterGt_sound rows 0 2 10 0 (by decide) 1).2

example (g : Graph) (i : Nat) :
    (read (tabulate (rowBoundProperty base).derive g) i).holds (read (tables db g) i) :=
  rowBoundProperty_correct base db (fun _ => rfl) g i

end SummonDB.Tests.Distributions
