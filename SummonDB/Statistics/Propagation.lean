import SummonDB.Statistics.Distributions

namespace SummonDB

def Expr.stats (s : Stats) (source : String) : Expr → ColumnStats
  | .lit x => { distinct := some (if x == .null then 0 else 1), lower := x.number?, upper := x.number? }
  | .col i => s.columns source i
  | _ => {}

end SummonDB
