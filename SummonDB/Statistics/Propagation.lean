import SummonDB.Statistics.Distributions

namespace SummonDB

def Expr.stats (s : Stats) : Expr → ColumnStats
  | .lit x => { distinct := some 1, lower := x.number?, upper := x.number? }
  | .col i => s.columns i
  | _ => {}

end SummonDB
