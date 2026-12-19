import SummonDB.Statistics.Profile

namespace SummonDB

def Stats.collect (db : DB) : Stats where
  rows name := (db name).length
  columns name col :=
    { distinct := some (Statistics.nonNullNDV (db name) col)
      lower := Statistics.lowerNum? (db name) col
      upper := Statistics.upperNum? (db name) col }

theorem Stats.collect_columns (db : DB) (name : String) (col : Nat) :
    (Stats.collect db).columns name col =
      (Statistics.collectColumnDistribution (db name) col).toColumnStats := rfl


theorem Stats.collect_rows (db : DB) (name : String) :
    (collect db).rows name = (db name).length := rfl

end SummonDB
