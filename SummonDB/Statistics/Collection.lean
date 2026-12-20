import SummonDB.Statistics.Provider.Planning

namespace SummonDB
open Statistics

def Stats.collect (db : DB) : Stats :=
  let base := sourceStats db
  let sp : StatsProvider := {
    base
    profiles := fun name => some (collectTableProfile name (db name))
    width := fun name => (db name).head?.map List.length
    columnBytes := fun name => meanColumnBytes (db name) }
  {base with refine := some (sp.planStep base)}

theorem Stats.collect_columns (db : DB) (name : String) (col : Nat) :
    (Stats.collect db).columns name col =
      (Statistics.collectColumnDistribution (db name) col).toColumnStats := rfl


theorem Stats.collect_rows (db : DB) (name : String) :
    (collect db).rows name = (db name).length := rfl

end SummonDB
