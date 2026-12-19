import SummonDB.Statistics.Distributions

namespace SummonDB

def Stats.collect (db : DB) : Stats := { rows := fun n => (db n).length }


theorem Stats.collect_rows (db : DB) (name : String) :
    (collect db).rows name = (db name).length := rfl

end SummonDB
