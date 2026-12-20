import SummonDB.Adapters.Iceberg.Catalog

namespace SummonDB.Adapters.Iceberg

open SummonDB
open SummonDB.Statistics
open SummonDB.Cost

/-- Build a `Cost.Subdivision` list for a table in `cat` evaluated against predicate `p`. -/
def IcebergCatalog.subdivisionsFor (cat : IcebergCatalog) (tableName : String) (p : Pred) :
    List Subdivision :=
  match cat.find? tableName with
  | none => []
  | some tbl =>
    tbl.meta.fragments.zipIdx.map fun (f, idx) =>
      let pruned : Bool := decideFragment f.data p == .skip
      Subdivision.fromSegment idx tableName f.data pruned

end SummonDB.Adapters.Iceberg
