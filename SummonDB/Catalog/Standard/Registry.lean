import SummonDB.Catalog.Standard.Families
import SummonDB.Rewrite.Registry.Composition
import SummonDB.Statistics.Cardinality

namespace SummonDB.Catalog

/-- Build the complete certified standard rule catalog with statistics-aware join ordering. -/
def standard (stats : Stats) : DAG.Registry :=
  DAG.standardRegistryWith fun g =>
    (DAG.tabulate (DAG.Node.planStats stats) g).map (some ·.rows)

end SummonDB.Catalog
