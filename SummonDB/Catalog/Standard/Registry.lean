import SummonDB.Catalog.Standard.Families
import SummonDB.Rewrite.Registry.Composition
import SummonDB.Statistics.Cardinality

namespace SummonDB.Catalog

/-- Build the complete certified standard rule catalog with statistics- and sample-aware join ordering. -/
def standard (stats : Stats) : DAG.Registry :=
  DAG.standardRegistryFor stats

end SummonDB.Catalog
