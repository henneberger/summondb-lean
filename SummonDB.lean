import SummonDB.Aggregate
import SummonDB.Search
import SummonDB.DAGSearch
import SummonDB.Catalog.Standard
import SummonDB.Catalog.Registry

namespace SummonDB

instance (priority := low) defaultCatalog : Catalog := Standard.catalog

end SummonDB
