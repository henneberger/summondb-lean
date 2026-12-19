import SummonDB.Tests.CostFixtures

namespace SummonDB.Tests
open DAG

#guard costAt 1000 q == 800
#guard costAt 1000 pushed == 640
#guard costAt 9000 pushed == 960
#guard read (tabulate (Node.cardinality { rows := fun _ => 100 }) q) 0 == 50

end SummonDB.Tests
