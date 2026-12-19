import SummonDB.Cost.Model
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests
open DAG

def costAt (bp : Nat) := DAG.cost { rows := fun _ => 100, selectivity := fun _ => bp } {}

end SummonDB.Tests
