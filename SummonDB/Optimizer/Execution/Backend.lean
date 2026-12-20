import SummonDB.Physical.Planning
import SummonDB.Storage.BloomProbe
import SummonDB.Physical.Compiled
import SummonDB.Storage.Packed
import SummonDB.Storage.Advanced
import SummonDB.Optimizer.Execution.Dataflow
import SummonDB.Storage.Search
import SummonDB.Physical.Join.Adaptive
import SummonDB.Optimizer.Execution.Analytic
import SummonDB.Storage.Connector
import SummonDB.Stream.Maintenance
import SummonDB.Physical.Join.FirstMatch
import SummonDB.Storage.Encoding.Shared
import SummonDB.DAG.Traversal.Indexed
import SummonDB.Storage.Pruning

namespace SummonDB
open DAG Physical Storage

structure Execution where
  bloomBits : Nat := 0
  compiled : Bool := false
  packed : Option Storage.Packed := none
  advanced : Option Storage.Advanced := none
  scheduling : Option Execution.Scheduling := none
  search : SearchAccess := {}
  adaptive : Option Physical.Adaptive := none
  analytic : Option Physical.Analytic := none
  connector : Option Connector := none
  stream : Option Stream.Maintenance := none
  index : IndexProvider := fun _ => none
  segments : (t : Table) → Option {ss : List Segment //
    concatSegments ss = t ∧ ∀ s ∈ ss, s.Valid} := fun _ => none

  columnar : ColumnarProvider := fun _ => none
  encoded : (rows : Table) → Option (FilterAccess rows) := fun _ => none
  ordered : OrderProvider := fun _ _ => none
  counts : CountsProvider := fun _ _ => none

end SummonDB
