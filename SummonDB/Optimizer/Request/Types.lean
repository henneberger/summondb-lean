import SummonDB.Optimizer.Request.Requirements
import SummonDB.DAG.Equivalence.Outputs
import SummonDB.Semantics.Typing.Conformance
import SummonDB.Physical.Policy
import SummonDB.Physical.Access.Capabilities

namespace SummonDB

inductive Strategy where
  | exact
  | bounded (width : Nat)
  | hep (rounds : Nat)
  /-- Reprice a prepared variant against the original, falling back to normal search on misses.
      The optional binding selects a variant and never substitutes data in the query. -/
  | prepared (binding : Option Cell)
  /-- Replay enabled rule IDs and zero-based offer positions as one atomic alternative. -/
  | replay (script : List (String × Nat))
  deriving Repr, DecidableEq

def Strategy.width : Strategy → Option Nat
  | .bounded w => some w
  | _ => none

/-- Caller-owned cache entry. Equivalence holds for every database conforming to `sources`,
    including all values supplied by a runtime parameter relation. -/
structure PreparedPlan (sources : Schemas) where
  input : DAG.MultiRoot
  output : DAG.MultiRoot
  sound : DAG.Refines (fun db => db.Conforms sources) .bag output input
  binding : Option Cell
  disabled : List String
  rules : List String
  policy : Physical.Policy

structure OptimizationRequest where
  plan : DAG.MultiRoot
  sources : Schemas
  strategy : Strategy := .exact
  disabled : List String := []
  maxBuildRows : Option Nat := none
  access : String → Physical.AccessCapabilities := fun _ => {}
  streamAggregates : Bool := true
  /-- Number of eligible positions in the finite physical search space. -/
  physicalDepth : Option Nat := none
  cache : List (PreparedPlan sources) := []
  requirements : Requirements := {}

end SummonDB
