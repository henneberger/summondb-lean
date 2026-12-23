import SummonDB.Physical.Planning
import SummonDB.Physical.Ordering

namespace SummonDB.Physical
open DAG

/-- Filter structurally eligible decisions using source indexes and input order.
    Hash join feasibility has already been checked by `eligibleExt`. -/
def available (access : String → AccessCapabilities) (streamAggregates : Bool) (m : MultiRoot) :
    Nat × Decision → Bool
  | (_, .hashJoin _) => true
  | (i, .indexFilter) =>
    match m.graph[i]? with
    | some (.filter p child) =>
      match m.graph[i + 1 + child]? with
      | some (.scan name) => (access name).hasIndex (extractPointLookup p).cols
      | _ => false
    | _ => false
  | (i, .streamAgg) =>
    streamAggregates && match m.graph[i]? with
    | some (.aggregate spec child) =>
      match m.graph[i + 1 + child]? with
      | some (.sort ks _ _ _) | some (.sortExchange _ ks _) =>
        orderSatisfiesGrouping ks spec
      | _ => false
    | _ => false

/-- Apply the same capability checks to initial, rewritten and restored plans. -/
def Estimates.availableDecisions {sources : Schemas} {m : MultiRoot} {s : Stats}
    {w : Weights} {sz : Cost.RowSizing} (e : Estimates s w sz m) (a : Analysis sources m)
    (cap : Option Nat) (access : String → AccessCapabilities) (streamAggregates : Bool) :=
  (e.eligibleExt cap a).filter (available access streamAggregates m)

end SummonDB.Physical
