import SummonDB.IR.Types.Schema
import SummonDB.IR.Relational.Operators

namespace SummonDB.DAG

set_option maxHeartbeats 2000000 in
inductive Node where
  | scan (name : String)
  | values (schema : Schema) (rows : Table)
  | tableFunctionScan (fn : TableFunction)
  | filter (p : Pred) (i : Nat)
  | project (es : List Expr) (i : Nat)
  | calc (p : Pred) (es : List Expr) (i : Nat)
  | join (kind : JoinKind) (p : Pred) (i : Nat) (j : Nat)
  | aggregate (spec : Grouping) (i : Nat)
  | sort (keys : List SortKey) (offset : Nat) (fetch : Option Nat) (i : Nat)
  | window (spec : Window) (i : Nat)
  | union (all : Bool) (i : Nat) (j : Nat)
  | intersect (all : Bool) (i : Nat) (j : Nat)
  | minus (all : Bool) (i : Nat) (j : Nat)
  | correlate (kind : JoinKind) (p : Pred) (fetch : Option Nat) (i : Nat) (j : Nat)
  | exchange (distribution : Distribution) (i : Nat)
  | sortExchange (distribution : Distribution) (keys : List SortKey) (i : Nat)
  | uncollect (col : Nat) (ordinality : Bool) (i : Nat)
  | snapshot (start : Nat) (stop : Nat) (asOf : Cell) (i : Nat)
  | repeatUnion (spec : Iteration) (i : Nat) (j : Nat)
  | tableSpool (i : Nat)
  | matchRows (pattern : List Pred) (i : Nat)
  | asofJoin (spec : AsOf) (i : Nat) (j : Nat)
  | tableModify (name : String) (op : Modification) (i : Nat)
  deriving Repr, DecidableEq, Hashable

def Node.refs : Node → List Nat
  | .scan _ => []
  | .values _ _ => []
  | .tableFunctionScan _ => []
  | .filter _ i => [i]
  | .project _ i => [i]
  | .calc _ _ i => [i]
  | .join _ _ i j => [i, j]
  | .aggregate _ i => [i]
  | .sort _ _ _ i => [i]
  | .window _ i => [i]
  | .union _ i j => [i, j]
  | .intersect _ i j => [i, j]
  | .minus _ i j => [i, j]
  | .correlate _ _ _ i j => [i, j]
  | .exchange _ i => [i]
  | .sortExchange _ _ i => [i]
  | .uncollect _ _ i => [i]
  | .snapshot _ _ _ i => [i]
  | .repeatUnion _ i j => [i, j]
  | .tableSpool i => [i]
  | .matchRows _ i => [i]
  | .asofJoin _ i j => [i, j]
  | .tableModify _ _ i => [i]

def Node.mapRefs (f : Nat → Nat) : Node → Node
  | .scan name => .scan name
  | .values schema rows => .values schema rows
  | .tableFunctionScan fn => .tableFunctionScan fn
  | .filter p i => .filter p (f i)
  | .project es i => .project es (f i)
  | .calc p es i => .calc p es (f i)
  | .join kind p i j => .join kind p (f i) (f j)
  | .aggregate spec i => .aggregate spec (f i)
  | .sort keys offset fetch i => .sort keys offset fetch (f i)
  | .window spec i => .window spec (f i)
  | .union all i j => .union all (f i) (f j)
  | .intersect all i j => .intersect all (f i) (f j)
  | .minus all i j => .minus all (f i) (f j)
  | .correlate kind p fetch i j => .correlate kind p fetch (f i) (f j)
  | .exchange distribution i => .exchange distribution (f i)
  | .sortExchange distribution keys i => .sortExchange distribution keys (f i)
  | .uncollect col ordinality i => .uncollect col ordinality (f i)
  | .snapshot start stop asOf i => .snapshot start stop asOf (f i)
  | .repeatUnion spec i j => .repeatUnion spec (f i) (f j)
  | .tableSpool i => .tableSpool (f i)
  | .matchRows pattern i => .matchRows pattern (f i)
  | .asofJoin spec i j => .asofJoin spec (f i) (f j)
  | .tableModify name op i => .tableModify name op (f i)

theorem Node.refs_map (f : Nat → Nat) (n : Node) :
    (n.mapRefs f).refs = n.refs.map f := by cases n <;> rfl

end SummonDB.DAG
