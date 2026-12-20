import SummonDB.IR.Types.Schema
import SummonDB.IR.Relational.Operators

namespace SummonDB.DAG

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
  deriving Repr, Hashable

private def Node.Payload : Nat → Type
  | 0 => String
  | 1 => Schema × Table
  | 2 => TableFunction
  | 3 => Pred × Nat
  | 4 => List Expr × Nat
  | 5 => Pred × List Expr × Nat
  | 6 => JoinKind × Pred × Nat × Nat
  | 7 => Grouping × Nat
  | 8 => List SortKey × Nat × Option Nat × Nat
  | 9 => Window × Nat
  | 10 => Bool × Nat × Nat
  | 11 => Bool × Nat × Nat
  | 12 => Bool × Nat × Nat
  | 13 => JoinKind × Pred × Option Nat × Nat × Nat
  | 14 => Distribution × Nat
  | 15 => Distribution × List SortKey × Nat
  | 16 => Nat × Bool × Nat
  | 17 => Nat × Nat × Cell × Nat
  | 18 => Iteration × Nat × Nat
  | 19 => Nat
  | 20 => List Pred × Nat
  | 21 => AsOf × Nat × Nat
  | 22 => String × Modification × Nat
  | _ => Unit

private instance (k : Nat) : DecidableEq (Node.Payload k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq String)
  | 1 => inferInstanceAs (DecidableEq (Schema × Table))
  | 2 => inferInstanceAs (DecidableEq TableFunction)
  | 3 => inferInstanceAs (DecidableEq (Pred × Nat))
  | 4 => inferInstanceAs (DecidableEq (List Expr × Nat))
  | 5 => inferInstanceAs (DecidableEq (Pred × List Expr × Nat))
  | 6 => inferInstanceAs (DecidableEq (JoinKind × Pred × Nat × Nat))
  | 7 => inferInstanceAs (DecidableEq (Grouping × Nat))
  | 8 => inferInstanceAs (DecidableEq (List SortKey × Nat × Option Nat × Nat))
  | 9 => inferInstanceAs (DecidableEq (Window × Nat))
  | 10 => inferInstanceAs (DecidableEq (Bool × Nat × Nat))
  | 11 => inferInstanceAs (DecidableEq (Bool × Nat × Nat))
  | 12 => inferInstanceAs (DecidableEq (Bool × Nat × Nat))
  | 13 => inferInstanceAs (DecidableEq (JoinKind × Pred × Option Nat × Nat × Nat))
  | 14 => inferInstanceAs (DecidableEq (Distribution × Nat))
  | 15 => inferInstanceAs (DecidableEq (Distribution × List SortKey × Nat))
  | 16 => inferInstanceAs (DecidableEq (Nat × Bool × Nat))
  | 17 => inferInstanceAs (DecidableEq (Nat × Nat × Cell × Nat))
  | 18 => inferInstanceAs (DecidableEq (Iteration × Nat × Nat))
  | 19 => inferInstanceAs (DecidableEq Nat)
  | 20 => inferInstanceAs (DecidableEq (List Pred × Nat))
  | 21 => inferInstanceAs (DecidableEq (AsOf × Nat × Nat))
  | 22 => inferInstanceAs (DecidableEq (String × Modification × Nat))
  | _ + 23 => inferInstanceAs (DecidableEq Unit)

private def Node.toSigma : Node → Σ k : Nat, Node.Payload k
  | .scan a => ⟨0, a⟩
  | .values a b => ⟨1, a, b⟩
  | .tableFunctionScan a => ⟨2, a⟩
  | .filter a b => ⟨3, a, b⟩
  | .project a b => ⟨4, a, b⟩
  | .calc a b c => ⟨5, a, b, c⟩
  | .join a b c d => ⟨6, a, b, c, d⟩
  | .aggregate a b => ⟨7, a, b⟩
  | .sort a b c d => ⟨8, a, b, c, d⟩
  | .window a b => ⟨9, a, b⟩
  | .union a b c => ⟨10, a, b, c⟩
  | .intersect a b c => ⟨11, a, b, c⟩
  | .minus a b c => ⟨12, a, b, c⟩
  | .correlate a b c d e => ⟨13, a, b, c, d, e⟩
  | .exchange a b => ⟨14, a, b⟩
  | .sortExchange a b c => ⟨15, a, b, c⟩
  | .uncollect a b c => ⟨16, a, b, c⟩
  | .snapshot a b c d => ⟨17, a, b, c, d⟩
  | .repeatUnion a b c => ⟨18, a, b, c⟩
  | .tableSpool a => ⟨19, a⟩
  | .matchRows a b => ⟨20, a, b⟩
  | .asofJoin a b c => ⟨21, a, b, c⟩
  | .tableModify a b c => ⟨22, a, b, c⟩

private def Node.ofSigma : (Σ k : Nat, Node.Payload k) → Option Node
  | ⟨0, a⟩ => some (.scan a)
  | ⟨1, a, b⟩ => some (.values a b)
  | ⟨2, a⟩ => some (.tableFunctionScan a)
  | ⟨3, a, b⟩ => some (.filter a b)
  | ⟨4, a, b⟩ => some (.project a b)
  | ⟨5, a, b, c⟩ => some (.calc a b c)
  | ⟨6, a, b, c, d⟩ => some (.join a b c d)
  | ⟨7, a, b⟩ => some (.aggregate a b)
  | ⟨8, a, b, c, d⟩ => some (.sort a b c d)
  | ⟨9, a, b⟩ => some (.window a b)
  | ⟨10, a, b, c⟩ => some (.union a b c)
  | ⟨11, a, b, c⟩ => some (.intersect a b c)
  | ⟨12, a, b, c⟩ => some (.minus a b c)
  | ⟨13, a, b, c, d, e⟩ => some (.correlate a b c d e)
  | ⟨14, a, b⟩ => some (.exchange a b)
  | ⟨15, a, b, c⟩ => some (.sortExchange a b c)
  | ⟨16, a, b, c⟩ => some (.uncollect a b c)
  | ⟨17, a, b, c, d⟩ => some (.snapshot a b c d)
  | ⟨18, a, b, c⟩ => some (.repeatUnion a b c)
  | ⟨19, a⟩ => some (.tableSpool a)
  | ⟨20, a, b⟩ => some (.matchRows a b)
  | ⟨21, a, b, c⟩ => some (.asofJoin a b c)
  | ⟨22, a, b, c⟩ => some (.tableModify a b c)
  | ⟨_ + 23, _⟩ => none

private theorem Node.ofSigma_toSigma (n : Node) : Node.ofSigma (Node.toSigma n) = some n := by
  cases n <;> rfl

private theorem Node.toSigma_injective {a b : Node} (h : a.toSigma = b.toSigma) : a = b :=
  Option.some.inj (by simpa only [Node.ofSigma_toSigma] using congrArg Node.ofSigma h)

/-- Linear-size `DecidableEq` avoiding the quadratic O(N²) match generated by `deriving DecidableEq`. -/
instance : DecidableEq Node := fun a b =>
  match h1 : a.toSigma, h2 : b.toSigma with
  | ⟨k1, v1⟩, ⟨k2, v2⟩ =>
    if hk : k1 = k2 then by
      subst hk
      exact if hv : v1 = v2 then
        isTrue (Node.toSigma_injective (by rw [h1, h2, hv]))
      else
        isFalse (fun h => hv (by
          have hs : (⟨k1, v1⟩ : Σ k, Node.Payload k) = ⟨k1, v2⟩ := by rw [← h1, ← h2, h]
          cases hs; rfl))
    else
      isFalse (fun h => hk (by
        have hs : (⟨k1, v1⟩ : Σ k, Node.Payload k) = ⟨k2, v2⟩ := by rw [← h1, ← h2, h]
        cases hs; rfl))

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
