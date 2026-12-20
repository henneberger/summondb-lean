import DuckDBTest.Case
import DuckDBTest.Snapshot
import DuckDBTest.OverloadIndex

/-! Offline metadata. Regenerate with cypher-lean/tools/duckdb_inventory/export_profile.py.
Exact signature lookup is a binding check, never a semantic rewrite law. -/
open SummonDB

namespace DuckDBTest.IR.Catalog

inductive Kind where
  | scalar | aggregate
  deriving Repr, DecidableEq, Hashable

structure Signature where
  result : String
  stability : String
  sideEffects : Bool
  deriving Repr, DecidableEq

private def aliases : Std.HashMap String String :=
  (typeData.splitOn "\n").foldl (fun m line =>
    match line.splitOn "\t" with
    | [name,ty] => m.insert name ty
    | _ => m) {}

structure Entry where
  kind : Kind
  name : String
  args : List String
  variadic : Option String
  metadata : Signature
  verified : Bool
  deriving Repr, DecidableEq

private def rows (data : String) (verified : Bool) : List Entry :=
  data.trim.splitOn "\n" |>.filterMap fun line => do
    let name :: args :: kind :: result :: stability :: effects :: rest := line.splitOn "\t"
      | none
    let tail ← match verified,rest with
      | true,[] | false,["-"] => some none
      | false,[t] => some (some t)
      | _,_ => none
    let k ← match kind with
      | "scalar" => some Kind.scalar
      | "aggregate" => some Kind.aggregate
      | _ => none
    let ts := if args.isEmpty then [] else args.splitOn (if verified then "," else ";")
    return ⟨k,name,ts,tail,⟨result,stability,effects != "false"⟩,verified⟩

def fixed := rows functionData true
def deferred := rows deferredData false
def entries := fixed ++ deferred

private def key (kind : Kind) (name : String) := (kind == .aggregate, name.toLower)
private def entryKey (e : Entry) := key e.kind e.name
private def byName := Overload.index entryKey entries

def lookup (kind : Kind) (name : String) : List Entry :=
  byName[key kind name]?.getD []

def matchesCall (kind : Kind) (name : String) (e : Entry) : Bool :=
  entryKey e == key kind name

def Entry.arity (e : Entry) (n : Nat) : Bool :=
  if e.variadic.isSome then decide (n ≥ e.args.length) else n == e.args.length

theorem lookup_complete (kind : Kind) (name : String) :
    lookup kind name = entries.filter (matchesCall kind name) :=
  Overload.index_complete entryKey entries (key kind name)

def canonical? (name : String) := aliases[name.toUpper]?
def signature? (kind : Kind) (name : String) (args : List String) : Option Signature := do
  let [e] := (lookup kind name).filter (fun e => e.verified && e.args == args) | none
  return e.metadata

def stable (kind : Kind) (name result : String) (args : List String) : Bool :=
  match signature? kind name args with
  | some s => s.result == result && s.stability == "CONSISTENT" && !s.sideEffects
  | none => false

/-- Scalar tags used by the bound-expression adapter. -/
def supportsScalar : Builtin → Bool
  | .charLength => stable .scalar "length" "BIGINT" ["VARCHAR"]
  | .startsWith => stable .scalar "starts_with" "BOOLEAN" ["VARCHAR", "VARCHAR"]
  | op@(.mapChars _) =>
    (op == lower && stable .scalar "lower" "VARCHAR" ["VARCHAR"]) ||
    (op == upper && stable .scalar "upper" "VARCHAR" ["VARCHAR"])
  | .like => stable .scalar "~~" "BOOLEAN" ["VARCHAR", "VARCHAR"]
  | .year => stable .scalar "year" "BIGINT" ["DATE"]
  | _ => false

def countProductSupported :=
  stable .aggregate "count_star" "BIGINT" [] &&
  stable .scalar "*" "BIGINT" ["BIGINT","BIGINT"]

private def aggregateTemplate (name arg result : String) :=
  (lookup .aggregate name).any fun e =>
    e.args == [arg] && e.variadic.isNone && e.metadata == ⟨result, "CONSISTENT", false⟩

def splitDecimal :=
  aggregateTemplate "avg" "DECIMAL" "DECIMAL" &&
  aggregateTemplate "sum" "DECIMAL" "DECIMAL" &&
  aggregateTemplate "count" "ANY" "BIGINT" &&
  stable .scalar "/" "DOUBLE" ["DOUBLE", "DOUBLE"]

def scaleSupported :=
  stable .aggregate "sum" "HUGEINT" ["INTEGER"] &&
  stable .scalar "*" "INTEGER" ["INTEGER","INTEGER"] &&
  stable .scalar "*" "HUGEINT" ["HUGEINT","HUGEINT"]

def typeCount := aliases.size
def overloadCount := fixed.length

end DuckDBTest.IR.Catalog
