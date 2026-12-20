import DuckDBTest.Catalog

/-! DuckDB 2.0.1 system inventory from cypher-lean. Signatures do not certify rewrite laws. -/
open SummonDB

namespace DuckDBTest.IR

/-- Function categories distinguished by the DuckDB inventory. -/
inductive Kind where
  /-- An ordinary scalar function. -/
  | scalar
  /-- A function combining a group of rows. -/
  | aggregate
  /-- A function evaluated over a window. -/
  | window
  /-- A function producing a relation. -/
  | table
  /-- A macro expanding to a scalar expression. -/
  | scalarMacro
  /-- A macro expanding to a table expression. -/
  | tableMacro
  /-- A registered pragma. -/
  | pragma
  deriving Repr, DecidableEq, Hashable

/-- Recorded metadata for one overload. Optional fields preserve unavailable metadata. -/
structure Signature where
  /-- Function category used for lookup. -/
  kind : Kind
  /-- Name as reported by DuckDB. -/
  name : String
  /-- Reported argument names in order. -/
  parameters : List (Option String)
  /-- Reported argument types in order. -/
  types : List (Option String)
  /-- Type of a variadic argument, when supplied. -/
  variadic : Option String
  /-- Declared result type, where known. -/
  result : Option String
  /-- Stability classification as reported by DuckDB. -/
  stability : Option String
  /-- Reported side-effect flag. Missing metadata gives no purity guarantee. -/
  effects : Option Bool
  deriving Repr, DecidableEq

private def atom (s : String) := if s == "\\N" then none else some s
private def atoms (s : String) := if s.isEmpty then [] else (s.splitOn ";").map atom

private def decode (line : String) : Option Signature := do
  let [tag,name,ps,ts,v,r,s,e] := line.splitOn "\t" | none
  let kind ← match tag with
    | "scalar" => some Kind.scalar
    | "aggregate" => some .aggregate
    | "window" => some .window
    | "table" => some .table
    | "macro" => some .scalarMacro
    | "table_macro" => some .tableMacro
    | "pragma" => some .pragma
    | _ => none
  let effects ← match atom e with
    | none => some none
    | some "true" => some (some true)
    | some "false" => some (some false)
    | _ => none
  return ⟨kind,name,atoms ps,atoms ts,atom v,atom r,atom s,effects⟩

/-- Decoded overloads in the order of the checked-in inventory. -/
def signatures := (((include_str "duckdb.tsv").trim.splitOn "\n").mapM decode).getD []
private def key (s : Signature) := (s.kind,s.name.toLower)
private def byName := Overload.index key signatures

/-- Return all overloads of the requested name and kind, ignoring case. -/
def lookup (kind : Kind) (name : String) := byName[(kind,name.toLower)]?.getD []

/-- Indexed lookup agrees with filtering the entire signature inventory. -/
theorem lookup_complete (kind : Kind) (name : String) :
    lookup kind name = signatures.filter (fun s => key s == (kind,name.toLower)) :=
  Overload.index_complete key signatures _

end DuckDBTest.IR
