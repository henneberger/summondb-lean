import Lean.Data.Json
/-! Shared input and producer types for the DuckDB SQL adapter. -/
namespace SummonDB.Portfolio.Fold
open Lean
structure Query where
  canonical : String
  ast : Json
  types : List String
  -- Bound input types for single-relation arithmetic. Missing metadata
  -- disables rewrites that need the input scale.
  inputTypes : Option (List (String × String)) := none
  deriving FromJson, ToJson, Inhabited

partial def tables (j : Json) : List String :=
  match j with
  | .arr xs => xs.toList.flatMap tables
  | .obj m =>
    if (j.getObjValAs? String "type").toOption == some "BASE_TABLE" then
      [((j.getObjValAs? String "table_name").toOption.getD "")]
    else m.fold (fun acc _ v => acc ++ tables v) []
  | _ => []

def cut (s sep : String) : String × String :=
  let xs := s.splitOn sep
  (xs.headD "", String.intercalate sep xs.tail!)

-- Only use for expressions whose literals cannot contain parentheses.
def balanced (s : String) : Option (String × String) := do
  let mut depth := 1
  let mut n := 0
  for c in s.toList do
    if c == '(' then depth := depth + 1
    if c == ')' then depth := depth - 1
    if depth == 0 then return (s.take n, s.drop (n+1))
    n := n+1
  none

def csv (xs : List String) := String.intercalate ", " xs
def group (ks : List String) := if ks.isEmpty then "" else " GROUP BY " ++ csv ks

structure Candidate where
  fact : String
  deps : List String
  build : String
  readers : List (Nat × String)
  keys : List String
  whole : Bool := false
  -- Separate key sets and accumulator counts for one shared input scan.
  grains : List (List String × Nat) := []
  edges : List ((Nat × String) × (Nat × String)) := []
  deriving Repr, Inhabited

end SummonDB.Portfolio.Fold
