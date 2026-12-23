import SummonDB.Portfolio.Fold

/-!
A DISTINCT count may be retained at its exact final grain when all varying
filters are functions of the group keys. SQL WHERE treats UNKNOWN identically
before or after grouping. Keep the supplier exclusion inside the producer,
including the null semantics of NOT IN. Recompute on changes to any input
since a supplier can be repeated across parts and files.
-/
namespace SummonDB.Portfolio.Fold
namespace FinalGroups
open Lean

def keys := ["p_brand", "p_type", "p_size"]
private def keySql := csv keys
private def projection := keySql ++ ", count(DISTINCT ps_suppkey) AS supplier_cnt"
private def joinTerm := "(p_partkey = ps_partkey)"
private def excludeTerm :=
  "(NOT (ps_suppkey = ANY(SELECT s_suppkey FROM supplier WHERE (s_comment ~~ '%Customer%Complaints%'))))"
private def ordering := " ORDER BY supplier_cnt DESC, " ++ keySql

def build := "SELECT " ++ projection ++ " FROM @unit JOIN part ON " ++ joinTerm ++
  " WHERE " ++ excludeTerm ++ group keys ++ " ORDER BY p_size, p_brand, p_type"

private def field (j : Json) (key : String) := (j.getObjVal? key).toOption.getD Json.null
private def txt (j : Json) (key : String) := (field j key).getStr?.toOption.getD ""
private def items (j : Json) (key : String) := ((field j key).getArr?.toOption.getD #[]).toList

private def keyOf (j : Json) : Option String := do
  guard (txt j "type" == "COLUMN_REF")
  let [.str name] := items j "column_names" | none
  guard (keys.contains name)
  return name

private def literal (j : Json) : Option String := do
  guard (txt j "class" == "CONSTANT")
  let lit := field j "literal"
  let .str value := field lit "text" | none
  match txt lit "kind" with
  | "STRING" =>
    -- The executor substitutes relation placeholders in the final SQL.
    guard (!value.contains '@')
    return "'" ++ value.replace "'" "''" ++ "'"
  | "INTEGER" =>
    guard (value.toNat?.isSome)
    return value
  | _ => none

-- Generate only expressions whose value is constant within each group.
-- Reconstruct the complete canonical SQL below so unsupported modifiers,
-- joins, aggregate filters and changes to the exclusion cannot slip through.
private partial def predicate (j : Json) : Option String := do
  let children := items j "children"
  match txt j "type" with
  | "COMPARE_IN" =>
    let k :: vs := children | none
    guard (!vs.isEmpty)
    return "(" ++ (← keyOf k) ++ " IN (" ++ csv (← vs.mapM literal) ++ "))"
  | "OPERATOR_NOT" =>
    let [child] := children | none
    return "(NOT " ++ (← predicate child) ++ ")"
  | "FUNCTION" =>
    let op := txt j "function_name"
    guard (["~~", "!~~"].contains op && field j "is_operator" == .bool true)
    let [lhs,rhs] := (items j "arguments").map (field · "expression") | none
    return "(" ++ (← keyOf lhs) ++ " " ++ op ++ " " ++ (← literal rhs) ++ ")"
  | t =>
    let some op := [("COMPARE_NOTEQUAL","!="),("COMPARE_EQUAL","="),
      ("COMPARE_LESSTHAN","<"),("COMPARE_LESSTHANOREQUALTO","<="),
      ("COMPARE_GREATERTHAN",">"),("COMPARE_GREATERTHANOREQUALTO",">=")].lookup t | none
    return "(" ++ (← keyOf (field j "left")) ++ " " ++ op ++ " " ++
      (← literal (field j "right")) ++ ")"

def reader (q : Query) (i : Nat) : Option (Nat × String) := do
  guard (q.types == ["VARCHAR","VARCHAR","INTEGER","BIGINT"])
  let [stmt] := items q.ast "statements" | none
  let node := field stmt "node"
  let w := field node "where_clause"
  guard (txt w "type" == "CONJUNCTION_AND" && (tables node).mergeSort == ["part","partsupp","supplier"])
  let terms := items w "children"
  guard (terms.length >= 3)
  let moved ← ((terms.drop 1).dropLast).mapM predicate
  let filters := String.intercalate " AND " moved
  let source := " FROM partsupp , part WHERE (" ++ joinTerm ++ " AND " ++ filters ++
                " AND " ++ excludeTerm ++ ")"
  guard (q.canonical == "SELECT " ++ projection ++ source ++ group keys ++ ordering)
  return (i, "SELECT " ++ keySql ++ ", supplier_cnt FROM @state WHERE " ++ filters ++ ordering)

end FinalGroups

def finalGroups (qs : List Query) : List Candidate :=
  let readers := qs.zipIdx.filterMap fun (q,i) => FinalGroups.reader q i
  if readers.isEmpty then [] else
    [{fact := "partsupp", deps := ["part","supplier"], whole := true,
      keys := FinalGroups.keys, build := FinalGroups.build, readers}]

/-- TPC-H uses 25 brands, 150 types and 50 sizes. Assume compressed dictionary
keys and counts. Sorted size bands permit pruning, but a scattered IN list can
touch every row group. Charge a full read. -/
def finalGroupCost (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  guard (c.build == FinalGroups.build)
  let n := min (25 * 150 * 50) (min (rows "part") (rows "partsupp"))
  return (n, 4, n)

end SummonDB.Portfolio.Fold
