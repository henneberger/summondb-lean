import Std.Data.HashMap

namespace DuckDBTest.IR.Overload

variable {A K : Type} [BEq K] [Hashable K]

def index (key : A → K) (rows : List A) : Std.HashMap K (List A) :=
  rows.foldr (fun row m => m.insert (key row) (row :: m[(key row)]?.getD [])) ∅

/-- Indexing cannot omit an overload or hide an ambiguity by collapsing duplicates. -/
theorem index_complete [LawfulBEq K] (key : A → K) (rows : List A) (k : K) :
    (index key rows)[k]?.getD [] = rows.filter (fun a => key a == k) := by
  induction rows with
  | nil => simp [index]
  | cons a rows ih =>
    change ((index key rows).insert (key a) (a :: (index key rows)[key a]?.getD []))[k]?.getD [] = _
    rw [Std.HashMap.getElem?_insert,List.filter_cons]
    by_cases h : key a = k
    · simp [h,ih]
    · simp [h,ih]

end DuckDBTest.IR.Overload
