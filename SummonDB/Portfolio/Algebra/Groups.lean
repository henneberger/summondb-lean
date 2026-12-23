/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Groups.lean. -/
namespace SummonDB.Portfolio.Algebra

/-- Group by key: groups in order of first appearance, rows in input order. -/
def groupBy [DecidableEq β] (key : γ → β) : List γ → List (List γ)
  | [] => []
  | x :: xs =>
    (x :: xs.filter (fun y => decide (key y = key x))) ::
      groupBy key (xs.filter fun y => !decide (key y = key x))
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp))

/-- Flattening the groups preserves every occurrence, up to row order. -/
theorem groupBy.flatten_perm {A : Type _} {K : Sort _} [DecidableEq K] (key : A → K) (xs : List A) :
    (groupBy key xs).flatten.Perm xs := by
  cases xs with
  | nil => simp [groupBy]
  | cons x xs =>
    simp only [groupBy, List.flatten_cons, List.cons_append]
    let p := fun y => decide (key y = key x)
    have ih := groupBy.flatten_perm key (xs.filter fun y => !p y)
    exact ((ih.append_left _).trans (List.filter_append_perm p xs)).cons x
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

end SummonDB.Portfolio.Algebra
