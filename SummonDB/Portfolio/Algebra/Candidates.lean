/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Candidates.lean. -/
namespace SummonDB.Portfolio.Algebra.Materialize.Catalog
variable {α : Type}

/-- Compute the down-set of feasible catalogs. Each suffix is solved once.
The previous table is reused for the exclude and include transitions. -/
def subsets (width : Nat) : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let tail := subsets width xs
    tail ++ (tail.filter (fun ys => ys.length < width)).map (x :: ·)

theorem subsets_iff (width : Nat) (xs ys : List α) :
    ys ∈ subsets width xs ↔ ys.Sublist xs ∧ ys.length ≤ width := by
  induction xs generalizing ys with
  | nil => simp [subsets]; rintro rfl; simp
  | cons x xs ih =>
    rw [subsets,List.mem_append,List.mem_map]
    constructor
    · rintro (h | ⟨zs,h,rfl⟩)
      · exact ⟨((ih _).mp h).1.cons x,((ih _).mp h).2⟩
      · obtain ⟨sub,len⟩ := List.mem_filter.mp h
        exact ⟨((ih _).mp sub).1.cons₂ x,of_decide_eq_true len⟩
    · rintro ⟨h,len⟩
      cases h with
      | cons _ sub => exact .inl ((ih _).mpr ⟨sub,len⟩)
      | cons₂ _ sub =>
        simp only [List.length_cons] at len
        exact .inr ⟨_,List.mem_filter.mpr ⟨(ih _).mpr ⟨sub,by omega⟩,decide_eq_true len⟩,rfl⟩

def groups (width : Nat) (xs : List α) :=
  (subsets width xs).filter (!·.isEmpty)

theorem groups_iff (width : Nat) (xs ys : List α) :
    ys ∈ groups width xs ↔ ys.Sublist xs ∧ ys.length ≤ width ∧ ys ≠ [] := by
  simp [groups,subsets_iff,and_assoc]

end SummonDB.Portfolio.Algebra.Materialize.Catalog

namespace SummonDB.Portfolio.Algebra

export Materialize.Catalog (groups groups_iff subsets subsets_iff)

variable {A R G E : Type}

/-- Bounded agenda with caller-owned candidates, evidence and memo. -/
def explore (rules : List R) (offer : G → E → R → Option (G × E)) :
    Nat → G → List E → G
  | 0,g,_ | _,g,[] => g
  | n+1,g,e::todo =>
    let next := rules.foldl (fun (acc : G × List E) r =>
      match offer acc.1 e r with
      | none => acc
      | some (g',alt) => (g',alt :: acc.2)) (g,[])
    explore rules offer n next.1 (todo ++ next.2.reverse)

def closed (rules : List R) (run : R → A → A) (root : A)
    (entries : List E) (body : E → A) (present : A → Bool) :=
  present root && entries.all fun e => rules.all fun r => present (run r (body e))

inductive Reachable (rs : List R) (run : R → A → A) (q : A) : A → Prop where
  | start : Reachable rs run q q
  | step {a} (r : R) : r ∈ rs → Reachable rs run q a → Reachable rs run q (run r a)

theorem closed_complete {rules : List R} {run : R → A → A} {root q : A}
    {entries : List E} {body : E → A} {present : A → Bool}
    (lookup : ∀ a, present a → ∃ e ∈ entries, body e = a)
    (check : closed rules run root entries body present) (reach : Reachable rules run root q) :
    ∃ e ∈ entries, body e = q := by
  obtain ⟨seed,next⟩ := Bool.and_eq_true_iff.mp check
  induction reach with
  | start => exact lookup _ seed
  | step r hr _ ih =>
    obtain ⟨e,he,rfl⟩ := ih
    exact lookup _ (List.all_eq_true.mp (List.all_eq_true.mp next e he) r hr)

end SummonDB.Portfolio.Algebra
