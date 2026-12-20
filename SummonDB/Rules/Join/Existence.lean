import SummonDB.Rewrite.Pattern
import SummonDB.Semantics.Observation

namespace SummonDB.DAG

private theorem commute (xs : Table) (p q : Row → Bool) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr (fun _ _ => Bool.and_comm ..)

def filterThroughExistence : FilterRule where
  match? p
    | .join .semi q i j => some [.join .semi q 0 (j+1), .filter p i]
    | .join .anti q i j => some [.join .anti q 0 (j+1), .filter p i]
    | .correlate .semi q f i j => some [.correlate .semi q f 0 (j+1), .filter p i]
    | .correlate .anti q f i j => some [.correlate .anti q f 0 (j+1), .filter p i]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case join k q i j =>
      cases k <;> simp at h <;> subst out <;>
        exact commute (read (tables db g) i) (test p) _
    case correlate k q f i j =>
      cases k <;> simp at h <;> subst out <;>
        exact commute (read (tables db g) i) (test p) _

theorem existence_drop_distinct (k : JoinKind) (hk : k = .semi ∨ k = .anti)
    (p : Pred) (l r : Table) :
    joinRows k p l r = joinRows k p l r.eraseDups := by
  have h (a : Row) := (SetEq.filter (fun b => test p (a ++ b))
    (SetEq.eraseDups_self r)).isEmpty_eq
  rcases hk with rfl | rfl <;> simp only [joinRows, limitRows, h]

def dropExistenceDistinct : Expansion where
  apply g n := match n with
    | .join k p i j =>
      if k = .semi ∨ k = .anti then
        match prior g j with
        | .union false a b => ⟨[.join k p (i+1) 0, .union true a b], 0⟩
        | _ => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      dsimp only
      split
      · next hk =>
        have hj := (prior_exec db g j).symm
        cases h : prior g j with
        | union all a b =>
          cases all with
          | true => rfl
          | false =>
            rw [h] at hj
            change joinRows k p (read (tables db g) i)
              (read (tables db g) a ++ read (tables db g) b) =
              joinRows k p (read (tables db g) i) (read (tables db g) j)
            rw [hj]
            exact existence_drop_distinct k hk p _ _
        | _ => rfl
      · rfl
    | _ => rfl

end SummonDB.DAG
