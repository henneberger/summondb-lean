import SummonDB.Rules.Graph.BoundedReuse
import SummonDB.Rules.Join.Existence

namespace SummonDB.Rules.Graph.Traversal
open SummonDB.DAG BoundedReuse

private theorem distinctResult (s : Iteration) (h : s.all = true) (xs edges : Table) :
    ({s with all := false} : Iteration).run xs edges = (s.run xs edges).eraseDups := by
  rw [← distinct_walk]
  cases s
  simp_all

/-- Under an endpoint existence or exclusion test every repeated visit is unobservable. -/
def reach : Expansion where
  apply g n := match n with
    | .join k p l r =>
      match prior g r with
      | .repeatUnion s i j =>
        if (k == .semi || k == .anti) && s.all && s.limit > 1 then
          ⟨[.join k p (l+1) 0, .repeatUnion {s with all := false} i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next k p l r =>
      split
      · next s i j hr =>
        split
        · next h =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g r, hr, Node.exec, distinctResult s h.1.2]
          exact (existence_drop_distinct k h.1.1 _ _ _).symm
        · rfl
      · rfl
    · rfl

/-- A DISTINCT recursion already deduplicates its seed, even when the two stages
traverse different relationships. Reduce the preceding walk before feeding it in. -/
def distinctSeed : Expansion where
  apply g n := match n with
    | .repeatUnion u l r =>
      match prior g l with
      | .repeatUnion s i j =>
        if !u.all && s.all && s.limit > 1 then
          ⟨[.repeatUnion u 0 (r+1), .repeatUnion {s with all := false} i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next u l r =>
      split
      · next s i j hl =>
        split
        · next h =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g l, hl, Node.exec, distinctResult s h.1.2]
          simp only [Iteration.run, h.1.1, iterateRows, Bool.false_eq_true, ↓reduceIte,
            Recursion.eraseDups_idempotent, DAG.read, List.getElem?_cons_zero, Option.getD_some]
        · rfl
      · rfl
    · rfl

/-- Eliminate repeated endpoint expansions under a first-occurrence UNION. -/
def pruneUnion : Expansion where
  apply g n := match n with
    | .union false l r =>
      match prior g l with
      | .repeatUnion s i j =>
        if s.all && s.limit > 1 then
          ⟨[.union false 0 (r+1), .repeatUnion {s with all := false} i j], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next l r =>
      split
      · next s i j hl =>
        split
        · next h =>
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g l, hl, Node.exec, distinctResult s (by simp only [Bool.and_eq_true] at h; exact h.1)]
          exact Recursion.eraseDups_append_left _ _
        · rfl
      · rfl
    · rfl

/-- Two successive closures over the same step normally restart with the entire
first result. Retain only the fresh delta at the boundary by using a single loop. -/
def semiNaive : Expansion where
  apply g n := match n with
    | .repeatUnion u l r =>
      match prior g l with
      | .repeatUnion s i j =>
        if !s.all && u == {s with limit := u.limit} && r == j &&
            s.limit != 0 && u.limit != 0 then
          .keep (.repeatUnion {s with limit := s.limit + u.limit} i j)
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next u l r =>
      split
      · next s i j hl =>
        split
        · next h =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
          obtain ⟨⟨⟨⟨ha, hu⟩, rfl⟩, _⟩, _⟩ := h
          simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g l, hl, Node.exec]
          conv => rhs; rw [hu]
          exact (iteration_run_bfs_depth_reuse s ha s.limit u.limit _ _).symm
        · rfl
      · rfl
    · rfl

private theorem twoSteps (s : Iteration) (h : s.limit = 2) (ha : s.all = true)
    (xs edges : Table) :
    let step := fun d => (joinRows .inner s.condition d edges).map (SummonDB.project s.project)
    xs ++ (step xs ++ step (step xs)) = s.run xs edges := by
  let advance := fun d => (joinRows .inner s.condition d edges).map (SummonDB.project s.project)
  have more (n : Nat) (acc d : Table) :
      iterateRows.go true advance acc d (n+1) =
        iterateRows.go true advance (acc ++ advance d) (advance d) n := by
    cases d with
    | nil =>
      have hn : advance [] = [] := rfl
      simp [hn, Recursion.iterateRows_go_nil_delta]
    | cons => rfl
  unfold Iteration.run
  rw [h, ha]
  change xs ++ (advance xs ++ advance (advance xs)) = iterateRows.go true advance xs xs 2
  rw [more, more, ← List.append_assoc]
  rfl

/-- Lower a zero-to-two hop pattern to two relational equi/theta joins and
ordered UNION ALL. The second join consumes only the one-hop relation. -/
def lowerTwo : Expansion where
  apply _ n := match n with
    | .repeatUnion s i j =>
      if s.limit == 2 && s.all then
        ⟨[.union true (i+5) 0, .union true 2 0,
          .project s.project 0, .join .inner s.condition 0 (j+2),
          .project s.project 0, .join .inner s.condition i j], 0⟩
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next s i j =>
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact twoSteps s h.1 h.2 (read (tables db g) i) (read (tables db g) j)
      · rfl
    · rfl

end SummonDB.Rules.Graph.Traversal
