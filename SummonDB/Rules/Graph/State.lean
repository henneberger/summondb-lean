import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Graph.Pruning
import SummonDB.DAG.Inputs

namespace SummonDB.Rules.Graph.State
open SummonDB.DAG

/-- A row transformation that commutes with one transition commutes with the
entire ordered bag traversal. No injectivity assumption is needed because ALL
never consults row equality for cycle detection. -/
theorem mapWalk (p q : Pred) (xs ys : List Expr) (f : Row → Row)
    (step : ∀ a b : Row, a.length = xs.length →
      test p (a ++ b) = test q (f a ++ b) ∧
      f (SummonDB.project xs (a ++ b)) = SummonDB.project ys (f a ++ b))
    (seed edges : Table) (limit : Nat) (hw : ∀ r ∈ seed, r.length = xs.length) :
    ((Iteration.mk p xs true limit).run seed edges).map f =
      (Iteration.mk q ys true limit).run (seed.map f) edges := by
  let advance := fun c es d => (joinRows .inner c d edges).map (SummonDB.project es)
  have comm (d : Table) (hd : ∀ r ∈ d, r.length = xs.length) :
      (advance p xs d).map f = advance q ys (d.map f) := by
    simp only [advance, joinRows]
    induction d with
    | nil => rfl
    | cons a d ih =>
      have ha := hd a (List.mem_cons_self ..)
      specialize ih fun x hx => hd x (List.mem_cons_of_mem a hx)
      simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.map_append, ih]
      congr 1
      clear ih hd
      induction edges with
      | nil => rfl
      | cons b bs ih =>
        have h := step a b ha
        simp only [List.map_cons, List.filter_cons, h.1]
        cases test q (f a ++ b) <;> simp [h.2, ih]
  suffices go : ∀ (n : Nat) (acc d : Table), (∀ r ∈ d, r.length = xs.length) →
      (iterateRows.go true (advance p xs) acc d n).map f =
        iterateRows.go true (advance q ys) (acc.map f) (d.map f) n by
    exact go limit seed seed hw
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro acc d hd
    have hstep : ∀ r ∈ advance p xs d, r.length = xs.length := by
      intro r hr
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      simp [SummonDB.project]
    have empty : (d.map f).isEmpty = d.isEmpty := by cases d <;> rfl
    simp only [iterateRows.go, empty, ↓reduceIte]
    split
    · rfl
    · rw [ih _ _ hstep, List.map_append, comm d hd]

private def wide := Pred.eq (.col 0) (.col 2)
private def narrow := Pred.eq (.col 0) (.col 1)
private def key : List Expr := [.col 0]
private def carry (v : Cell) : List Expr := [.col 0, .lit v]

/-- Drop a path payload when only the endpoint key is visible and the
payload never participates in the expansion predicate. -/
theorem endpoint (path : Expr) (seed edges : Table) (limit : Nat)
    (hw : ∀ r ∈ seed, r.length = 2) :
    ((Iteration.mk wide [.col 3, path] true limit).run seed edges).map (SummonDB.project key) =
      (Iteration.mk narrow [.col 2] true limit).run (seed.map (SummonDB.project key)) edges := by
  apply mapWalk _ _ _ _ _ _ _ _ _ hw
  intro a b ha
  match a with
  | x :: y :: [] => exact ⟨rfl, rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp at ha

def elidePath : Expansion where
  apply g n := match n with
    | .project es k =>
      match prior g k with
      | .repeatUnion ⟨p, [.col 3, path], true, limit⟩ i j =>
        if p = wide ∧ es = key ∧ read (tabulate rowWidthProperty.derive g) i = some 2 then
          ⟨[.repeatUnion ⟨narrow, [.col 2], true, limit⟩ 0 (j+1), .project key i], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next es k =>
      split
      · next p path limit i j hk =>
        split
        · next h =>
          obtain ⟨rfl, rfl, hw⟩ := h
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec]
          exact (endpoint path _ (read (tables db g) j) limit
            (rowWidthProperty.correct db trivial g i 2 hw)).symm
        · rfl
      · rfl
    · rfl

/-- Delay construction of the same payload in the seed and each output step
until after the traversal. The payload is restored even for zero-hop results. -/
theorem deferColumn (v : Cell) (e : Expr) (seed edges : Table) (limit : Nat) :
    ((Iteration.mk narrow [.col 2] true limit).run
        (seed.map (SummonDB.project [e])) edges).map (SummonDB.project (carry v)) =
      (Iteration.mk wide [.col 3, .lit v] true limit).run
        (seed.map (SummonDB.project [e, .lit v])) edges := by
  have hw : ∀ r ∈ seed.map (SummonDB.project [e]), r.length = 1 := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have step (a b : Row) (ha : a.length = 1) :
      test narrow (a ++ b) = test wide (SummonDB.project (carry v) a ++ b) ∧
      SummonDB.project (carry v) (SummonDB.project [.col 2] (a ++ b)) =
        SummonDB.project [.col 3, .lit v] (SummonDB.project (carry v) a ++ b) := by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
    exact ⟨rfl, rfl⟩
  rw [mapWalk narrow wide [.col 2] [.col 3, .lit v] _ step _ _ _ hw, List.map_map]
  rfl

def lateMaterialize : Expansion where
  apply g n := match n with
    | .repeatUnion ⟨p, [.col 3, .lit v], true, limit⟩ i j =>
      match prior g i with
      | .project [e, .lit w] k =>
        if p = wide ∧ v = w then
          ⟨[.project (carry v) 0, .repeatUnion ⟨narrow, [.col 2], true, limit⟩ 0 (j+1),
            .project [e] k], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p v limit i j =>
      split
      · next e w k hi =>
        split
        · next h =>
          obtain ⟨rfl, rfl⟩ := h
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g i, hi, Node.exec]
          exact deferColumn v e (read (tables db g) k) (read (tables db g) j) limit
        · rfl
      · rfl
    · rfl

def elideRule : Rule :=
  .ofExpansion ⟨"graph.path-mat-elide", "graph", [.explore], 60,
    fun | .project [.col 0] _ => true | _ => false⟩ elidePath

def lateRule : Rule :=
  .ofExpansion ⟨"rec.late-mat", "recursion", [.explore], 61,
    fun | .repeatUnion ⟨p, [.col 3, .lit _], true, _⟩ .. => p == wide
        | _ => false⟩ lateMaterialize

end SummonDB.Rules.Graph.State
