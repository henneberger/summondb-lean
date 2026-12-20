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

/-- A consumer that only reads the endpoint column cannot distinguish the wide
traversal output from its endpoint projection, so any such projection commutes
with `project key`. -/
theorem project_es_wide (es : List Expr) (h : es.all (exprColsBelow 1) = true)
    (w : Row) (hw : 0 < w.length) :
    SummonDB.project es w = SummonDB.project es (SummonDB.project key w) := by
  cases w with
  | nil => simp at hw
  | cons w0 wt =>
    have hkw : SummonDB.project key (w0 :: wt) = [w0] := by
      simp [SummonDB.project, key, Row.atCol, Expr.eval]
    rw [hkw]
    simp only [SummonDB.project]
    apply List.map_congr_left
    intro e he
    have hcol : exprColsBelow 1 e = true := List.all_eq_true.mp h e he
    have hcol' : exprColsBelow [w0].length e = true := by simpa using hcol
    have hv := expr_eval_append_left [w0] wt e hcol'
    simpa using hv

/-- Row width of an iteration output equals the width of the step projection. -/
private theorem iterateRows_go_width' (all : Bool) (w : Nat) (advance : Table → Table)
    (hadv : ∀ d, ∀ r ∈ advance d, r.length = w) :
    ∀ (n : Nat) (acc delta : Table), (∀ r ∈ acc, r.length = w) →
      ∀ r ∈ iterateRows.go all advance acc delta n, r.length = w
  | 0, _, _, hacc, r, hr => hacc r hr
  | n + 1, acc, delta, hacc, r, hr => by
    unfold iterateRows.go at hr
    dsimp only at hr
    split at hr
    · exact hacc r hr
    · apply iterateRows_go_width' all w advance hadv n _ _ ?_ r hr
      intro x hx
      rcases List.mem_append.mp hx with ha | hf
      · exact hacc x ha
      · cases all
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hf
          exact hadv delta x (SetEq.mem_eraseDups.mp hf.1)
        · simp only [↓reduceIte] at hf
          exact hadv delta x hf

theorem run_width (p : Pred) (xs : List Expr) (all : Bool) (limit : Nat)
    (seed edges : Table) (hw : ∀ r ∈ seed, r.length = xs.length) :
    ∀ w ∈ (Iteration.mk p xs all limit).run seed edges, w.length = xs.length := by
  intro w hwmem
  unfold Iteration.run iterateRows at hwmem
  have hinit : ∀ r ∈ (if all then seed else seed.eraseDups), r.length = xs.length := by
    intro r hr
    cases hall : all with
    | true => exact hw r (by simpa [hall] using hr)
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hr
      exact hw r (SetEq.mem_eraseDups.mp hr)
  apply iterateRows_go_width' all xs.length _ ?_ limit _ _ hinit w hwmem
  intro d r hr
  rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
  simp [SummonDB.project]

theorem elide_correct (es : List Expr) (path : Expr) (seed edges : Table) (limit : Nat)
    (hes : es.all (exprColsBelow 1) = true)
    (hw : ∀ r ∈ seed, r.length = 2) :
    ((Iteration.mk narrow [.col 2] true limit).run
        (seed.map (SummonDB.project key)) edges).map (SummonDB.project es) =
      ((Iteration.mk wide [.col 3, path] true limit).run seed edges).map
        (SummonDB.project es) := by
  rw [← endpoint path seed edges limit hw, List.map_map]
  apply List.map_congr_left
  intro w hwmem
  have hlen : 0 < w.length := by
    have h2 := run_width wide [.col 3, path] true limit seed edges hw w hwmem
    have hlen2 : ([.col 3, path] : List Expr).length = 2 := rfl
    rw [hlen2] at h2
    omega
  exact (project_es_wide es hes w hlen).symm

def elidePath : Expansion where
  apply g n := match n with
    | .project es k =>
      match prior g k with
      | .repeatUnion ⟨p, [.col 3, path], true, limit⟩ i j =>
        if p = wide ∧ es.all (exprColsBelow 1) = true ∧
            read (tabulate rowWidthProperty.derive g) i = some 2 then
          ⟨[.project es 0, .repeatUnion ⟨narrow, [.col 2], true, limit⟩ 0 (j+1),
            .project key i], 0⟩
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
          obtain ⟨rfl, hes, hw⟩ := h
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          rw [← prior_exec db g k, hk, Node.exec]
          exact elide_correct es path (read (tables db g) i) (read (tables db g) j) limit
            hes (rowWidthProperty.correct db trivial g i 2 hw)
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
    fun | .project es _ => es.all (exprColsBelow 1) | _ => false⟩ elidePath

def lateRule : Rule :=
  .ofExpansion ⟨"rec.late-mat", "recursion", [.explore], 61,
    fun | .repeatUnion ⟨p, [.col 3, .lit _], true, _⟩ .. => p == wide
        | _ => false⟩ lateMaterialize

end SummonDB.Rules.Graph.State
