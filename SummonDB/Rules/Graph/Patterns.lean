import SummonDB.Rules.Graph.Traversal
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Rules.JoinOrder.Algebra

namespace SummonDB.Rules.Graph.Patterns
open SummonDB.DAG BoundedReuse

private def repeatUnionArgs? : Node → Option (Iteration × Nat × Nat)
  | .repeatUnion s i j => some (s, i, j)
  | _ => none

private theorem repeatUnionArgs?_eq_some {n : Node} {s : Iteration} {i j : Nat}
    (h : repeatUnionArgs? n = some (s, i, j)) : n = .repeatUnion s i j := by
  cases n with
  | repeatUnion _ _ _ =>
    simp only [repeatUnionArgs?, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2.1, h.2.2]
  | _ => cases h

private def projectArgs? : Node → Option (List Expr × Nat)
  | .project es k => some (es, k)
  | _ => none

private theorem projectArgs?_eq_some {n : Node} {es : List Expr} {k : Nat}
    (h : projectArgs? n = some (es, k)) : n = .project es k := by
  cases n with
  | project _ _ =>
    simp only [projectArgs?, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  | _ => cases h

/-- One optional repetition following a homogeneous endpoint pattern extends the
upper bound. It must start at the same result and use exactly the same step. -/
def quantified : Expansion where
  apply g n := match n with
    | .union false l r =>
      match repeatUnionArgs? (prior g l), projectArgs? (prior g r) with
      | some (s, i, j), some (es, k) =>
        if !s.all && es == s.project && prior g k == .join .inner s.condition l j then
          .keep (.repeatUnion {s with limit := s.limit + 1} i j)
        else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next l r =>
      split
      · next s i j es k hl hr =>
        have hl' := repeatUnionArgs?_eq_some hl
        have hr' := projectArgs?_eq_some hr
        split
        · next h =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
          obtain ⟨⟨ha, rfl⟩, hk⟩ := h
          simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g r, hr', Node.exec, ← prior_exec db g k, hk, Node.exec,
            ← prior_exec db g l, hl', Node.exec]
          have he := iteration_run_bfs_depth_reuse s ha s.limit 1
            (read (tables db g) i) (read (tables db g) j)
          rw [Recursion.Iteration.run_one _ rfl] at he
          have ht : s.all = false := ha
          cases s
          simp only at ht
          subst ht
          exact he.symm
        · rfl
      · rfl
    · rfl

/-- No edge columns are observed after this bounded probe. A failed optional
match contributes one padded row, while a failed inner probe contributes none. -/
theorem firstMatch (optional : Bool) (w pad : Nat) (p : Pred) (es : List Expr) (l r : Table)
    (hw : ∀ a ∈ l, a.length = w) (hes : es.all (exprColsBelow w) = true) :
    (joinRows (if optional then .left pad else .inner) p l r (some 1)).map
        (SummonDB.project es) =
      (if optional then l else joinRows .semi p l r).map (SummonDB.project es) := by
  induction l with
  | nil => cases optional <;> rfl
  | cons a xs ih =>
    have ha (b : Row) := project_append_left es a b (hw a (List.mem_cons_self ..) ▸ hes)
    specialize ih fun x hx => hw x (List.mem_cons_of_mem a hx)
    cases optional <;>
      simp only [Bool.false_eq_true, ↓reduceIte, joinRows, limitRows, List.flatMap_cons,
        List.map_append, List.filter_cons, List.map_cons] at ih ⊢ <;>
      cases hits : r.filter (fun b => test p (a ++ b)) <;>
      rw [ih] <;> simp [extend, ha]

private def width (g : Graph) (i : Nat) := read (tabulate rowWidthProperty.derive g) i

/-- Both endpoint IDs are bound. Replace a first matching relationship with
an existence probe, retaining the order and multiplicity of endpoint pairs. -/
def expandInto : Expansion where
  apply g n := match n with
    | .project es k =>
      match prior g k with
      | .correlate .inner p (some 1) i j =>
        match width g i with
        | some w =>
          if es.all (exprColsBelow w) then
            ⟨[.project es 0, .join .semi p i j], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next es k =>
      split
      · next p i j hk =>
        split
        · next w hw =>
          split
          · next he =>
            simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
              read_cons, Node.exec]
            rw [← prior_exec db g k, hk, Node.exec]
            exact (firstMatch false w 0 p es _ _ (rowWidthProperty.correct db trivial g i w hw) he).symm
          · rfl
        · rfl
      · rfl
    · rfl

def optionalElim : Expansion where
  apply g n := match n with
    | .project es k =>
      match prior g k with
      | .correlate (.left pad) p (some 1) i j =>
        match width g i with
        | some w => if es.all (exprColsBelow w) then .keep (.project es i) else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next es k =>
      split
      · next pad p i j hk =>
        split
        · next w hw =>
          split
          · next he =>
            simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
              tables_cons, read_cons, Node.exec]
            rw [← prior_exec db g k, hk, Node.exec]
            exact (firstMatch true w pad p es _ _ (rowWidthProperty.correct db trivial g i w hw) he).symm
          · rfl
        · rfl
      · rfl
    · rfl

/-- Form the equijoin before projecting the edge endpoints. This shape is
eligible for hash join selection without first materializing the product. -/
def cartesian : Expansion where
  apply g n := match n with
    | .calc (.eq (.col a) (.col b)) es k =>
      match prior g k with
      | .join .inner (.const true) i j =>
        match width g i with
        | some w =>
          if a < w && w ≤ b then
            ⟨[.project es 0, .join .inner (.eq (.col a) (.col b)) i j], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next a b es k =>
      split
      · next i j hk =>
        split
        · split
          · simp only [Replacement.result, List.cons_append, List.nil_append,
              tables_cons, read_cons, Node.exec]
            rw [← prior_exec db g k, hk, Node.exec]
            simp [DAG.read, joinRows, List.filter_filter, test, Pred.eval, Truth.accept]
          · rfl
        · rfl
      · rfl
    · rfl

/-- Order independent existential expansions by the known upper bound on
each edge relation. An unknown bound ranks after any finite one. -/
private def prefer (g : Graph) (c b : Nat) : Bool :=
  let cache := tabulate cardProperty.derive g
  match (read cache c).upper, (read cache b).upper with
  | some u, some v => u < v
  | some _, none => true
  | _, _ => false

def expandOrder : Expansion where
  apply g n := match n with
    | .join .semi q l c =>
      match prior g l with
      | .join .semi p a b =>
        if prefer g c b then ⟨[.join .semi p 0 (b+1), .join .semi q a c], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next q l c =>
      split
      · next p a b hl =>
        split
        · simp only [Replacement.result, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [← prior_exec db g l, hl, Node.exec]
          exact (joinRows_semi_comm p q _ _ _).symm
        · rfl
      · rfl
    · rfl

end SummonDB.Rules.Graph.Patterns
