import SummonDB.Rules.Projection.Compose

namespace SummonDB.DAG.Generated

def reuse (es : List Expr) (e : Expr) : Expr :=
  if e.size ≤ 1 then e else
    let src := e.substCols es
    if src ∈ es then .col (es.idxOf src) else e

theorem reuse_eval (es : List Expr) (r : Row) (e : Expr) :
    (reuse es e).eval (project es r) = e.eval (project es r) := by
  unfold reuse
  split
  · rfl
  · dsimp only
    split
    · next h =>
      have hi := List.idxOf_lt_length_iff.mpr h
      simp only [Expr.eval, Row.atCol, project, List.getElem?_map]
      rw [List.getElem?_eq_getElem hi]
      simpa [List.getElem_idxOf, project] using Expr.subst_eval es r e
    · rfl

theorem reuse_list_eval (es xs : List Expr) (r : Row) :
    project (xs.map (reuse es)) (project es r) =
      project xs (project es r) := by
  simp only [project, List.map_map, Function.comp_def]
  exact List.map_congr_left fun e _ => reuse_eval es r e

theorem filter_reuse (es : List Expr) (p : Pred) (t : Table) :
    (t.map (project es)).filter (test (p.mapExpr (reuse es))) =
      (t.map (project es)).filter (test p) := by
  rw [List.filter_map, List.filter_map]
  congr 2
  funext r
  simp [Function.comp_def, test, Pred.map_eval _ _ _ (reuse_eval es r)]

def expansion : Expansion where
  apply g n := match n with
    | .filter p i =>
      match prior g i with
      | .project es _ => .keep (.filter (p.mapExpr (reuse es)) i)
      | _ => .keep n
    | .project xs i =>
      match prior g i with
      | .project es _ => .keep (.project (xs.map (reuse es)) i)
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next p i =>
      split
      · next es j h =>
        change (read (tables db g) i).filter _ = (read (tables db g) i).filter _
        rw [← prior_exec db g i, h]
        exact filter_reuse es p _
      · rfl
    · next xs i =>
      split
      · next es j h =>
        change (read (tables db g) i).map _ = (read (tables db g) i).map _
        rw [← prior_exec db g i, h]
        simp only [Node.exec, List.map_map]
        congr 1
        funext r
        exact (reuse_list_eval es xs r).symm
      · rfl
    · rfl

def rule : Rule :=
  .ofExpansion ⟨"expr.gc-substitute", "projection", [.explore], 47,
    fun | .filter .. | .project .. => true | _ => false⟩ expansion

end SummonDB.DAG.Generated
