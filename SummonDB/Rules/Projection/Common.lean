import SummonDB.Rules.Projection.Compose
import SummonDB.Semantics.Observation

namespace SummonDB.DAG

def restoreExprs (es : List Expr) := es.map fun e => Expr.col (es.eraseDups.idxOf e)

theorem restoreExprs_sound (es : List Expr) (r : Row) :
    project (restoreExprs es) (project es.eraseDups r) = project es r := by
  unfold project restoreExprs
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  have hi := List.idxOf_lt_length_iff.mpr (SetEq.mem_eraseDups.mpr he)
  simp only [Function.comp_def, Expr.eval, Row.atCol]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [List.getElem_idxOf]

theorem restoreExprs_project (es : List Expr) (t : Table) :
    (t.map (project es.eraseDups)).map (project (restoreExprs es)) = t.map (project es) :=
  List.map_congr_left fun r _ => restoreExprs_sound es r

/-- The deduplicated rows and the index-restoring reads compose exactly. One-tuple entries
    `[e]` keep the intermediate projection type-valid: each outer read is a `.col` at the
    index of the entry it reproduces. -/
theorem restoreExprs_of_singleton (es : List Expr) (r : Row) :
    project (es.map fun _ => Expr.col (es.eraseDups.idxOf _))
        (project (es.eraseDups.map fun e => [e]) r) = project es r := by
  unfold project
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  have hi : es.eraseDups.idxOf e < es.eraseDups.length :=
    List.idxOf_lt_length_iff.mpr (SetEq.mem_eraseDups.mpr he)
  simp only [Function.comp_def, Expr.eval, Row.atCol]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [List.getElem_idxOf, List.idxOf_lt_length_iff.mpr
    (SetEq.mem_eraseDups.mpr he)]

theorem restore_singleton_project (es : List Expr) (t : Table) :
    (t.map (project (es.eraseDups.map fun e => [e]))).map
        (project (es.map fun _ => Expr.col (es.eraseDups.idxOf _))) = t.map (project es) :=
  List.map_congr_left fun r _ => restoreExprs_of_singleton es r

theorem restore_singleton_calc (p : Pred) (es : List Expr) (t : Table) :
    (((t.map (project (es.eraseDups.map fun e => [e]))).filter (test p)).map
        (project (es.map fun _ => Expr.col (es.eraseDups.idxOf _)))) =
      (t.filter (test p)).map (project es) := by
  rw [List.filter_map, List.filter_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_def]
  exact restoreExprs_of_singleton es r

/-- A shared expression must contain a non-column node: a column read already yields one
    identical value per row of its input table. -/
def workExpressions (es : List Expr) : Bool :=
  es.any fun e => !(e matches .col _)

private def repeatedWork (es : List Expr) : Bool :=
  let work := es.filter fun e => e.size > 1
  work.eraseDups.length < work.length

/-- A repeated expression is evaluated once per row and then re-read by index. The whole
    duplicated expression list — repeated entries included — is shared through a
    well-typed intermediate projection, and the outer `project`/`calc` rebuilds the
    original list from that shared row. -/
def commonExpressions : Expansion where
  apply _ n := match n with
    | .project es i =>
      if repeatedWork es then
        ⟨[.project (es.eraseDups.map fun e => [e]) 0,
          .project (es.map fun _ => Expr.col (es.eraseDups.idxOf _)) 0,
          .project es.eraseDups i], 0⟩
      else .keep n
    | .calc p es i =>
      if repeatedWork es then
        ⟨[.project (es.eraseDups.map fun e => [e]) 0,
          .calc p (es.map fun _ => Expr.col (es.eraseDups.idxOf _)) 0,
          .calc p es.eraseDups i], 0⟩
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | project es i =>
      dsimp only
      split
      · next h =>
        change ((((read (tables db g) i).map
            (project (es.eraseDups.map fun e => [e]))).map
            (project (es.map fun _ => Expr.col (es.eraseDups.idxOf _)))).map
            (project es.eraseDups)) =
          (read (tables db g) i).map (project es)
        rw [restore_singleton_project, restoreExprs_project]
      · rfl
    | «calc» p es i =>
      dsimp only
      split
      · next h =>
        change (((((read (tables db g) i).map
            (project (es.eraseDups.map fun e => [e]))).filter (test p)).map
            (project (es.map fun _ => Expr.col (es.eraseDups.idxOf _)))).map
            (project es.eraseDups)) = ((read (tables db g) i).filter (test p)).map (project es)
        rw [restore_singleton_calc, restoreExprs_project]
      · rfl
    | _ => rfl

def commonExpressionRule : Rule :=
  .ofExpansion ⟨"expr.cse", "projection", [.explore], 46,
    fun | .project es _ | .calc _ es _ => repeatedWork es | _ => false⟩
    commonExpressions

end SummonDB.DAG
