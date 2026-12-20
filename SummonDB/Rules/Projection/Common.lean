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

private def repeatedWork (es : List Expr) : Bool :=
  let work := es.filter fun e => e.size > 1
  work.eraseDups.length < work.length

def commonExpressions : Expansion where
  apply _ n := match n with
    | .project es i =>
      if repeatedWork es then ⟨[.project (restoreExprs es) 0, .project es.eraseDups i], 0⟩
      else .keep n
    | .calc p es i =>
      if repeatedWork es then ⟨[.project (restoreExprs es) 0, .calc p es.eraseDups i], 0⟩
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | project es i =>
      dsimp only
      split
      · change ((read (tables db g) i).map (project es.eraseDups)).map (project (restoreExprs es)) =
          (read (tables db g) i).map (project es)
        simp [List.map_map, Function.comp_def, restoreExprs_sound]
      · rfl
    | «calc» p es i =>
      dsimp only
      split
      · change (((read (tables db g) i).filter (test p)).map (project es.eraseDups)).map
          (project (restoreExprs es)) = ((read (tables db g) i).filter (test p)).map (project es)
        simp [List.map_map, Function.comp_def, restoreExprs_sound]
      · rfl
    | _ => rfl

def commonExpressionRule : Rule :=
  .ofExpansion ⟨"expr.cse", "projection", [.explore], 46,
    fun | .project es _ | .calc _ es _ => repeatedWork es | _ => false⟩ commonExpressions

end SummonDB.DAG
