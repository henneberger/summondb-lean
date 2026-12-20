import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

/-- Pushing a projection through `UNION ALL` preserves exact row order and multiplicity. -/
theorem project_unionAll (es : List Expr) (a b : Table) :
    (setRows true (a ++ b)).map (project es) =
      setRows true (a.map (project es) ++ b.map (project es)) := by
  simp [setRows, List.map_append]

/-- Pushing a fused filter+projection (`.calc`) through `UNION ALL` preserves exact
row order and multiplicity. -/
theorem calc_unionAll (p : Pred) (es : List Expr) (a b : Table) :
    ((setRows true (a ++ b)).filter (test p)).map (project es) =
      setRows true (((a.filter (test p)).map (project es)) ++
        ((b.filter (test p)).map (project es))) := by
  simp [setRows, List.filter_append, List.map_append]

/-- Checks whether projection list `es` strictly narrows the inferred schema width of node `i`. -/
def isNarrowFor (sources : Schemas) (g : Graph) (i : Nat) (es : List Expr) : Bool :=
  match read (tabulate (Node.schema sources) g) i with
  | some s => decide (es.length < s.length)
  | none => false

/-- Certified `Expansion` pushing a narrow `.project` or `.calc` through `UNION ALL`
into both branch inputs. Because `Expansion.rebuild` retains the tail graph `g`, any
other consumer referencing the original `UNION ALL` node is preserved unchanged. -/
def pruneUnionExpansion (sources : Schemas) : Expansion where
  apply g n := match n with
    | .project es i =>
      match prior g i with
      | .union true a b =>
        if isNarrowFor sources g i es then
          ⟨[.union true 0 1, .project es (a + 1), .project es b], 0⟩
        else .keep n
      | _ => .keep n
    | .calc p es i =>
      match prior g i with
      | .union true a b =>
        if isNarrowFor sources g i es then
          ⟨[.union true 0 1, .calc p es (a + 1), .calc p es b], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | project es i =>
      dsimp only
      split
      · next a b hi =>
        split
        · change setRows true
              ((read (tables db g) a).map (project es) ++
               (read (tables db g) b).map (project es)) =
            (read (tables db g) i).map (project es)
          rw [← prior_exec db g i, hi]
          exact (project_unionAll es (read (tables db g) a)
            (read (tables db g) b)).symm
        · rfl
      · rfl
    | «calc» p es i =>
      dsimp only
      split
      · next a b hi =>
        split
        · change setRows true
              (((read (tables db g) a).filter (test p)).map (project es) ++
               ((read (tables db g) b).filter (test p)).map (project es)) =
            ((read (tables db g) i).filter (test p)).map (project es)
          rw [← prior_exec db g i, hi]
          exact (calc_unionAll p es (read (tables db g) a)
            (read (tables db g) b)).symm
        · rfl
      · rfl
    | _ => rfl

/-- Certified pass pushing narrow projections through `UNION ALL` under schema `sources`. -/
def pruneUnionPass (sources : Schemas) : Pass :=
  (pruneUnionExpansion sources).toPass "proj.prune"

/-- Certified `Rule` for `proj.prune`: pushes narrow projections through `UNION ALL`
to prune both branch inputs while preserving shared consumers. -/
def PruneTopicRule : Rule :=
  .ofPass
    ⟨"proj.prune", "projection", [.explore], 45,
      fun | .project .. | .calc .. => true | _ => false⟩
    pruneUnionPass

end SummonDB.DAG
