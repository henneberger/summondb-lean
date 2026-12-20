import SummonDB.Rules.Projection.Compose
import SummonDB.Metadata.Width

namespace SummonDB.DAG

def placeBeforeSpool : Expansion where
  apply g n := match n with
    | .project es i =>
      match prior g i with
      | .tableSpool k =>
        match read (tabulate rowWidthProperty.derive g) k with
        | some width =>
          if es.length < width && exprListSize es ≤ 2*width then
            ⟨[.tableSpool 0, .project es k],0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next es i =>
      split
      · next k hk =>
        split
        · split
          · change (read (tables db g) k).map (project es) =
              (read (tables db g) i).map (project es)
            rw [← prior_exec db g i, hk]
            rfl
          · rfl
        · rfl
      · rfl
    · rfl

def placementRule : Rule :=
  .ofExpansion ⟨"proj.costed-placement","projection",[.explore],29,
    fun | .project .. => true | _ => false⟩ placeBeforeSpool

end SummonDB.DAG
