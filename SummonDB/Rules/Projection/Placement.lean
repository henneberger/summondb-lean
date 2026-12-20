import SummonDB.Rules.Projection.Compose
import SummonDB.Metadata.Width

namespace SummonDB.DAG

/-- Cost- and width-guided placement of a computed projection below a `tableSpool`.

`proj.costed-placement` recognises both `.project` and the fused filter+projection
`.calc` whose immediate input is a `tableSpool`.  Using the certified row width of the
spooled input (`rowWidthProperty`) and the AST-size cost proxy (`exprListSize`), the
projection/filter is moved before the spool when it is strictly narrower than the rows
being materialised (`es.length < width`) and its expression list is no more expensive
than twice the stored width (`exprListSize es ≤ 2 * width`).  Moving the narrowing
projection below the spool makes the materialised tuples narrower and, for a selective
`.calc`, lets the spool store only the surviving rows.

The rewrite is a pure re-ordering of the spool and the projection (the spool is an
identity read), so it is sound for every database: the relocated node consumes the
spooled input directly at the spool's own relative offset `k`. -/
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
    | .calc p es i =>
      match prior g i with
      | .tableSpool k =>
        match read (tabulate rowWidthProperty.derive g) k with
        | some width =>
          if es.length < width && exprListSize es ≤ 2*width then
            ⟨[.tableSpool 0, .calc p es k],0⟩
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
    · next p es i =>
      split
      · next k hk =>
        split
        · split
          · change ((read (tables db g) k).filter (test p)).map (project es) =
              ((read (tables db g) i).filter (test p)).map (project es)
            rw [← prior_exec db g i, hk]
            rfl
          · rfl
        · rfl
      · rfl
    · rfl

def placementRule : Rule :=
  .ofExpansion ⟨"proj.costed-placement","projection",[.explore],29,
    fun | .project .. => true | .calc .. => true | _ => false⟩ placeBeforeSpool

end SummonDB.DAG
