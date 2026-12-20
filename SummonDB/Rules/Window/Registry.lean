import SummonDB.Rules.Window.Pattern
import SummonDB.Rules.Window.Top
import SummonDB.Rules.Window.Lower
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Window.Simplify

namespace SummonDB.DAG

private theorem uncorrelatedSemi (l r : Table) :
    joinRows .semi (.const true) l r = if r.isEmpty then [] else l := by
  have h (a : Row) : r.filter (fun b => test (.const true) (a ++ b)) = r :=
    List.filter_eq_self.mpr (by intros; rfl)
  simp only [joinRows, limitRows, h]
  cases r.isEmpty <;> simp

/-- Push an uncorrelated existence guard below even order-sensitive windows. -/
def windowGuard : Expansion where
  apply g n := match n with
    | .join .semi (.const true) i j => match prior g i with
      | .window w a => ⟨[.window w 0, .join .semi (.const true) a j],0⟩
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next i j =>
      split
      · next w a hi =>
        change w.run (joinRows .semi (.const true) (read (tables db g) a) (read (tables db g) j)) =
          joinRows .semi (.const true) (read (tables db g) i) (read (tables db g) j)
        rw [← prior_exec db g i, hi, uncorrelatedSemi, uncorrelatedSemi]
        cases (read (tables db g) j).isEmpty <;> rfl
      · rfl
    · rfl

/-- Candidate window rules ready for coordinator (`00`) registration with witnesses. -/
def windowCandidateRules : List Rule :=
  [ .ofExpansion ⟨"window.frame-optimize", "window", cleanupPhases, 36,
      fun | .window .. => true | _ => false⟩ windowFrameOptimizeRule
  , .ofExpansion ⟨"window.merge", "window", cleanupPhases, 37,
      fun | .window .. => true | _ => false⟩ windowMergeRule
  , .ofExpansion ⟨"win.prune", "window", cleanupPhases, 34,
      fun | .project .. => true | _ => false⟩ windowPruneRule
  , .ofExpansion ⟨"win.to-agg", "window", [.explore], 37,
      fun | .window .. => true | _ => false⟩ windowToAggRule
  , .ofExpansion ⟨"win.topn", "window", [.explore], 28,
      fun | .filter .. => true | _ => false⟩ windowFirstRule
  , .ofExpansion ⟨"win.join-pushdown", "window", [.explore], 29,
      fun | .join .semi (.const true) .. => true | _ => false⟩ windowGuard ]

def windowFamily : List Rule :=
  windowCandidateRules ++ [singleRowPattern]

end SummonDB.DAG
