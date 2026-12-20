import SummonDB.Rules.Decorrelation.Exists
import SummonDB.Rules.Predicate.Unshift
import SummonDB.Metadata.Width

namespace SummonDB.Rules.Decorrelation
open DAG

theorem existsOnce (k : JoinKind) (hk : k = .semi ∨ k = .anti) (l r : Table)
    (p q : Pred) (w : Nat) (hw : ∀ a ∈ l, a.length = w) (hq : predUnshiftCols w p = some q)
    (fetch : Option Nat) :
    joinRows k (.const true) l (limitRows (some 1) (r.filter (test q))) fetch =
      joinRows k p l r fetch := by
  rw [show limitRows (some 1) (r.filter (test q)) =
      limitRows (some 1) (orderRows [] (r.filter (test q))) from rfl,
      ← stripExistsSort k hk _ [] _ _ (some 1) (by decide)]
  have h (a) (ha : a ∈ l) :
      (r.filter (test q)).filter (fun b => test (.const true) (a ++ b)) =
        r.filter (fun b => test p (a ++ b)) := by
    simp only [test, Pred.eval, Truth.accept, Option.getD, List.filter_true]
    apply List.filter_congr
    intro b _
    exact (predUnshiftCols_test a b (by rwa [hw a ha])).symm
  rcases hk with rfl | rfl <;> apply List.filter_congr <;> intro a ha <;> simp only [h a ha]

def existsOnceRule : Expansion where
  apply g n := match n with
    | .correlate k p f i j =>
      if k = .semi ∨ k = .anti then
        match DAG.read (tabulate rowWidthProperty.derive g) i with
        | some w =>
          match predUnshiftCols w p with
          | some q =>
            if p = .const true then .keep n else
              ⟨[.correlate k (.const true) f (i+2) 0, .sort [] 0 (some 1) 0, .filter q j], 0⟩
          | _ => .keep n
        | _ => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | correlate k p f i j =>
      dsimp only
      split
      · next hk =>
        split
        · next w hw =>
          split
          · next q hq =>
            split
            · rfl
            · exact existsOnce k hk _ (DAG.read (tables db g) j) p q w
                (rowWidthProperty.correct db trivial g i w hw) hq f
          · rfl
        · rfl
      · rfl
    | _ => rfl

end SummonDB.Rules.Decorrelation
