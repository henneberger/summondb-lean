/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Materialize/StateCapacity.lean. -/
import SummonDB.Portfolio.StateBudget
import SummonDB.Portfolio.State

namespace SummonDB.Portfolio.Materialize.StateBudget
open SummonDB.Portfolio.Compiler.StatePortfolio

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- The byte cost of a portfolio is the sum of its disjoint buffer lists.
This requires an accurate buffer description per state. Shared buffers
must be assigned to a single owner. The on-demand fallback is separate. -/
theorem portfolio_bytes (states : List Path) (buffers : Path → List Nat)
    (accounted : ∀ s ∈ states, s.bytes = (buffers s).sum) :
    (states.flatMap buffers).sum = (states.map Path.bytes).sum := by
  induction states with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, sum_append, List.map_cons, List.sum_cons,
      accounted s (by simp), ih (fun t h => accounted t (by simp [h]))]

/-- Even at an early search cutoff, the selected retained state fits the
native buffer budget, provided the candidate costs describe those buffers.
Peak workspace needed by a particular builder is checked during execution. -/
theorem selected_capacity (p : Problem) (nodes : Nat) (limit : UInt64)
    (cap : p.maxBytes = some limit.toNat) (buffers : Path → List Nat)
    (accounted : ∀ s ∈ p.candidates.toList, s.bytes = (buffers s).sum) :
    let states := members p (solve p nodes).result.selected
    ∃ used, Reachable limit used (states.flatMap buffers) := by
  let xs := (solve p nodes).result.selected
  have ok := (solve p nodes).feasible
  have complete : SummonDB.Portfolio.Compiler.StatePortfolio.fits p xs := by
    have h := List.all_eq_true.mp ok xs.length (List.mem_range.mpr (Nat.lt_succ_self _))
    simpa only [xs, List.take_length] using h
  simp only [SummonDB.Portfolio.Compiler.StatePortfolio.fits, cap, Bool.and_eq_true, Option.all_some, decide_eq_true_eq] at complete
  apply (capacity_iff limit _).mpr
  rw [portfolio_bytes]
  · exact complete.2.1.1
  · intro s hs
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hs
    exact accounted s (by
      rw [Array.mem_toList_iff]
      exact Array.mem_of_getElem? hi)

end SummonDB.Portfolio.Materialize.StateBudget
