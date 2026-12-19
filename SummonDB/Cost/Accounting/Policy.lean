import SummonDB.Cost.Accounting

namespace SummonDB.Cost
open DAG

/-- Local pricing sees the same relative input estimates as the logical node.
Only the charge may vary with implementation. Cardinalities remain unchanged. -/
abbrev Charge := Nat → DAG.Node → (Nat → ResourceEstimate) → ResourceEstimate → ResourceVector

private def account (charge : Charge) : Nat → Graph → List ResourceEstimate → ResourceVector
  | offset, n :: g, e :: es =>
    (charge offset n (read es) e).serial (account charge (offset + 1) g es)
  | _, _, _ => .zero

def chargeCached (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph)
    (entries : List ResourceEstimate) (_h : entries = tabulate (Node.resourceEstimate s w sz) g)
    (charge : Charge) : ResourceVector :=
  account charge 0 g entries

def chargePlan (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) : Charge → ResourceVector :=
  let estimates := tabulate (Node.resourceEstimate s w sz) g
  chargeCached s w sz g estimates rfl

theorem chargePlan_default (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    chargePlan s w sz g (fun _ _ _ e => e.resources) = dagAllResources s w sz g := by
  suffices ∀ offset, account (fun _ _ _ e => e.resources) offset g
      (tabulate (Node.resourceEstimate s w sz) g) = dagAllResources s w sz g from this 0
  induction g with
  | nil => intro; rfl
  | cons n g ih =>
    intro offset
    rw [dagAllResources_cons, tabulate, account, ih]
    rfl

end SummonDB.Cost
