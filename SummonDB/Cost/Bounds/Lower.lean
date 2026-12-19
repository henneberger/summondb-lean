import SummonDB.Cost.Pricing.Plans

namespace SummonDB.Cost

open DAG

/-- Admissible lower-bound contract for branch-and-bound / DP search pruning (Owner 07). -/
def LowerBound {α : Type} (cost : α → Nat) (lb : α → Nat) : Prop :=
  ∀ x, lb x ≤ cost x

theorem prune_admissible_strict {α : Type} {cost lb : α → Nat}
    (hlb : LowerBound cost lb) {incumbent : Nat} {x : α} (h : incumbent < lb x) :
    incumbent < cost x :=
  Nat.lt_of_lt_of_le h (hlb x)

theorem prune_admissible_weak {α : Type} {cost lb : α → Nat}
    (hlb : LowerBound cost lb) {incumbent : Nat} {x : α} (h : incumbent ≤ lb x) :
    incumbent ≤ cost x :=
  Nat.le_trans h (hlb x)

/-- Root node local resources: an exact lower bound on whole-graph resource consumption. -/
def rootLocalResources (s : Stats) (w : Weights := {}) (sz : RowSizing := {}) :
    Graph → ResourceVector
  | [] => .zero
  | n :: g => (headLocalResources s w sz n g).resources

theorem rootLocal_le_dagAll (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    rootLocalResources s w sz g ≤ dagAllResources s w sz g := by
  cases g with
  | nil => exact ResourceVector.le_refl _
  | cons n g => exact ResourceVector.le_serial_left _ _

theorem rootLocal_le_serial (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    rootLocalResources s w sz g ≤ serialResources s w sz g := by
  cases g with
  | nil => exact ResourceVector.le_refl _
  | cons n g =>
    simp only [rootLocalResources, serialResources, serialFrom_cons, rootDemand, ↓reduceIte,
      ResourceVector.repeatSerial_one]
    exact ResourceVector.le_serial_left _ _

theorem rootLocal_le_shared (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (g : Graph) :
    rootLocalResources s w sz g ≤ sharedResources s w sz ov g := by
  cases g with
  | nil => exact ResourceVector.le_refl _
  | cons n g =>
    simp only [rootLocalResources, sharedResources, sharedFrom_cons, rootDemand, ↓reduceIte,
      sharedNodeResources, Nat.one_ne_zero]
    exact ResourceVector.le_serial_left _ _

/-- Root-local weighted price is an admissible lower bound for `allNodes`, `serial`, and `shared`. -/
def rootPriceLowerBound (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (rw : ResourceWeights) (g : Graph) : Nat :=
  rw.price (rootLocalResources s w sz g)

theorem rootPriceLowerBound_admissible_allNodes (s : Stats) (w : Weights) (sz : RowSizing)
    (rw : ResourceWeights) :
    LowerBound (fun g => rw.price (dagAllResources s w sz g)) (rootPriceLowerBound s w sz rw) :=
  fun g => ResourceWeights.price_mono_resource rw (rootLocal_le_dagAll s w sz g)

theorem rootPriceLowerBound_admissible_serial (s : Stats) (w : Weights) (sz : RowSizing)
    (rw : ResourceWeights) :
    LowerBound (fun g => rw.price (serialResources s w sz g)) (rootPriceLowerBound s w sz rw) :=
  fun g => ResourceWeights.price_mono_resource rw (rootLocal_le_serial s w sz g)

theorem rootPriceLowerBound_admissible_shared (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (rw : ResourceWeights) :
    LowerBound (fun g => rw.price (sharedResources s w sz ov g)) (rootPriceLowerBound s w sz rw) :=
  fun g => ResourceWeights.price_mono_resource rw (rootLocal_le_shared s w sz ov g)

/-- Partial-plan branch-and-bound pruning admissibility for serial completions. -/
theorem branchAndBound_serial_admissible (rw : ResourceWeights) (incumbent : Nat)
    (partialRes rest : ResourceVector) (h : incumbent < rw.price partialRes) :
    incumbent < rw.price (partialRes.serial rest) :=
  Nat.lt_of_lt_of_le h (ResourceWeights.price_le_price_serial_left rw partialRes rest)

/-- Partial-plan branch-and-bound pruning admissibility for concurrent completions. -/
theorem branchAndBound_concurrent_admissible (rw : ResourceWeights) (incumbent : Nat)
    (partialRes rest : ResourceVector) (h : incumbent < rw.price partialRes) :
    incumbent < rw.price (partialRes.concurrent rest) :=
  Nat.lt_of_lt_of_le h (ResourceWeights.price_le_price_concurrent_left rw partialRes rest)

end SummonDB.Cost
