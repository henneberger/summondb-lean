import SummonDB.Cost.Pricing.Weights

namespace SummonDB.Physical

/-- Storage and pricing capabilities for access-path selection. -/
structure AccessCapabilities where
  prices : Cost.ResourceWeights := .execution
  rowBytes : Nat := 64
  pageBytes : Nat := 4096
  /-- Whether a verified index is available on the given column list. -/
  hasIndex : List Nat → Bool := fun _ => false

end SummonDB.Physical
