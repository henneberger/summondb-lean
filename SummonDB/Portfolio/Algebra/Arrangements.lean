/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Arrangements.lean. -/
namespace SummonDB.Portfolio.Algebra.Materialize.ArrangementPlan

structure Choice where
  reused : Nat
  residentBytes : Nat
  newBytes : Nat
  deltaCost : Float
  linearCost : Float
  deriving Repr

def Choice.compact (c : Choice) : Bool := c.deltaCost <= c.linearCost

/-- Each input supplies bytes, updates per second and an optional existing
arrangement with its size, maintenance cost and lookup cost. -/
def estimate (newMaintenance newLookup price : Float)
    (inputs : List (Nat × Float × Option (Nat × Float × Float))) : Choice := Id.run do
  let n := inputs.length
  let mut reused := 0
  let mut resident := 0
  let mut fresh := 0
  let mut work := 0.0
  let mut writes := 0.0
  let mut probes := 0.0
  let mut selfProbes := 0.0
  let mut intermediate := 0.0
  for (bytes,rate,shared) in inputs do
    writes := writes + rate
    intermediate := intermediate + bytes.toFloat
    if let some (size,maintenance,lookup) := shared then
      reused := reused + 1
      resident := resident + size
      work := work + rate * maintenance
      probes := probes + lookup
      selfProbes := selfProbes + rate * lookup
    else
      fresh := fresh + bytes
      work := work + rate * newMaintenance
      probes := probes + newLookup
      selfProbes := selfProbes + rate * newLookup
  let extra := fresh.toFloat * price
  let deltaCost := extra + work + (writes * probes - selfProbes)
  let linearCost := intermediate * (n-2).toFloat / (max 1 n).toFloat * price +
    writes * (n-1).toFloat * (newMaintenance + newLookup)
  return { reused, residentBytes := resident, newBytes := fresh, deltaCost, linearCost }

end SummonDB.Portfolio.Algebra.Materialize.ArrangementPlan

namespace SummonDB.Portfolio.Algebra.Arrangements
export Materialize.ArrangementPlan (Choice estimate)
end SummonDB.Portfolio.Algebra.Arrangements
