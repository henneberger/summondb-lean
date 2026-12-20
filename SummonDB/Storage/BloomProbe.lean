import SummonDB.Storage.Summaries.Bloom
import SummonDB.Storage.Partition

namespace SummonDB.Storage
open Physical

def bloomProbe (bits : Nat) (rows : Table) (p : Pred) :
    Option {out : Table // out = rows.filter (test p)} := do
  let spec := extractPointLookup p
  guard (bits > 0 && spec.eligible)
  let page := BloomSegment.ofRows rows spec.cols 0 bits
  if h : decideBloomSegment page p = .skip then
    have sound := evalDecision_eq_filter (decideBloomSegment_sound page
      (BloomSegment.ofRows_valid rows spec.cols 0 bits) p)
    return ⟨[], by rw [h] at sound; exact sound⟩
  else
    pointProbe (.build spec.cols rows) (EquiIndex.build_matches spec.cols rows) p

end SummonDB.Storage
