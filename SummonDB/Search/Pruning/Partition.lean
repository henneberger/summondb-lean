import SummonDB.Search.Pruning.Laws

namespace SummonDB.DP
variable {α : Type}

def partitionBeam (c : α → Nat) (width : Option Nat) (xs : List α) :=
  (width.elim id (beam c) xs, width.elim [] (beamDropped c · xs))

private def partitionBeamImpl (c : α → Nat) (width : Option Nat) (xs : List α) :=
  match width with
  | none => (xs, [])
  | some w =>
    let ranked := rankedByCost c xs
    ((ranked.take w).map Prod.snd, (ranked.drop w).map Prod.snd)

@[csimp] private theorem partitionBeam_eq : @partitionBeam = @partitionBeamImpl := by
  funext α c width xs
  cases width <;> rfl

end SummonDB.DP
