import SummonDB.Tests.PassFixture
import SummonDB.Verification.Scheduling
import SummonDB.Verification.Schedule
import SummonDB.Tests.Fixtures
import SummonDB.Tests.Rewrite.CertifiedHEP

namespace SummonDB.Tests.Rewrite.Acceptance
open SummonDB.DAG

/-- Identity pass for testing immediate fixed-point detection. -/
def idPassFixture : RootFixture where
  name := "id"
  apply g := g
  sound _ _ := rfl

def idPass := idPassFixture.pass

/-- Peels a single root trivial filter per round to test multi-round convergence. -/
def peelTrivialFixture : RootFixture where
  name := "peelTrivial"
  apply
    | .filter (.const true) 0 :: g => g
    | g => g
  sound := by
    intro db g
    cases g with
    | nil => rfl
    | cons n rest =>
      cases n with
      | filter p i =>
        cases p with
        | const b =>
          cases b with
          | true =>
            cases i with
            | zero =>
              change eval db rest = (read (tables db rest) 0).filter (test (.const true))
              symm
              exact List.filter_eq_self.mpr fun _ _ => rfl
            | succ _ => rfl
          | false => rfl
        | _ => rfl
      | _ => rfl

def peelTrivial := peelTrivialFixture.pass

/-- Swaps operands of a root conjunction filter to test period-2 oscillation and round cancellation. -/
def swapAndPassFixture : RootFixture where
  name := "swapAnd"
  apply
    | .filter (.and p q) i :: g => .filter (.and q p) i :: g
    | g => g
  sound := by
    intro db g
    cases g with
    | nil => rfl
    | cons n rest =>
      cases n with
      | filter p i =>
        cases p with
        | and a b =>
          change (read (tables db rest) i).filter (test (.and b a)) =
            (read (tables db rest) i).filter (test (.and a b))
          have htest : test (.and b a) = test (.and a b) := by
            funext r
            simp [test_and, Bool.and_comm]
          rw [htest]
        | _ => rfl
      | _ => rfl

def swapAndPass := swapAndPassFixture.pass

/-- Produces an invalid dangling reference while preserving evaluation on empty input. -/
def invalidReplacementFixture : RootFixture where
  name := "invalidReplacement"
  apply
    | [.values [] []] => [.tableSpool 0]
    | g => g
  sound := by
    intro db g
    split <;> rfl

def invalidReplacement := invalidReplacementFixture.pass

-- 1. Identity and empty pass lists terminate in one confirming round (zero fuel exhausts).
#guard hepRun [] (.single q) 0 == { graph := .single q, rounds := 0, reason := .fuelExhausted }
#guard hepRun [] (.single q) 1 == { graph := .single q, rounds := 1, reason := .fixedPoint }
#guard hepRun [] (.single q) 10000 == { graph := .single q, rounds := 1, reason := .fixedPoint }
#guard hep [] (.single q) 10000 == .single q
#guard hep [idPass] (.single q) 0 == .single q
#guard hepRun [idPass] (.single q) 0 == { graph := .single q, rounds := 0, reason := .fuelExhausted }
#guard hepRun [idPass] (.single q) 10000 == { graph := .single q, rounds := 1, reason := .fixedPoint }
#guard hep [idPass] (.single q) 10000 == hepFuel [idPass] (.single q) 100

-- 2. Multi-round convergence: 3 changing rounds + 1 confirming round = 4 total rounds.
def baseScan : Graph := [.scan "items"]
def stacked1 : Graph := .filter (.const true) 0 :: baseScan
def stacked2 : Graph := .filter (.const true) 0 :: stacked1
def stacked3 : Graph := .filter (.const true) 0 :: stacked2

#guard valid stacked3
#guard hepRun [peelTrivial] (.single stacked3) 0 == { graph := .single stacked3, rounds := 0, reason := .fuelExhausted }
#guard hepRun [peelTrivial] (.single stacked3) 1 == { graph := .single stacked2, rounds := 1, reason := .fuelExhausted }
#guard hepRun [peelTrivial] (.single stacked3) 2 == { graph := .single stacked1, rounds := 2, reason := .fuelExhausted }
#guard hepRun [peelTrivial] (.single stacked3) 3 == { graph := .single baseScan, rounds := 3, reason := .fuelExhausted }
#guard hepRun [peelTrivial] (.single stacked3) 4 == { graph := .single baseScan, rounds := 4, reason := .fixedPoint }
#guard hepRun [peelTrivial] (.single stacked3) 5000 == { graph := .single baseScan, rounds := 4, reason := .fixedPoint }
#guard hep [peelTrivial] (.single stacked3) 5000 == .single baseScan
#guard hep [peelTrivial] (.single stacked3) 10 == hepFuel [peelTrivial] (.single stacked3) 10
#guard MultiRoot.valid (hep [peelTrivial] (.single stacked3) 5000)
#guard MultiRoot.eval db (hep [peelTrivial] (.single stacked3) 5000) == [eval db stacked3]

-- 3. Real optimizer schedule and Pass.group converge early and match fuelled HEP.
private def pushedNormalized : Graph :=
  [.calc (.gt (.col 0) (.lit 3)) [double] 1, .values [] [], .scan "items"]

#guard hep schedule (.single q) 2 == .single pushedNormalized
#guard hep schedule (.single q) 100 == .single pushedNormalized
#guard hep schedule (.single q) 100 == hepFuel schedule (.single q) 100
#guard (hepRun schedule (.single q) 100).graph == .single pushedNormalized
#guard (hepRun schedule (.single q) 100).reason == .fixedPoint
#guard (hepRun schedule (.single q) 100).rounds < 100
#guard hepRun schedule (.single q) 100 == hepRun schedule (.single q) 1000
#guard MultiRoot.valid (hep schedule (.single q) 100)
#guard MultiRoot.eval db (hep schedule (.single q) 100) == [eval db q]
#guard hep [Pass.group "sched" schedule] (.single q) 100 == .single pushedNormalized
#guard (hepRun [Pass.group "sched" schedule] (.single q) 100).reason == .fixedPoint

-- 4. Shared-consumer DAG cases (fan-out / diamond) preserve semantics, validity, and converge early.
def diamond : Graph := .union true 0 1 :: q
def sharedUnion : Graph := [.filter (.gt (.col 0) (.lit 4)) 0, .union true 0 0, .scan "items"]
def sharedTrivial : Graph := [.filter (.const true) 0, .union true 0 0, .scan "items"]

#guard valid diamond
#guard MultiRoot.valid (hep schedule (.single diamond) 100)
#guard MultiRoot.eval db (hep schedule (.single diamond) 100) == [eval db diamond]
#guard hep schedule (.single diamond) 20 == hepFuel schedule (.single diamond) 20
#guard (hepRun schedule (.single diamond) 100).reason == .fixedPoint
#guard (hepRun schedule (.single diamond) 100).rounds < 100

#guard valid sharedUnion
#guard MultiRoot.valid (hep schedule (.single sharedUnion) 100)
#guard MultiRoot.eval db (hep schedule (.single sharedUnion) 100) == [eval db sharedUnion]
#guard hep schedule (.single sharedUnion) 20 == hepFuel schedule (.single sharedUnion) 20
#guard (hepRun schedule (.single sharedUnion) 100).reason == .fixedPoint
#guard (hepRun schedule (.single sharedUnion) 100).rounds < 100

#guard valid sharedTrivial
#guard hep [peelTrivial] (.single sharedTrivial) 100 == .single [.union true 0 0, .scan "items"]
#guard hepRun [peelTrivial] (.single sharedTrivial) 100 ==
  { graph := .single [.union true 0 0, .scan "items"], rounds := 2, reason := .fixedPoint }
#guard MultiRoot.eval db (hep [peelTrivial] (.single sharedTrivial) 100) == [eval db sharedTrivial]

-- 5. Oscillating passes exhaust fuel without false fixed points; full-round cancellation terminates early.
def predA : Pred := .gt (.col 0) (.lit 2)
def predB : Pred := .gt (.col 0) (.lit 4)
def oscGraph : Graph := [.filter (.and predA predB) 0, .scan "items"]
def oscGraphSwapped : Graph := [.filter (.and predB predA) 0, .scan "items"]
def symGraph : Graph := [.filter (.and predA predA) 0, .scan "items"]

#guard valid oscGraph
#guard hepRun [swapAndPass] (.single oscGraph) 0 == { graph := .single oscGraph, rounds := 0, reason := .fuelExhausted }
#guard hepRun [swapAndPass] (.single oscGraph) 1 == { graph := .single oscGraphSwapped, rounds := 1, reason := .fuelExhausted }
#guard hepRun [swapAndPass] (.single oscGraph) 2 == { graph := .single oscGraph, rounds := 2, reason := .fuelExhausted }
#guard hepRun [swapAndPass] (.single oscGraph) 5 == { graph := .single oscGraphSwapped, rounds := 5, reason := .fuelExhausted }
#guard hep [swapAndPass] (.single oscGraph) 5 == hepFuel [swapAndPass] (.single oscGraph) 5
#guard MultiRoot.valid (hep [swapAndPass] (.single oscGraph) 5)
#guard MultiRoot.eval db (hep [swapAndPass] (.single oscGraph) 5) == [eval db oscGraph]

-- Two swaps in one round leave the full round identical -> immediate fixed point in 1 round.
#guard hepRun [swapAndPass, swapAndPass] (.single oscGraph) 1000 ==
  { graph := .single oscGraph, rounds := 1, reason := .fixedPoint }
#guard hep [swapAndPass, swapAndPass] (.single oscGraph) 1000 == .single oscGraph

-- Symmetric conjunction is already a fixed point of a single swap.
#guard hepRun [swapAndPass] (.single symGraph) 100 ==
  { graph := .single symGraph, rounds := 1, reason := .fixedPoint }

-- 6. Invalid replacements are rejected by `step`, preserving validity and terminating at fixed point.
def emptyValues : Graph := [.values [] []]
def invalidInput : Graph := [.filter (.const true) 0]

#guard valid emptyValues
#guard !valid invalidInput
#guard hepRun [invalidReplacement] (.single emptyValues) 50 ==
  { graph := .single emptyValues, rounds := 1, reason := .fixedPoint }
#guard MultiRoot.valid (hep [invalidReplacement] (.single emptyValues) 50)
#guard hep [invalidReplacement] (.single emptyValues) 50 == hepFuel [invalidReplacement] (.single emptyValues) 50

-- Even on an invalid input graph, equality to fuelled HEP and evaluation soundness still hold.
#guard hep [idPass] (.single invalidInput) 10 == .single invalidInput
#guard hep [peelTrivial] (.single invalidInput) 10 == .single invalidInput
#guard hep [peelTrivial] (.single invalidInput) 10 == hepFuel [peelTrivial] (.single invalidInput) 10
#guard MultiRoot.eval db (hep [peelTrivial] (.single invalidInput) 10) == [eval db invalidInput]

-- 7. Universally quantified theorem examples.
example (rs : List Pass) (g : MultiRoot) (n : Nat) :
    hep rs g n = hepFuel rs g n :=
  hep_eq_hepFuel rs g n

example (rs : List Pass) (g : MultiRoot) (n : Nat) (h : MultiRoot.valid g) :
    MultiRoot.valid (hep rs g n) :=
  hep_valid rs g n h

example (rs : List Pass) (g : MultiRoot) (k m : Nat)
    (h : IsHepFixedPoint rs (hep rs g k)) (hkm : k ≤ m) :
    hep rs g m = hep rs g k :=
  hep_stable rs g h hkm

example (rs : List Pass) (g : MultiRoot) (fuel m : Nat)
    (h : (hepRun rs g fuel).reason = .fixedPoint)
    (hm : (hepRun rs g fuel).rounds ≤ m) :
    hepRun rs g m = hepRun rs g fuel :=
  hepRun_fixedPoint_extra_fuel rs g fuel m h hm

example (rs : List Pass) (g : MultiRoot) (fuel : Nat)
    (h : (hepRun rs g fuel).reason = .fuelExhausted) :
    (hepRun rs g fuel).rounds = fuel ∧
      ∀ i < fuel, ¬ IsHepFixedPoint rs (hepFuel rs g i) :=
  hepRun_fuelExhausted_spec rs g fuel h

example (rs : List Pass) (g : MultiRoot) (fuel : Nat) (h : MultiRoot.valid g) (db : DB) :
    MultiRoot.eval db (hepRun rs g fuel).graph = MultiRoot.eval db g ∧ MultiRoot.valid (hepRun rs g fuel).graph :=
  ⟨hepRun_sound rs g fuel db, hepRun_valid rs g fuel h⟩

end SummonDB.Tests.Rewrite.Acceptance
