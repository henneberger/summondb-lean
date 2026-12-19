import SummonDB.Rewrite.Scheduling
import SummonDB.Rules.Schedule
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.Rewrite.Acceptance
open SummonDB.DAG

/-- Identity pass for testing immediate fixed-point detection. -/
def idPass : Pass where
  name := "id"
  apply g := g
  sound _ _ := rfl

/-- Peels a single root trivial filter per round to test multi-round convergence. -/
def peelTrivial : Pass where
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

/-- Swaps operands of a root conjunction filter to test period-2 oscillation and round cancellation. -/
def swapAndPass : Pass where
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

/-- Produces an invalid dangling reference while preserving evaluation on empty input. -/
def invalidReplacement : Pass where
  name := "invalidReplacement"
  apply
    | [.values [] []] => [.tableSpool 0]
    | g => g
  sound := by
    intro db g
    split <;> rfl

-- 1. Identity and empty pass lists terminate in one confirming round (zero fuel exhausts).
#guard hepRun [] q 0 == { graph := q, rounds := 0, reason := .fuelExhausted }
#guard hepRun [] q 1 == { graph := q, rounds := 1, reason := .fixedPoint }
#guard hepRun [] q 10000 == { graph := q, rounds := 1, reason := .fixedPoint }
#guard hep [] q 10000 == q
#guard hep [idPass] q 0 == q
#guard hepRun [idPass] q 0 == { graph := q, rounds := 0, reason := .fuelExhausted }
#guard hepRun [idPass] q 10000 == { graph := q, rounds := 1, reason := .fixedPoint }
#guard hep [idPass] q 10000 == hepFuel [idPass] q 100

-- 2. Multi-round convergence: 3 changing rounds + 1 confirming round = 4 total rounds.
def baseScan : Graph := [.scan "items"]
def stacked1 : Graph := .filter (.const true) 0 :: baseScan
def stacked2 : Graph := .filter (.const true) 0 :: stacked1
def stacked3 : Graph := .filter (.const true) 0 :: stacked2

#guard valid stacked3
#guard hepRun [peelTrivial] stacked3 0 == { graph := stacked3, rounds := 0, reason := .fuelExhausted }
#guard hepRun [peelTrivial] stacked3 1 == { graph := stacked2, rounds := 1, reason := .fuelExhausted }
#guard hepRun [peelTrivial] stacked3 2 == { graph := stacked1, rounds := 2, reason := .fuelExhausted }
#guard hepRun [peelTrivial] stacked3 3 == { graph := baseScan, rounds := 3, reason := .fuelExhausted }
#guard hepRun [peelTrivial] stacked3 4 == { graph := baseScan, rounds := 4, reason := .fixedPoint }
#guard hepRun [peelTrivial] stacked3 5000 == { graph := baseScan, rounds := 4, reason := .fixedPoint }
#guard hep [peelTrivial] stacked3 5000 == baseScan
#guard hep [peelTrivial] stacked3 10 == hepFuel [peelTrivial] stacked3 10
#guard valid (hep [peelTrivial] stacked3 5000)
#guard eval db (hep [peelTrivial] stacked3 5000) == eval db stacked3

-- 3. Real optimizer schedule and Pass.group converge early and match fuelled HEP.
#guard hep schedule q 2 == pushed
#guard hep schedule q 100 == pushed
#guard hep schedule q 100 == hepFuel schedule q 100
#guard (hepRun schedule q 100).graph == pushed
#guard (hepRun schedule q 100).reason == .fixedPoint
#guard (hepRun schedule q 100).rounds < 100
#guard hepRun schedule q 100 == hepRun schedule q 1000
#guard valid (hep schedule q 100)
#guard eval db (hep schedule q 100) == eval db q
#guard hep [Pass.group "sched" schedule] q 100 == pushed
#guard (hepRun [Pass.group "sched" schedule] q 100).reason == .fixedPoint

-- 4. Shared-consumer DAG cases (fan-out / diamond) preserve semantics, validity, and converge early.
def diamond : Graph := .union true 0 1 :: q
def sharedUnion : Graph := [.filter (.gt (.col 0) (.lit 4)) 0, .union true 0 0, .scan "items"]
def sharedTrivial : Graph := [.filter (.const true) 0, .union true 0 0, .scan "items"]

#guard valid diamond
#guard valid (hep schedule diamond 100)
#guard eval db (hep schedule diamond 100) == eval db diamond
#guard hep schedule diamond 20 == hepFuel schedule diamond 20
#guard (hepRun schedule diamond 100).reason == .fixedPoint
#guard (hepRun schedule diamond 100).rounds < 100

#guard valid sharedUnion
#guard valid (hep schedule sharedUnion 100)
#guard eval db (hep schedule sharedUnion 100) == eval db sharedUnion
#guard hep schedule sharedUnion 20 == hepFuel schedule sharedUnion 20
#guard (hepRun schedule sharedUnion 100).reason == .fixedPoint
#guard (hepRun schedule sharedUnion 100).rounds < 100

#guard valid sharedTrivial
#guard hep [peelTrivial] sharedTrivial 100 == [.union true 0 0, .scan "items"]
#guard hepRun [peelTrivial] sharedTrivial 100 ==
  { graph := [.union true 0 0, .scan "items"], rounds := 2, reason := .fixedPoint }
#guard eval db (hep [peelTrivial] sharedTrivial 100) == eval db sharedTrivial

-- 5. Oscillating passes exhaust fuel without false fixed points; full-round cancellation terminates early.
def predA : Pred := .gt (.col 0) (.lit 2)
def predB : Pred := .gt (.col 0) (.lit 4)
def oscGraph : Graph := [.filter (.and predA predB) 0, .scan "items"]
def oscGraphSwapped : Graph := [.filter (.and predB predA) 0, .scan "items"]
def symGraph : Graph := [.filter (.and predA predA) 0, .scan "items"]

#guard valid oscGraph
#guard hepRun [swapAndPass] oscGraph 0 == { graph := oscGraph, rounds := 0, reason := .fuelExhausted }
#guard hepRun [swapAndPass] oscGraph 1 == { graph := oscGraphSwapped, rounds := 1, reason := .fuelExhausted }
#guard hepRun [swapAndPass] oscGraph 2 == { graph := oscGraph, rounds := 2, reason := .fuelExhausted }
#guard hepRun [swapAndPass] oscGraph 5 == { graph := oscGraphSwapped, rounds := 5, reason := .fuelExhausted }
#guard hep [swapAndPass] oscGraph 5 == hepFuel [swapAndPass] oscGraph 5
#guard valid (hep [swapAndPass] oscGraph 5)
#guard eval db (hep [swapAndPass] oscGraph 5) == eval db oscGraph

-- Two swaps in one round leave the full round identical -> immediate fixed point in 1 round.
#guard hepRun [swapAndPass, swapAndPass] oscGraph 1000 ==
  { graph := oscGraph, rounds := 1, reason := .fixedPoint }
#guard hep [swapAndPass, swapAndPass] oscGraph 1000 == oscGraph

-- Symmetric conjunction is already a fixed point of a single swap.
#guard hepRun [swapAndPass] symGraph 100 ==
  { graph := symGraph, rounds := 1, reason := .fixedPoint }

-- 6. Invalid replacements are rejected by `step`, preserving validity and terminating at fixed point.
def emptyValues : Graph := [.values [] []]
def invalidInput : Graph := [.filter (.const true) 0]

#guard valid emptyValues
#guard !valid invalidInput
#guard hepRun [invalidReplacement] emptyValues 50 ==
  { graph := emptyValues, rounds := 1, reason := .fixedPoint }
#guard valid (hep [invalidReplacement] emptyValues 50)
#guard hep [invalidReplacement] emptyValues 50 == hepFuel [invalidReplacement] emptyValues 50

-- Even on an invalid input graph, equality to fuelled HEP and evaluation soundness still hold.
#guard hep [idPass] invalidInput 10 == invalidInput
#guard hep [peelTrivial] invalidInput 10 == []
#guard hep [peelTrivial] invalidInput 10 == hepFuel [peelTrivial] invalidInput 10
#guard eval db (hep [peelTrivial] invalidInput 10) == eval db invalidInput

-- 7. Universally quantified theorem examples.
example (rs : List Pass) (g : Graph) (n : Nat) :
    hep rs g n = hepFuel rs g n :=
  hep_eq_hepFuel rs g n

example (rs : List Pass) (g : Graph) (n : Nat) (h : valid g) :
    valid (hep rs g n) :=
  hep_valid rs g n h

example (rs : List Pass) (g : Graph) (k m : Nat)
    (h : IsHepFixedPoint rs (hep rs g k)) (hkm : k ≤ m) :
    hep rs g m = hep rs g k :=
  hep_stable rs g h hkm

example (rs : List Pass) (g : Graph) (fuel m : Nat)
    (h : (hepRun rs g fuel).reason = .fixedPoint)
    (hm : (hepRun rs g fuel).rounds ≤ m) :
    hepRun rs g m = hepRun rs g fuel :=
  hepRun_fixedPoint_extra_fuel rs g fuel m h hm

example (rs : List Pass) (g : Graph) (fuel : Nat)
    (h : (hepRun rs g fuel).reason = .fuelExhausted) :
    (hepRun rs g fuel).rounds = fuel ∧
      ∀ i < fuel, ¬ IsHepFixedPoint rs (hepFuel rs g i) :=
  hepRun_fuelExhausted_spec rs g fuel h

example (rs : List Pass) (g : Graph) (fuel : Nat) (h : valid g) (db : DB) :
    eval db (hepRun rs g fuel).graph = eval db g ∧ valid (hepRun rs g fuel).graph :=
  ⟨hepRun_sound rs g fuel db, hepRun_valid rs g fuel h⟩

end SummonDB.Tests.Rewrite.Acceptance
