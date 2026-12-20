import SummonDB.Search.Certificate
import SummonDB.Search.Exploration.Budget
import SummonDB.Search.Pruning.Dominance
import SummonDB.Optimizer
import SummonDB.Tests.Search.Alternatives
import SummonDB.Tests.Search.Budget
import SummonDB.Verification.Report
import SummonDB.Verification.Exhaustive
import SummonDB.Tests.Fixtures
import SummonDB.Tests.CostFixtures

namespace SummonDB.Tests.Search.Acceptance

open SummonDB.DP
open SummonDB.DAG

/-! ### 1. Preserved signatures and single-engine equivalence -/

example (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Option Nat) :
    (DAG.search c g rs w).plan = DAG.optimize c g rs w :=
  DAG.search_plan_eq_solve c g rs w none

example (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Nat)
    (hfit : DP.ExactFrontierFits w (rs.map MultiRoot.step) [g]) :
    c (DAG.optimize c g rs (some w)) = c (DAG.optimize c g rs none) :=
  DAG.search_fits_eq_exact_cost c g rs w hfit

example (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Option Nat) (db : DB) :
    MultiRoot.eval db (DAG.search c g rs w).plan = MultiRoot.eval db g :=
  DAG.search_sound c g rs w none db

/-! ### 2. Temporarily more expensive path that wins later -/

private def detourCost : Nat → Nat
  | 0 => 10
  | 1 => 20
  | 2 => 1
  | _ => 100

private def detourP1 : Nat → Nat
  | 0 => 1
  | n => n

private def detourP2 : Nat → Nat
  | 1 => 2
  | n => n

private def detourPasses : List (Nat → Nat) := [detourP1, detourP2]

-- Beam width 1 prunes the temporarily costlier state `1` (cost 20) and misses the optimum `2` (cost 1).
#guard (DP.run detourCost detourPasses 0 (some 1)).plan == 0
#guard (DP.run detourCost detourPasses 0 (some 1)).cost == 10
#guard (DP.run detourCost detourPasses 0 (some 1)).certificate.complete == false
#guard (DP.run detourCost detourPasses 0 (some 1)).certificate.totalDropped == 1
#guard (DP.run detourCost detourPasses 0 (some 1)).certificate.lowerBound == none
#guard (DP.run detourCost detourPasses 0 (some 1)).relativeGap == .unknown

-- Beam width 2 drops `1` at step 2 (deduplicated frontier `{0, 1, 2}` has size 3), so it finds
-- cost 1 (`2`) while honestly reporting `complete = false` (`totalDropped = 1`, `unknown` gap).
#guard (DP.run detourCost detourPasses 0 (some 2)).plan == 2
#guard (DP.run detourCost detourPasses 0 (some 2)).cost == 1
#guard (DP.run detourCost detourPasses 0 (some 2)).certificate.complete == false
#guard (DP.run detourCost detourPasses 0 (some 2)).certificate.maxPreTrimFrontier == 3
#guard (DP.run detourCost detourPasses 0 (some 2)).certificate.totalDropped == 1
#guard (DP.run detourCost detourPasses 0 (some 2)).relativeGap == .unknown

-- Beam width 3 fits the peak frontier (size 3), certifies completeness, and matches exact DP.
#guard (DP.run detourCost detourPasses 0 (some 3)).plan == 2
#guard (DP.run detourCost detourPasses 0 (some 3)).cost == 1
#guard (DP.run detourCost detourPasses 0 (some 3)).certificate.complete == true
#guard (DP.run detourCost detourPasses 0 (some 3)).certificate.maxPreTrimFrontier == 3
#guard (DP.run detourCost detourPasses 0 (some 3)).certificate.totalDropped == 0
#guard (DP.run detourCost detourPasses 0 (some 3)).certificate.lowerBound == some 1
#guard (DP.run detourCost detourPasses 0 (some 3)).absGap == some 0
#guard (DP.run detourCost detourPasses 0 (some 3)).relativeGap == .exact
#guard (DP.run detourCost detourPasses 0 (some 3)).cost == (DP.run detourCost detourPasses 0 none).cost

-- Admissible lower bound on the detour problem: every state has cost ≥ 1.
private def detourLB : List (Nat → Nat) → Nat → Nat := fun _ _ => 1

private theorem detourLB_admissible : AdmissibleBound detourCost detourLB := by
  intro _ _ y _
  cases y with
  | zero => simp [detourLB, detourCost]
  | succ y =>
    cases y with
    | zero => simp [detourLB, detourCost]
    | succ y =>
      cases y with
      | zero => simp [detourLB, detourCost]
      | succ _ => simp [detourLB, detourCost]

#guard (DP.run detourCost detourPasses 0 (some 1) (some detourLB)).certificate.complete == false
#guard (DP.run detourCost detourPasses 0 (some 1) (some detourLB)).certificate.lowerBound == some 1
#guard (DP.run detourCost detourPasses 0 (some 1) (some detourLB)).absGap == some 9
#guard (DP.run detourCost detourPasses 0 (some 1) (some detourLB)).relativeGap == .bounded 9 1

example {lo : Nat}
    (hlo : (DP.run detourCost detourPasses 0 (some 1) (some detourLB)).certificate.lowerBound = some lo) :
    ∀ y, Path detourPasses 0 y → lo ≤ detourCost y :=
  DP.runPrefix_lowerBound_sound detourCost detourPasses 0 (some 1) detourPasses.length (some detourLB)
    (fun _ h => by cases h; exact detourLB_admissible) hlo

/-! ### 3. Adversarial non-monotonicity across unrelated beam widths (w = 1 vs w = 2 vs w = 3) -/

private def nonMonoCost : Nat → Nat
  | 0 => 100
  | 1 => 50
  | 2 => 40
  | 3 => 30
  | 4 => 0
  | _ => 100

private def nm1 : Nat → Nat | 0 => 1 | n => n
private def nm2 : Nat → Nat | 0 => 2 | n => n
private def nm3 : Nat → Nat | 2 => 3 | n => n
private def nm4 : Nat → Nat | 1 => 4 | n => n
private def nonMonoPasses : List (Nat → Nat) := [nm1, nm2, nm3, nm4]

-- Width 1 keeps `1` and reaches cost 0; width 2 evicts `1` in step 3 and finishes at cost 30;
-- width 5 fits the full peak frontier `{0,1,2,3,4}` and certifies global optimum 0.
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 1)).cost == 0
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 2)).cost == 30
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 2)).certificate.complete == false
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 3)).cost == 0
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 3)).certificate.complete == false
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 5)).cost == 0
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 5)).certificate.complete == true
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 5)).certificate.maxPreTrimFrontier == 5
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 5)).relativeGap == .exact

-- Zero-optimum gap behavior:
-- Exact zero optimum (`0 / 0`) reports `.exact`;
-- Incomplete run with admissible lower bound `0` and positive incumbent `30` reports `.unbounded`.
private def zeroLB : List (Nat → Nat) → Nat → Nat := fun _ _ => 0

#guard (DP.run nonMonoCost nonMonoPasses 0 (some 5) (some zeroLB)).relativeGap == .exact
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 2) (some zeroLB)).certificate.lowerBound == some 0
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 2) (some zeroLB)).absGap == some 30
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 2) (some zeroLB)).relativeGap == .unbounded
#guard (DP.run nonMonoCost nonMonoPasses 0 (some 2) none).relativeGap == .unknown

-- Concrete counterexample: wider beam (width 2) strictly worsens cost vs width 1 (`0 < 30`).
#guard nonMonoCost (DP.solve nonMonoCost nonMonoPasses 0 (some 1)) <
  nonMonoCost (DP.solve nonMonoCost nonMonoPasses 0 (some 2))

-- Meanwhile, resumed prefixes of the SAME search width are always provably monotone.
example {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (w : Option Nat) :
    nonMonoCost (DP.solve nonMonoCost (nonMonoPasses.take k₂) 0 w) ≤
      nonMonoCost (DP.solve nonMonoCost (nonMonoPasses.take k₁) 0 w) :=
  DP.solve_prefix_mono nonMonoCost nonMonoPasses 0 w hk

/-! ### 4. Ties, zero budget, and resumed prefixes -/

-- Ties: states `1` and `2` both achieve optimal cost 5.
private def tieCost : Nat → Nat
  | 0 => 10
  | 1 => 5
  | 2 => 5
  | _ => 20

private def tiePasses : List (Nat → Nat) :=
  [fun n => if n = 0 then 1 else n, fun n => if n = 0 then 2 else n]

#guard (DP.run tieCost tiePasses 0 (some 3)).certificate.complete == true
#guard (DP.run tieCost tiePasses 0 (some 3)).cost == (DP.run tieCost tiePasses 0 none).cost
#guard (DP.run tieCost tiePasses 0 (some 3)).cost == 5

-- Zero budget (`width = some 0`):
#guard (DP.run detourCost detourPasses 0 (some 0)).plan == 0
#guard (DP.run detourCost detourPasses 0 (some 0)).certificate.complete == false
#guard (DP.run detourCost detourPasses 0 (some 0)).certificate.totalDropped == 2
#guard (DP.run detourCost detourPasses 0 (some 0)).relativeGap == .unknown
#guard (DP.run detourCost ([] : List (Nat → Nat)) 0 (some 0)).plan == 0
#guard (DP.run detourCost ([] : List (Nat → Nat)) 0 (some 0)).certificate.complete == true
#guard (DP.run detourCost ([] : List (Nat → Nat)) 0 (some 0)).relativeGap == .exact

-- Resumed prefixes on the same search: monotonically non-increasing incumbent cost.
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 2) 0).cost == 100
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 2) 1).cost == 50
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 2) 2).cost == 40
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 2) 3).cost == 30
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 2) 4).cost == 30
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 5) 2).certificate.stepsExecuted == 2
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 5) 2).certificate.stepsRemaining == 2
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 5) 2).certificate.complete == false
#guard (DP.runPrefix nonMonoCost nonMonoPasses 0 (some 5) 4).certificate.complete == true

/-! ### 5. Duplicate states & memo hit measurements on DAG passes -/

private def sStats : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
private def dagScore : MultiRoot → Nat := DAG.cost sStats {} ∘ MultiRoot.graph

-- Repeated idempotent pass: 24 applications produce only 2 distinct states and 46/47 memo hits.
private def repeatedPush : List Pass := List.replicate 24 pushDown
private def repeatedRun := DAG.search dagScore (.single q) repeatedPush (some 2)
private def repeatedSmall : List Pass := List.replicate 6 pushDown

#guard repeatedRun.certificate.complete == true
#guard repeatedRun.certificate.maxPreTrimFrontier == 2
#guard repeatedRun.certificate.finalFrontier == 2
#guard repeatedRun.certificate.totalGenerated == 47
#guard repeatedRun.certificate.totalMemoHits == 46
#guard repeatedRun.certificate.totalDropped == 0
#guard repeatedRun.cost == dagScore (DAG.optimize dagScore (.single q) repeatedPush none)
#guard repeatedRun.plan == .single pushed
#guard (DAG.search dagScore (.single q) repeatedSmall (some 2)).cost ==
  dagScore (DAG.perfect dagScore repeatedSmall (.single q))

/-! ### 6. Shared producer defeating local minima and small legal DAG suite vs exhaustive oracle -/

private def diamond : Graph := .union true 0 1 :: q
private def duplicate : Graph := [.union true 0 1, .scan "items", .scan "items"]
private def both : Graph := [.filter (.gt (.col 0) (.lit 4)) 0, .union true 0 0, .scan "items"]
private def shared : Graph := [.union true 0 0, .scan "items"]
private def selective : Pred := .gt (.col 0) (.lit 4)
private def expensive : Pred := .gt double (.lit 0)
private def chain : Graph := [.filter selective 0, .filter expensive 0, .scan "items"]
private def selectCost :=
  DAG.cost { sStats with selectivity := fun p => if p = selective then 1000 else 9000 } {}
private def windowed : Graph := .window { functions := [.rowNumber] } 0 :: q
private def joined : Graph := [.join .inner (.eq (.col 0) (.col 1)) 0 1, .scan "a", .scan "b"]
private def emptyVals : Graph := [.values [] []]

-- Shared producer (`diamond`): local pushdown hurts shared cost (910 → 1150); search keeps `diamond`.
private def diamondExact := DAG.search dagScore (.single diamond) schedule none
private def diamondFit :=
  DAG.search dagScore (.single diamond) schedule (some diamondExact.certificate.maxPreTrimFrontier)

#guard valid diamond
#guard diamondExact.plan == .single diamond
#guard diamondExact.cost == 910
#guard diamondExact.certificate.complete == true
#guard diamondFit.certificate.complete == true
#guard diamondFit.cost == diamondExact.cost
#guard diamondFit.cost == dagScore (DAG.perfect dagScore schedule (.single diamond))
#guard eval db diamondFit.plan.first == eval db diamond

-- Small legal DAG suite checked against exhaustive enumeration (`DAG.perfect`),
-- verifying exact cost, semantic preservation, validity, and bounded = exact at measured peak width.
private def checkSmallDAG (c : MultiRoot → Nat) (rs : List Pass) (g : Graph) : Bool :=
  let g := MultiRoot.single g
  let exact := DAG.search c g rs none
  let peak := exact.certificate.maxPreTrimFrontier
  let bounded := DAG.search c g rs (some peak)
  let oracle := DAG.perfect c rs g
  exact.certificate.complete &&
  bounded.certificate.complete &&
  bounded.certificate.totalDropped == 0 &&
  bounded.relativeGap == .exact &&
  exact.cost == c oracle &&
  bounded.cost == c oracle &&
  exact.plan == DAG.optimize c g rs none &&
  bounded.plan == DAG.optimize c g rs (some peak) &&
  exact.frontier.length == exact.certificate.finalFrontier &&
  bounded.frontier.length == bounded.certificate.finalFrontier &&
  (MultiRoot.eval db exact.plan == MultiRoot.eval db g) &&
  (MultiRoot.eval db bounded.plan == MultiRoot.eval db g) &&
  (!MultiRoot.valid g || (MultiRoot.valid exact.plan && MultiRoot.valid bounded.plan))

#guard checkSmallDAG dagScore schedule q
#guard checkSmallDAG dagScore schedule diamond
#guard checkSmallDAG dagScore schedule duplicate
#guard checkSmallDAG dagScore schedule both
#guard checkSmallDAG dagScore schedule shared
#guard checkSmallDAG (selectCost ∘ MultiRoot.graph) schedule chain
#guard checkSmallDAG dagScore schedule windowed
#guard checkSmallDAG dagScore schedule joined
#guard checkSmallDAG dagScore schedule emptyVals
#guard checkSmallDAG (costAt 9000 ∘ MultiRoot.graph) schedule q
#guard checkSmallDAG dagScore (perNode (.single q)) q

-- Verify width strictly below peak frontier is flagged incomplete (not falsely certified exact)
-- whenever peak > 1.
#guard (DAG.search dagScore (.single q) schedule none).certificate.maxPreTrimFrontier ≥ 2
#guard (DAG.search dagScore (.single q) schedule (some 1)).certificate.complete == false
#guard (DAG.search dagScore (.single q) schedule (some 1)).certificate.totalDropped > 0
#guard (DAG.search dagScore (.single q) schedule (some 1)).relativeGap == .unknown

/-! ### 7. Multi-root repeated roots & shared diamond with finite-choice `DP.choose` + resumable budget -/

private def repeatedRootsDiamond : MultiRoot :=
  ⟨.union true 0 1 :: q, [0, 1, 0]⟩

private def multiRootChoices : List (MultiRoot → List MultiRoot) :=
  schedule.map fun p m => [m.step p]

private def mrExact := DP.choose dagScore multiRootChoices repeatedRootsDiamond none
private def mrW1 := DP.choose dagScore multiRootChoices repeatedRootsDiamond (some 1)
private def mrFit :=
  DP.choose dagScore multiRootChoices repeatedRootsDiamond (some mrExact.certificate.maxPreTrimFrontier)
private def mrResumed :=
  (DP.resumeChoose dagScore (some mrExact.certificate.maxPreTrimFrontier) none
      (multiRootChoices.length - 2)
    (DP.resumeChoose dagScore (some mrExact.certificate.maxPreTrimFrontier) none 2
      (DP.startChoose multiRootChoices repeatedRootsDiamond none))).finish
    dagScore repeatedRootsDiamond (some mrExact.certificate.maxPreTrimFrontier)

-- Repeated roots `[0, 1, 0]` and shared diamond preserve root multiplicity and semantics,
-- and resumed search matches uninterrupted bounded & exact search.
#guard mrExact.certificate.complete == true
#guard mrFit.certificate.complete == true
#guard mrFit.cost == mrExact.cost
#guard mrFit.plan.roots == [0, 1, 0]
#guard MultiRoot.eval db mrFit.plan == MultiRoot.eval db repeatedRootsDiamond
#guard MultiRoot.eval db mrW1.plan == MultiRoot.eval db repeatedRootsDiamond
#guard mrResumed.plan == mrFit.plan
#guard mrResumed.cost == mrFit.cost
#guard mrResumed.certificate == mrFit.certificate
#guard mrExact.cost == dagScore (DAG.perfect dagScore schedule repeatedRootsDiamond)
#guard mrExact.certificate.totalScoreCalls == 1 + mrExact.frontier.length
#guard mrFit.certificate.totalScoreCalls ≥ mrExact.certificate.totalScoreCalls

/-! ### 8. Safe dominance, branch-and-bound pruning (`choosePruned`), and policy-aware key control -/

-- Dominance pruning on a frontier with a sound dominance predicate.
private def domTest := dominancePrune (fun a b : Nat => decide (a ≤ b)) [10, 20, 5, 15, 3]
#guard domTest.1 == [10, 5, 3]
#guard domTest.2 == [20, 15]
#guard domTest.1.length + domTest.2.length == 5

-- High initial price (10) -> detour (20 -> 1) alongside dominated dead-end (30 -> 40).
-- Admissible suffix lower bound prunes state 4 (lb = 30 ≥ incumbent 10) while keeping detour state 1 (lb = 1 < 10)!
private def bnbCost : Nat → Nat
  | 0 => 10
  | 1 => 20
  | 2 => 1
  | 4 => 30
  | 5 => 40
  | _ => 100

private def bnbChoices : List (Nat → List Nat) :=
  [fun n => if n == 0 then [1, 4, 0] else [],
   fun n => if n == 1 then [2] else if n == 4 then [5] else []]

private theorem bnbCost_ge_one (y : Nat) : 1 ≤ bnbCost y := by
  match y with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [bnbCost]

private def foldMinCost (c : Nat → Nat) (xs : List Nat) (init : Nat) : Nat :=
  xs.foldl (fun acc u => min acc (c u)) init

private theorem foldMinCost_le_init (c : Nat → Nat) (xs : List Nat) (init : Nat) :
    foldMinCost c xs init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a tl ih =>
    simp only [foldMinCost, List.foldl_cons] at ih ⊢
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

private theorem foldMinCost_le_of_mem (c : Nat → Nat) (xs : List Nat) (init : Nat)
    {u : Nat} (hu : u ∈ xs) : foldMinCost c xs init ≤ c u := by
  induction xs generalizing init with
  | nil => cases hu
  | cons a tl ih =>
    simp only [foldMinCost, List.foldl_cons] at ih ⊢
    rcases List.mem_cons.mp hu with rfl | htl
    · exact Nat.le_trans (foldMinCost_le_init c tl _) (Nat.min_le_right _ _)
    · exact ih _ htl

private def bnbLB : ChoiceBound Nat
  | [], s => bnbCost s
  | [g], s => foldMinCost bnbCost (g s) (bnbCost s)
  | _ :: _ :: _, _ => 1

private theorem bnbLB_admissible : AdmissibleChoiceBound bnbCost bnbLB := by
  intro fs s y hp
  cases fs with
  | nil =>
    change y = s at hp
    subst y
    exact le_rfl
  | cons g rest =>
    cases rest with
    | nil =>
      rcases hp with skip | ⟨z, hz, path⟩
      · change y = s at skip
        subst y
        exact foldMinCost_le_init bnbCost (g s) (bnbCost s)
      · change y = z at path
        subst y
        exact foldMinCost_le_of_mem bnbCost (g s) (bnbCost s) hz
    | cons _ _ =>
      exact bnbCost_ge_one y

-- `choosePruned` prunes dead-end state 4 (lb = 30 ≥ incumbent 10) while keeping detour state 1 (lb = 1 < 10),
-- reaching the global optimum 1 (state 2) with `complete = true` and `totalDropped > 0`!
private def bnbPruned0 := choosePruned bnbCost bnbChoices 0 none 0 (some bnbLB)
private def bnbPruned1 := choosePruned bnbCost bnbChoices 0 none 1 (some bnbLB)
private def bnbPruned2 := choosePruned bnbCost bnbChoices 0 none 2 (some bnbLB)
private def bnbExact := choose bnbCost bnbChoices 0 none

#guard bnbPruned0.plan == 0
#guard bnbPruned0.cost == 10
#guard bnbPruned0.certificate.complete == false
#guard bnbPruned0.certificate.pendingBranches == 1
#guard bnbPruned0.certificate.lowerBound == some 1
#guard bnbPruned1.plan == 0
#guard bnbPruned1.cost == 10
#guard bnbPruned1.certificate.complete == false
#guard bnbPruned1.certificate.totalDropped == 2
#guard bnbPruned1.certificate.totalMemoHits == 1
#guard bnbPruned1.certificate.pendingBranches == 1
#guard bnbPruned1.certificate.lowerBound == some 1
#guard bnbPruned2.plan == 2
#guard bnbPruned2.cost == 1
#guard bnbPruned2.cost == bnbExact.cost
#guard bnbPruned2.certificate.complete == true
#guard bnbPruned2.certificate.totalDropped >= 1
#guard bnbPruned2.certificate.lowerBound == some 1
#guard bnbPruned2.relativeGap == .exact

example : ∀ y, Reaches bnbChoices 0 y → bnbPruned2.cost ≤ bnbCost y :=
  (choosePruned_exact_optimal bnbCost bnbChoices 0 2 le_rfl (some bnbLB)
    (fun _ h => by cases h; exact bnbLB_admissible)).2

example : Reaches bnbChoices 0 bnbPruned1.plan :=
  choosePruned_mem bnbCost bnbChoices 0 none 1 (some bnbLB)

-- Negative control: a policy-blind key conflates two states with the same plan and different policies/prices,
-- whereas `MemoKey.ofPair` preserves both future choices and price.
private structure PlanPolicyState where
  planId : Nat
  useHash : Bool
  deriving DecidableEq, Repr

private def ppPrice (s : PlanPolicyState) : Nat := if s.useHash then 20 else 100
private def ppBlindKey (s : PlanPolicyState) : Nat := s.planId
private def ppKey : MemoKey PlanPolicyState (Nat × Bool) :=
  MemoKey.ofPair PlanPolicyState.planId PlanPolicyState.useHash (by
    intro x y h1 h2; cases x; cases y; cases h1; cases h2; rfl)

-- Blind key collides on distinct policies with different prices:
#guard ppBlindKey ⟨7, false⟩ == ppBlindKey ⟨7, true⟩
#guard ppPrice ⟨7, false⟩ != ppPrice ⟨7, true⟩
-- Policy-aware `MemoKey.ofPair` distinguishes them:
#guard ppKey.key ⟨7, false⟩ != ppKey.key ⟨7, true⟩

/-! ### 9. Product `Optimizer.optimize` fixtures: distinct physical policies, diamond, repeated/empty roots, NULLs/duplicates, disabled control, rejected case -/

private def joinSources : Schemas := fun
  | "a" => some [.number]
  | "b" => some [.number]
  | "items" => some [.number]
  | _ => none

private def joinStats : Stats := {
  rows := fun
    | "a" => 100
    | "b" => 100
    | "items" => 100
    | _ => 100
  selectivity := fun _ => 1000
}

private def searchOpt : Optimizer := {
  stats := joinStats
  weights := {}
  prices := .legacy
  sizing := {}
  registry := DAG.standardRegistry
}

-- Database with NULLs and duplicates for ordered output equality checks.
private def nullDupDB : DB := fun
  | "a" => [[1], [.null], [2], [2]]
  | "b" => [[2], [.null], [1], [2]]
  | "items" => [[1], [.null], [4], [4], [5]]
  | _ => []

private def joinMR : MultiRoot :=
  .single [.join .inner (.eq (.col 0) (.col 1)) 0 1, .scan "a", .scan "b"]

private def joinReqExact : OptimizationRequest :=
  { plan := joinMR, sources := joinSources, strategy := .exact, physicalDepth := some 1 }

private def joinReqBounded0 : OptimizationRequest :=
  { plan := joinMR, sources := joinSources, strategy := .bounded 0, physicalDepth := some 1 }

private def joinReqBounded1 : OptimizationRequest :=
  { plan := joinMR, sources := joinSources, strategy := .bounded 1, physicalDepth := some 1 }

private def joinReqBounded2 : OptimizationRequest :=
  { plan := joinMR, sources := joinSources, strategy := .bounded 2, physicalDepth := some 1 }

private def joinReqDisabledPhys : OptimizationRequest :=
  { plan := joinMR, sources := joinSources, strategy := .exact, physicalDepth := some 0 }

-- Distinct physical policies for one DAG via `Optimizer.optimize`:
-- Exact search discovers the hash-join policy (`hashJoins = [(0, 1)]`), strictly cheaper than default nested loop!
#guard match searchOpt.optimize joinReqExact with
  | none => false
  | some r =>
    r.certificate.complete &&
    r.policy.hashJoins == [(0, 1)] &&
    r.cost < searchOpt.objective joinMR default &&
    r.plan.validate joinSources == joinMR.validate joinSources &&
    MultiRoot.eval nullDupDB r.plan == MultiRoot.eval nullDupDB joinMR &&
    (r.execute nullDupDB == MultiRoot.eval nullDupDB joinMR)

-- Disabled physical search control (`physicalDepth := some 0`) retains default nested-loop policy at higher cost:
#guard match searchOpt.optimize joinReqDisabledPhys, searchOpt.optimize joinReqExact with
  | some rDis, some rEx =>
    rDis.policy == default &&
    rEx.policy != default &&
    rEx.cost < rDis.cost &&
    rDis.certificate.complete
  | _, _ => false

-- Zero-width bounded search (`strategy := .bounded 0`) returns input with default policy and incomplete certificate:
#guard match searchOpt.optimize joinReqBounded0 with
  | none => false
  | some r =>
    r.policy == default &&
    r.cost == searchOpt.objective joinMR default &&
    !r.certificate.complete &&
    r.certificate.lowerBound == none &&
    MultiRoot.eval nullDupDB r.plan == MultiRoot.eval nullDupDB joinMR

-- Bounded width 1 vs width 2 vs exact on the same join DAG:
#guard match searchOpt.optimize joinReqBounded1, searchOpt.optimize joinReqBounded2, searchOpt.optimize joinReqExact with
  | some r1, some r2, some rEx =>
    rEx.cost <= r2.cost &&
    rEx.cost <= r1.cost &&
    r1.cost <= searchOpt.objective joinMR default &&
    r2.cost <= searchOpt.objective joinMR default &&
    MultiRoot.eval nullDupDB r1.plan == MultiRoot.eval nullDupDB joinMR &&
    MultiRoot.eval nullDupDB r2.plan == MultiRoot.eval nullDupDB joinMR
  | _, _, _ => false

-- Shared diamond with repeated roots `[0, 1, 0]` through `Optimizer.optimize` (with NULLs and duplicates):
private def diamondReqExact : OptimizationRequest :=
  { plan := repeatedRootsDiamond, sources := joinSources, strategy := .exact }

private def diamondReqBounded1 : OptimizationRequest :=
  { plan := repeatedRootsDiamond, sources := joinSources, strategy := .bounded 1 }

#guard match searchOpt.optimize diamondReqExact, searchOpt.optimize diamondReqBounded1 with
  | some rEx, some rB1 =>
    rEx.certificate.complete &&
    rEx.plan.roots == [0, 1, 0] &&
    rB1.plan.roots == [0, 1, 0] &&
    rEx.cost <= rB1.cost &&
    rEx.plan.validate joinSources == repeatedRootsDiamond.validate joinSources &&
    MultiRoot.eval nullDupDB rEx.plan == MultiRoot.eval nullDupDB repeatedRootsDiamond &&
    MultiRoot.eval nullDupDB rB1.plan == MultiRoot.eval nullDupDB repeatedRootsDiamond
  | _, _ => false

-- Empty roots (`roots := []`) through `Optimizer.optimize`:
private def emptyRootsMR : MultiRoot := ⟨[.scan "items"], []⟩
private def emptyRootsReq : OptimizationRequest :=
  { plan := emptyRootsMR, sources := joinSources, strategy := .exact }

#guard match searchOpt.optimize emptyRootsReq with
  | none => false
  | some r =>
    r.certificate.complete &&
    r.plan.roots == [] &&
    MultiRoot.eval nullDupDB r.plan == [] &&
    r.plan.validate joinSources == emptyRootsMR.validate joinSources

-- Rejected case: invalid DAG (dangling relative reference) is rejected by `Optimizer.optimize`:
private def invalidDAG : MultiRoot := .single [.filter (.gt (.col 0) (.lit 1)) 5]
private def invalidReq : OptimizationRequest :=
  { plan := invalidDAG, sources := joinSources, strategy := .exact }

#guard (searchOpt.optimize invalidReq).isNone

/-! ### 10. Successive-budget measurements and axiom hygiene -/

-- Exact measurements across successive budgets `k = 0, 1, 2` on the detour problem (`choosePrefix` with `detourLB`):
private def dtK0 := choosePrefix detourCost (detourPasses.map fun f a => [f a]) 0 none 0 (some (fun _ _ => 1))
private def dtK1 := choosePrefix detourCost (detourPasses.map fun f a => [f a]) 0 none 1 (some (fun _ _ => 1))
private def dtK2 := choosePrefix detourCost (detourPasses.map fun f a => [f a]) 0 none 2 (some (fun _ _ => 1))

#guard dtK0.cost == 10 && dtK0.certificate.totalGenerated == 0 && dtK0.certificate.totalMemoHits == 0 &&
  dtK0.certificate.pendingBranches == 1 && dtK0.certificate.lowerBound == some 1
#guard dtK1.cost == 10 && dtK1.certificate.totalGenerated == 1 && dtK1.certificate.totalMemoHits == 0 &&
  dtK1.certificate.pendingBranches == 2 && dtK1.certificate.lowerBound == some 1
#guard dtK2.cost == 1 && dtK2.certificate.totalGenerated == 3 && dtK2.certificate.totalMemoHits == 1 &&
  dtK2.certificate.pendingBranches == 0 && dtK2.certificate.lowerBound == some 1 && dtK2.certificate.complete

-- Reproducible summary of join physical-policy and diamond measurements across budgets:
private def summaryLine (label : String) (req : OptimizationRequest) : String :=
  match searchOpt.optimize req with
  | none => s!"{label}: none"
  | some r =>
    let c := r.certificate
    s!"{label}: cost={r.cost} policy={reprStr r.policy.hashJoins} complete={c.complete} " ++
    s!"gen={c.totalGenerated} memoHits={c.totalMemoHits} peak={c.maxPreTrimFrontier} " ++
    s!"final={c.finalFrontier} dropped={c.totalDropped} lb={reprStr c.lowerBound}"

#eval summaryLine "join.disabledPhys" joinReqDisabledPhys
#eval summaryLine "join.bounded0" joinReqBounded0
#eval summaryLine "join.bounded1" joinReqBounded1
#eval summaryLine "join.bounded2" joinReqBounded2
#eval summaryLine "join.exact" joinReqExact
#eval summaryLine "diamond.bounded1" diamondReqBounded1
#eval summaryLine "diamond.exact" diamondReqExact

-- Axiom checks on core Search theorems (only `propext`, `Classical.choice`, `Quot.sound` allowed):
#print axioms DP.choose_optimal
#print axioms DP.choosePrefix_lowerBound_sound
#print axioms DP.choosePrefix_total_conservation
#print axioms DP.choosePrefix_budget_accounting
#print axioms DP.choosePruned_exact_optimal
#print axioms DP.choosePruned_lowerBound_sound
#print axioms DP.dominancePrune_preserves_opt
#print axioms DP.MemoKey.same_future_and_price

end SummonDB.Tests.Search.Acceptance
