import SummonDB.Search.Certificate
import SummonDB.Search.Exploration.Budget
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

end SummonDB.Tests.Search.Acceptance
