import SummonDB.Search.Exploration.Budget

namespace SummonDB.Tests.Search.Budget

open SummonDB.DP

/-! ### 1. Finite-choice detour, sufficient beam width, and admissible lower bounds -/

private def detourCost : Nat → Nat
  | 0 => 10
  | 1 => 20
  | 2 => 15
  | 3 => 1
  | _ => 100

private def detourChoices : List (Nat → List Nat) :=
  [fun n => if n == 0 then [1, 2, 1] else [],
   fun n => if n == 1 then [3] else if n == 2 then [2] else []]

-- Exhaustive oracle over all reachable states: `{0, 1, 2, 3}`, minimum cost 1 at state 3.
private def detourExact := choose detourCost detourChoices 0 none
private def detourW1 := choose detourCost detourChoices 0 (some 1)
private def detourW2 := choose detourCost detourChoices 0 (some 2)
private def detourFit :=
  choose detourCost detourChoices 0 (some detourExact.certificate.maxPreTrimFrontier)

#guard detourExact.plan == 3
#guard detourExact.cost == 1
#guard detourExact.certificate.complete == true
#guard detourExact.certificate.maxPreTrimFrontier == 4
#guard detourExact.certificate.finalFrontier == 4
#guard detourExact.certificate.totalGenerated == 5
#guard detourExact.certificate.totalMemoHits == 2
#guard detourExact.certificate.totalScoreCalls == 5
#guard detourExact.certificate.totalDropped == 0
#guard detourExact.certificate.pendingBranches == 0
#guard detourExact.certificate.lowerBound == some 1
#guard detourExact.relativeGap == .exact

-- Width 1 drops states `1` and `2` at step 1 (cost 20 and 15 > 10), missing optimum `3`.
#guard detourW1.plan == 0
#guard detourW1.cost == 10
#guard detourW1.certificate.complete == false
#guard detourW1.certificate.totalDropped == 2
#guard detourW1.certificate.totalScoreCalls == 6
#guard detourW1.certificate.discardedBound == .unknown
#guard detourW1.certificate.pendingBound == .noneDropped
#guard detourW1.certificate.lowerBound == none
#guard detourW1.relativeGap == .unknown

-- Width 2 keeps `{0, 2}` at step 1 (dropping `1`, cost 20) and misses `3`.
#guard detourW2.plan == 0
#guard detourW2.cost == 10
#guard detourW2.certificate.complete == false
#guard detourW2.certificate.totalDropped == 1
#guard detourW2.relativeGap == .unknown

-- Sufficient width (`maxPreTrimFrontier = 4`) matches exact DP and certifies completeness.
#guard detourFit.plan == 3
#guard detourFit.cost == detourExact.cost
#guard detourFit.certificate.complete == true
#guard detourFit.certificate.totalDropped == 0
#guard detourFit.certificate.totalScoreCalls == 12
#guard detourFit.relativeGap == .exact

example : (choose detourCost detourChoices 0 (some detourExact.certificate.maxPreTrimFrontier)).cost =
    detourExact.cost :=
  (choose_sufficient_width detourCost detourChoices 0 detourExact.certificate.maxPreTrimFrontier
    le_rfl).2.2

-- Admissible lower bound `lb = 1` on detour problem.
private def detourLB : ChoiceBound Nat := fun _ _ => 1

private theorem detourLB_admissible : AdmissibleChoiceBound detourCost detourLB := by
  intro _ _ y _
  cases y with
  | zero => simp [detourLB, detourCost]
  | succ y =>
    cases y with
    | zero => simp [detourLB, detourCost]
    | succ y =>
      cases y with
      | zero => simp [detourLB, detourCost]
      | succ y =>
        cases y with
        | zero => simp [detourLB, detourCost]
        | succ _ => simp [detourLB, detourCost]

private def detourW1LB := choosePrefix detourCost detourChoices 0 (some 1) 2 (some detourLB)
#guard detourW1LB.certificate.complete == false
#guard detourW1LB.certificate.discardedBound == .atLeast 1
#guard detourW1LB.certificate.pendingBound == .noneDropped
#guard detourW1LB.certificate.lowerBound == some 1
#guard detourW1LB.absGap == some 9
#guard detourW1LB.relativeGap == .bounded 9 1

example {lo : Nat} (hlo : detourW1LB.certificate.lowerBound = some lo) :
    ∀ y, Reaches detourChoices 0 y → lo ≤ detourCost y :=
  choosePrefix_lowerBound_sound detourCost detourChoices 0 (some 1) 2 (some detourLB)
    (fun _ h => by cases h; exact detourLB_admissible) hlo

-- Tight admissible bound closes gap to `.exact` even when branches are pruned (`complete = false`).
private def tightCost : Nat → Nat
  | 0 => 5
  | 1 => 20
  | 2 => 30
  | _ => 50

private def tightChoices : List (Nat → List Nat) :=
  [fun n => if n == 0 then [1, 2] else [], fun n => if n == 1 then [2] else []]

private def tightLB : ChoiceBound Nat := fun _ _ => 5

private theorem tightLB_admissible : AdmissibleChoiceBound tightCost tightLB := by
  intro _ _ y _
  cases y with
  | zero => simp [tightLB, tightCost]
  | succ y =>
    cases y with
    | zero => simp [tightLB, tightCost]
    | succ y =>
      cases y with
      | zero => simp [tightLB, tightCost]
      | succ _ => simp [tightLB, tightCost]

private def tightPruned := choosePrefix tightCost tightChoices 0 (some 1) 2 (some tightLB)
#guard tightPruned.certificate.complete == false
#guard tightPruned.cost == 5
#guard tightPruned.certificate.lowerBound == some 5
#guard tightPruned.absGap == some 0
#guard tightPruned.relativeGap == .exact

example (hgap : tightPruned.relativeGap = .exact) :
    ∀ y, Reaches tightChoices 0 y → tightPruned.cost ≤ tightCost y :=
  choosePrefix_exact_gap_optimal tightCost tightChoices 0 (some 1) 2 (some tightLB)
    (fun _ h => by cases h; exact tightLB_admissible) hgap

-- Admissible branch-and-bound pruning splits dominated (`inc ≤ lb`) from promising (`lb < inc`).
#guard (admissiblePrune (fun _ n => n * 10) 25 [] [1, 2, 3, 4]).1 == [1, 2]
#guard (admissiblePrune (fun _ n => n * 10) 25 [] [1, 2, 3, 4]).2 == [3, 4]

/-! ### 2. Resumable budget equivalence, pending vs discarded tracking, and monotonicity -/

private def nonMonoCost : Nat → Nat
  | 0 => 100
  | 1 => 50
  | 2 => 40
  | 3 => 30
  | 4 => 0
  | _ => 100

private def nonMonoChoices : List (Nat → List Nat) :=
  [fun n => if n == 0 then [1] else [],
   fun n => if n == 0 then [2] else [],
   fun n => if n == 2 then [3] else [],
   fun n => if n == 1 then [4] else []]

-- Chunked resumption (`1 + 1 + 2 = 4`) equals uninterrupted execution on every certificate field.
private def ck0 := startChoose nonMonoChoices 0 (some (fun _ _ => 0))
private def ck1 := resumeChoose nonMonoCost (some 2) (some (fun _ _ => 0)) 1 ck0
private def ck2 := resumeChoose nonMonoCost (some 2) (some (fun _ _ => 0)) 1 ck1
private def ck4 := resumeChoose nonMonoCost (some 2) (some (fun _ _ => 0)) 2 ck2
private def resumed4 := ck4.finish nonMonoCost 0 (some 2)
private def direct4 := choosePrefix nonMonoCost nonMonoChoices 0 (some 2) 4 (some (fun _ _ => 0))

#guard resumed4.plan == direct4.plan
#guard resumed4.cost == direct4.cost
#guard resumed4.frontier == direct4.frontier
#guard resumed4.certificate == direct4.certificate

-- Exact theorem instance relating resumed and uninterrupted runs.
example :
    (resumeChoose nonMonoCost (some 2) none 2
      (resumeChoose nonMonoCost (some 2) none 2 (startChoose nonMonoChoices 0 none))).finish
        nonMonoCost 0 (some 2) =
    choosePrefix nonMonoCost nonMonoChoices 0 (some 2) 4 none :=
  choosePrefix_resume_eq nonMonoCost nonMonoChoices 0 (some 2) none 2 2

-- Pending vs discarded tracking:
-- Unbounded width paused at `k = 1` has 0 discarded branches, 2 pending branches,
-- `discardedBound = .noneDropped`, and `pendingBound = .unknown` (when `lb = none`).
private def pausedExact := choosePrefix nonMonoCost nonMonoChoices 0 none 1 none
#guard pausedExact.certificate.complete == false
#guard pausedExact.certificate.stepsExecuted == 1
#guard pausedExact.certificate.stepsRemaining == 3
#guard pausedExact.certificate.totalDropped == 0
#guard pausedExact.certificate.pendingBranches == 2
#guard pausedExact.certificate.discardedBound == .noneDropped
#guard pausedExact.certificate.pendingBound == .unknown
#guard pausedExact.certificate.lowerBound == none
#guard pausedExact.relativeGap == .unknown

-- Same pause with admissible `lb = 0`: `pendingBound = .atLeast 0`, `relativeGap = .unbounded`.
private def pausedExactLB := choosePrefix nonMonoCost nonMonoChoices 0 none 1 (some (fun _ _ => 0))
#guard pausedExactLB.certificate.discardedBound == .noneDropped
#guard pausedExactLB.certificate.pendingBound == .atLeast 0
#guard pausedExactLB.certificate.lowerBound == some 0
#guard pausedExactLB.absGap == some 50
#guard pausedExactLB.relativeGap == .unbounded

-- Monotone incumbent across resumed prefixes for width 2: 100 ≥ 50 ≥ 40 ≥ 30 ≥ 30.
#guard (choosePrefix nonMonoCost nonMonoChoices 0 (some 2) 0 none).cost == 100
#guard (choosePrefix nonMonoCost nonMonoChoices 0 (some 2) 1 none).cost == 50
#guard (choosePrefix nonMonoCost nonMonoChoices 0 (some 2) 2 none).cost == 40
#guard (choosePrefix nonMonoCost nonMonoChoices 0 (some 2) 3 none).cost == 30
#guard (choosePrefix nonMonoCost nonMonoChoices 0 (some 2) 4 none).cost == 30

/-! ### 3. Adversarial wider beam that loses + zero-optimum gap semantics -/

private def nmW1 := choose nonMonoCost nonMonoChoices 0 (some 1)
private def nmW2 := choose nonMonoCost nonMonoChoices 0 (some 2)
private def nmW5 := choose nonMonoCost nonMonoChoices 0 (some 5)
private def nmExact := choose nonMonoCost nonMonoChoices 0 none

-- Wider beam (`some 2`, cost 30) strictly loses to narrower beam (`some 1`, cost 0)!
#guard nmW1.cost == 0
#guard nmW2.cost == 30
#guard nmW1.cost < nmW2.cost
#guard nmW2.certificate.complete == false
#guard nmW5.cost == 0
#guard nmW5.certificate.complete == true
#guard nmW5.cost == nmExact.cost
#guard nmW5.certificate.lowerBound == some 0
#guard nmW5.absGap == some 0
#guard nmW5.relativeGap == .exact

-- Incomplete zero-LB vs missing-LB on positive incumbent (`cost = 30`).
#guard direct4.certificate.lowerBound == some 0
#guard direct4.absGap == some 30
#guard direct4.relativeGap == .unbounded
#guard nmW2.certificate.lowerBound == none
#guard nmW2.absGap == none
#guard nmW2.relativeGap == .unknown

/-! ### 4. Tied scores, deterministic tie-breaking, and exhausted width -/

private def tieCost : Nat → Nat
  | 0 => 5
  | 1 => 5
  | 2 => 5
  | _ => 10

private def tieChoices : List (Nat → List Nat) :=
  [fun n => if n == 0 then [1, 2] else [], fun n => if n == 1 then [2, 3] else []]

#guard (choose tieCost tieChoices 0 none).plan == 0
#guard (choose tieCost tieChoices 0 (some 2)).plan == 0
#guard (choose tieCost tieChoices 0 (some 0)).plan == 0
#guard (choose detourCost detourChoices 0 (some 0)).plan == 0
#guard (choose detourCost detourChoices 0 (some 0)).cost == 10
#guard (choose detourCost detourChoices 0 (some 0)).certificate.complete == false
#guard (choose detourCost ([] : List (Nat → List Nat)) 0 (some 0)).certificate.complete == true
#guard (choose detourCost ([] : List (Nat → List Nat)) 0 (some 0)).relativeGap == .exact

example : (choosePrefix tieCost tieChoices 0 none 2 none).plan = 0 := by
  apply choosePrefix_tie_keeps_input
  intro y _
  cases y with
  | zero => simp [tieCost]
  | succ y =>
    cases y with
    | zero => simp [tieCost]
    | succ y =>
      cases y with
      | zero => simp [tieCost]
      | succ _ => simp [tieCost]

/-! ### 5. Memo identity via `MemoKey` -/

private structure TaggedState where
  id : Nat
  deriving Repr

private def taggedKey : MemoKey TaggedState Nat :=
  ⟨TaggedState.id, fun a b h => by cases a; cases b; cases h; rfl⟩

private local instance : DecidableEq TaggedState := taggedKey.decEq
private local instance : Hashable TaggedState := taggedKey.hashable

private def taggedChoices : List (TaggedState → List TaggedState) :=
  [fun s => [⟨s.id⟩, ⟨s.id + 1⟩, ⟨s.id + 1⟩],
   fun s => [⟨s.id⟩, ⟨if s.id == 1 then 2 else s.id⟩]]

private def taggedRun := choose (fun s : TaggedState => 10 - min 10 s.id) taggedChoices ⟨0⟩ none

#guard taggedRun.plan.id == 2
#guard taggedRun.cost == 8
#guard taggedRun.certificate.complete == true
#guard taggedRun.certificate.maxPreTrimFrontier == 3
#guard taggedRun.certificate.totalGenerated == 7
#guard taggedRun.certificate.totalMemoHits == 5

end SummonDB.Tests.Search.Budget
