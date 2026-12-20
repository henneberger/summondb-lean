import SummonDB.Rewrite.Scheduling.Dependency
import SummonDB.Rewrite.Proofs.Cached
import SummonDB.Rules.Predicate.Registry
import SummonDB.Rules.Join.Registry
import SummonDB.Tests.Fixtures
import SummonDB.Tests.PassFixture

namespace SummonDB.Tests.Rewrite.CertifiedHEP
open SummonDB.DAG

private def sources : Schemas := fun
  | "items" | "right" => some [.number]
  | _ => none

private def testRules : List Rule :=
  normalizationRules ++ joinRules ++ filterRules ++ explorationRules

private def testRegistry : Registry :=
  (Registry.create testRules).get (by decide)

private def sched : List Rule := testRegistry.schedule []

private def checkRun (m : MultiRoot) (rs : List Rule) (fuel : Nat)
    (test : ∀ {p : CertifiedPlan sources}, HepReport p → HepReport p → Bool) : Bool :=
  match CertifiedPlan.check sources m with
  | none => false
  | some ⟨p, _⟩ =>
    let full := Registry.saturateReport rs (.identity p) fuel
    let dep := Registry.saturateDepReport rs (.identity p) fuel
    full.result.output.dag == (Registry.saturate rs (.identity p) fuel).output.dag &&
    dep.result.output.dag == full.result.output.dag &&
    dep.rounds == full.rounds &&
    dep.reason == full.reason &&
    full.result.output.dag.eval db == m.eval db &&
    full.result.output.dag.validate sources == some p.schemas &&
    test full dep

/-! ## 1. False filters and UNKNOWN joins over typed inputs -/

private def falseFilterPlan : MultiRoot :=
  .single [.filter (.const false) 0, .scan "items"]

private def unknownInnerJoinPlan : MultiRoot :=
  .single [.join .inner .unknown 0 1, .scan "items", .scan "right"]

private def unknownSemiJoinPlan : MultiRoot :=
  .single [.join .semi .unknown 0 1, .scan "items", .scan "right"]

private def unknownAntiJoinPlan : MultiRoot :=
  .single [.join .anti .unknown 0 1, .scan "items", .scan "right"]

private def unknownLeftJoinPlan : MultiRoot :=
  .single [.join (.left 1) .unknown 0 1, .scan "items", .scan "right"]

private def untypedPlan : MultiRoot :=
  .single [.filter (.const false) 0, .scan "missing"]

#guard checkRun falseFilterPlan sched 10 fun full dep =>
  full.reason == .fixedPoint &&
  full.result.output.dag == .single [.values [.number] [], .values [] []] &&
  dep.counters.skippedRules > 0 &&
  dep.counters.matcherCalls < full.counters.matcherCalls

#guard checkRun unknownInnerJoinPlan sched 10 fun full dep =>
  full.reason == .fixedPoint &&
  full.result.output.dag.graph.head? == some (.values [.number, .number] []) &&
  dep.counters.skippedRules > 0 &&
  dep.counters.matcherCalls < full.counters.matcherCalls

#guard checkRun unknownSemiJoinPlan sched 10 fun full dep =>
  full.reason == .fixedPoint &&
  full.result.output.dag.graph.head? == some (.values [.number] []) &&
  dep.counters.skippedRules > 0 &&
  dep.counters.matcherCalls < full.counters.matcherCalls

#guard checkRun unknownAntiJoinPlan sched 10 fun full dep =>
  full.reason == .fixedPoint &&
  full.result.output.dag.graph.head? == some (.scan "items") &&
  dep.counters.skippedRules > 0 &&
  dep.counters.matcherCalls < full.counters.matcherCalls

-- Negative controls: LEFT JOIN with UNKNOWN does not collapse to empty; untyped plan fails check.
#guard checkRun unknownLeftJoinPlan sched 10 fun full _ =>
  full.reason == .fixedPoint &&
  full.result.output.dag.graph.head? != some (.values [.number, .number] [])

#guard (CertifiedPlan.check sources untypedPlan).isNone

/-! ## 2. Grouped certified rules (`Rule.group`) -/

private def groupedSched : Rule :=
  Rule.group ⟨"test.group.sched", "test", [.normalize], 0, fun _ => true⟩ sched

private def pushedNormalized : Graph :=
  [.calc (.gt (.col 0) (.lit 3)) [double] 1, .values [] [], .scan "items"]

#guard checkRun (.single q) [groupedSched] 20 fun full _ =>
  full.reason == .fixedPoint &&
  full.result.output.dag == .single pushedNormalized

#guard checkRun falseFilterPlan [groupedSched] 20 fun full _ =>
  full.reason == .fixedPoint &&
  full.result.output.dag == .single [.values [.number] [], .values [] []]

/-! ## 3. Multi-round convergence and exhausted fuel -/

private def peelTrivialPass : Pass :=
  ({ name := "peelTrivial"
     apply := fun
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
         | _ => rfl } : RootFixture).pass

private def peelRule : Rule :=
  Rule.ofPass ⟨"test.peel", "test", [.normalize], 0,
    fun | .filter (.const true) _ => true | _ => false⟩ (fun _ => peelTrivialPass)

private def stacked3 : MultiRoot :=
  .single [.filter (.const true) 0, .filter (.const true) 0, .filter (.const true) 0, .scan "items"]

#guard checkRun stacked3 [peelRule] 0 fun full _ =>
  full.reason == .fuelExhausted && full.rounds == 0 && full.result.output.dag == stacked3

#guard checkRun stacked3 [peelRule] 1 fun full _ =>
  full.reason == .fuelExhausted && full.rounds == 1 && full.counters.appliedRewrites == 1

#guard checkRun stacked3 [peelRule] 3 fun full _ =>
  full.reason == .fuelExhausted && full.rounds == 3 &&
  full.result.output.dag == .single [.scan "items"]

#guard checkRun stacked3 [peelRule] 4 fun full dep =>
  full.reason == .fixedPoint && full.rounds == 4 &&
  full.result.output.dag == .single [.scan "items"] &&
  full.counters.appliedRewrites == 3 &&
  dep.counters.matcherCalls <= full.counters.matcherCalls

#guard checkRun stacked3 [peelRule] 50 fun full _ =>
  full.reason == .fixedPoint && full.rounds == 4

/-! ## 4. Two-cycle (oscillation) and round cancellation -/

private def swapAndPass : Pass :=
  ({ name := "swapAnd"
     apply := fun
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
         | _ => rfl } : RootFixture).pass

private def swapAndRule : Rule :=
  Rule.ofPass ⟨"test.swapAnd", "test", [.normalize], 0,
    fun | .filter (.and _ _) _ => true | _ => false⟩ (fun _ => swapAndPass)

private def predA : Pred := .gt (.col 0) (.lit 2)
private def predB : Pred := .gt (.col 0) (.lit 4)
private def oscPlan : MultiRoot := .single [.filter (.and predA predB) 0, .scan "items"]
private def oscPlanSwapped : MultiRoot := .single [.filter (.and predB predA) 0, .scan "items"]
private def symPlan : MultiRoot := .single [.filter (.and predA predA) 0, .scan "items"]

#guard checkRun oscPlan [swapAndRule] 0 fun full _ =>
  full.reason == .fuelExhausted && full.rounds == 0 && full.result.output.dag == oscPlan

#guard checkRun oscPlan [swapAndRule] 1 fun full _ =>
  full.reason == .fuelExhausted && full.rounds == 1 && full.result.output.dag == oscPlanSwapped

#guard checkRun oscPlan [swapAndRule] 2 fun full _ =>
  full.reason == .fuelExhausted && full.rounds == 2 && full.result.output.dag == oscPlan

#guard checkRun oscPlan [swapAndRule] 5 fun full _ =>
  full.reason == .fuelExhausted && full.rounds == 5 && full.result.output.dag == oscPlanSwapped

-- Two swaps in one round cancel -> immediate fixed point in 1 round.
#guard checkRun oscPlan [swapAndRule, swapAndRule] 20 fun full _ =>
  full.reason == .fixedPoint && full.rounds == 1 && full.result.output.dag == oscPlan

-- Symmetric conjunction is already a fixed point of a single swap.
#guard checkRun symPlan [swapAndRule] 20 fun full _ =>
  full.reason == .fixedPoint && full.rounds == 1 && full.result.output.dag == symPlan

/-! ## 5. Invalid replacement rejection -/

private def invalidReplacementPass : Pass :=
  ({ name := "invalidReplacement"
     apply := fun
       | [.values [] []] => [.tableSpool 0]
       | g => g
     sound := by
       intro db g
       split <;> rfl } : RootFixture).pass

private def invalidRule : Rule :=
  Rule.ofPass ⟨"test.invalid", "test", [.normalize], 0, fun _ => true⟩
    (fun _ => invalidReplacementPass)

private def emptyValuesPlan : MultiRoot := .single [.values [] []]

#guard checkRun emptyValuesPlan [invalidRule] 10 fun full _ =>
  full.reason == .fixedPoint && full.rounds == 1 &&
  full.result.output.dag == emptyValuesPlan &&
  full.counters.appliedRewrites == 0 &&
  full.counters.changedNodes == 0

/-! ## 6. Shared consumer (diamond) and repeated roots -/

private def diamondMulti : MultiRoot :=
  ⟨.union true 0 1 :: q, [0, 1, 0]⟩

#guard checkRun diamondMulti sched 20 fun full dep =>
  full.reason == .fixedPoint &&
  full.rounds < 20 &&
  full.counters.appliedRewrites > 0 &&
  full.counters.changedNodes > 0 &&
  dep.counters.skippedRules > 0 &&
  dep.counters.matcherCalls < full.counters.matcherCalls

#guard checkRun (.single q) sched 20 fun full dep =>
  full.reason == .fixedPoint &&
  full.result.output.dag == .single pushedNormalized &&
  full.counters.appliedRewrites > 0 &&
  full.counters.changedNodes > 0 &&
  dep.counters.skippedRules > 0 &&
  dep.counters.matcherCalls < full.counters.matcherCalls

/-! ## 6b. Schema drift on empty input (fail-closed rejection) -/

private def typedEmptyNumPlan : MultiRoot := .single [.values [.number] []]
private def typedEmptyUnitPlan : MultiRoot := .single [.values [] []]

private def schemaDriftPass : Pass where
  name := "schemaDriftEmpty"
  run m := if m == typedEmptyNumPlan then typedEmptyUnitPlan else m
  preserves db m := by
    by_cases h : m = typedEmptyNumPlan
    · subst h; rfl
    · simp [h]

private def schemaDriftRule : Rule :=
  Rule.ofPass ⟨"test.schemaDrift", "test", [.normalize], 0, fun _ => true⟩
    (fun _ => schemaDriftPass)

-- Both plans evaluate to `[[]]` on every DB, yet schemas differ (`[[.number]]` vs `[[]]`).
-- `Alternative.certify`, `propose`, `fromPass`, and HEP must all fail closed.
#guard match CertifiedPlan.check sources typedEmptyNumPlan with
  | none => false
  | some ⟨p, hp⟩ =>
    (Alternative.fromPass p schemaDriftPass).isNone &&
    (Alternative.certify p typedEmptyUnitPlan (fun _ => by rw [hp]; rfl)).isNone &&
    (Alternative.propose p typedEmptyUnitPlan (fun _ => by rw [hp]; rfl)).isNone

#guard checkRun typedEmptyNumPlan [schemaDriftRule] 10 fun full _ =>
  full.reason == .fixedPoint &&
  full.rounds == 1 &&
  full.result.output.dag == typedEmptyNumPlan &&
  full.counters.appliedRewrites == 0 &&
  full.counters.changedNodes == 0

/-! ## 6c. Shared producer with incompatible vs. compatible consumers (`ctxPreservesObs`) -/

-- Shared producer `.scan "items"` consumed by:
--   node 1: `.filter (.gt (.col 0) (.lit 2)) 0` (preserves `.bag`)
--   node 0: `.sort [⟨.col 0, true, false⟩] none (some 1) 1` (order/limit-sensitive: does NOT preserve `.bag`)
private def sharedCtxIncompat : Graph :=
  [.sort [⟨0, true, false⟩] 0 (some 1) 1, .filter (.gt (.col 0) (.lit 2)) 0]

-- Both consumers reachable (roots `[0, 1]`): `.bag` rewrite MUST be rejected (`false`).
#guard ctxPreservesObs .bag sharedCtxIncompat [0, 1] == false
-- Only the `.bag`-preserving consumer is reachable (roots `[1]`): dead incompatible consumer
-- at index 0 does not block `.bag` propagation (`true`).
#guard ctxPreservesObs .bag sharedCtxIncompat [1] == true
-- Exact observation is always preserved even with order/limit-sensitive consumers.
#guard ctxPreservesObs .exact sharedCtxIncompat [0, 1] == true

/-! ## 6d. Empty roots, repeated roots, NULLs and duplicates -/

private def dbNullsDups : DB := fun
  | "items" => [[.null], [4], [4], [1], [.null], [5]]
  | "right" => [[4], [.null], [4]]
  | _ => []

private def emptyRootsPlan : MultiRoot := ⟨q, []⟩

#guard match CertifiedPlan.check sources emptyRootsPlan with
  | none => false
  | some ⟨p, _⟩ =>
    let rep := Registry.saturateDepReport sched (.identity p) 10
    rep.reason == .fixedPoint &&
    rep.result.output.dag.roots == [] &&
    rep.result.output.schemas == [] &&
    rep.result.output.dag.eval dbNullsDups == emptyRootsPlan.eval dbNullsDups

#guard match CertifiedPlan.check sources diamondMulti with
  | none => false
  | some ⟨p, _⟩ =>
    let rep := Registry.saturateDepReport sched (.identity p) 20
    rep.reason == .fixedPoint &&
    rep.result.output.dag.roots.length == 3 &&
    rep.result.output.schemas == p.schemas &&
    rep.result.output.dag.eval dbNullsDups == diamondMulti.eval dbNullsDups

/-! ## 6e. Disabled rule IDs controls -/

private def schedNoScalar : List Rule := testRegistry.schedule ["scalar.normalize"]
private def schedNoPush : List Rule := testRegistry.schedule ["filter.push"]

-- Disabling `scalar.normalize` stops `2 * col0 > 6` from folding to `col0 > 3`, while
-- `filter.push` still produces `pushed`.
#guard checkRun (.single q) schedNoScalar 20 fun full _ =>
  full.reason == .fixedPoint &&
  full.result.output.dag == .single pushed &&
  full.counters.appliedRewrites > 0

-- Disabling `filter.push` prevents filter pushdown through projection on `q`.
#guard checkRun (.single q) schedNoPush 20 fun full _ =>
  full.reason == .fixedPoint &&
  full.result.output.dag == .single q &&
  full.counters.appliedRewrites == 0

/-! ## 6f. Reproducible application & revisit telemetry fixture -/

private def telemetrySummary (m : MultiRoot) (rs : List Rule) (fuel : Nat) :
    Option (StopReason × Nat × Nat × Nat × Nat × Nat) :=
  (CertifiedPlan.check sources m).map fun ⟨p, _⟩ =>
    let dep := Registry.saturateDepReport rs (.identity p) fuel
    (dep.reason, dep.rounds, dep.counters.appliedRewrites,
     dep.counters.rulesEvaluated, dep.counters.skippedRules, dep.counters.matcherCalls)

-- Verify deterministic application and revisit counts on converging, diamond, and oscillating plans.
#guard telemetrySummary stacked3 [peelRule] 10 == some (.fixedPoint, 4, 3, 4, 0, 10)
#guard telemetrySummary oscPlan [swapAndRule] 5 == some (.fuelExhausted, 5, 5, 5, 0, 10)
#guard match telemetrySummary diamondMulti sched 20 with
  | some (.fixedPoint, rounds, apps, revisits, skips, _) =>
    rounds > 1 && apps > 0 && revisits == rounds * sched.length && skips > 0
  | _ => false

/-! ## 7. Universally quantified theorem examples -/

example {s : Schemas} {p : CertifiedPlan s} (a : Alternative p)
    (b : Alternative a.output) (c : Alternative b.output) :
    (a.thenDo b).thenDo c = a.thenDo (b.thenDo c) :=
  Alternative.thenDo_assoc a b c

example {s : Schemas} {p : CertifiedPlan s} (d : RuleDescriptor) (rs : List Rule)
    (hd : d.accepts = fun _ => true) (a : Alternative p) :
    ((Rule.group d rs).follow a).headD a = Registry.round rs a :=
  Rule.group_follow_headD d rs hd a

example {s : Schemas} {p : CertifiedPlan s} (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (Registry.saturateReport rs a fuel).result = Registry.saturate rs a fuel :=
  Registry.saturateReport_result_eq_saturate rs a fuel

example {s : Schemas} {p : CertifiedPlan s} (rs : List Rule) (a : Alternative p) (fuel k : Nat)
    (h : (Registry.saturateReport rs a fuel).reason = .fixedPoint) :
    Registry.saturate rs (Registry.saturateReport rs a fuel).result k =
      (Registry.saturateReport rs a fuel).result :=
  Registry.saturateReport_fixedPoint_stable rs a fuel h k

example {s : Schemas} {p : CertifiedPlan s} (rs : List Rule) (a : Alternative p) (fuel m : Nat)
    (h : (Registry.saturateReport rs a fuel).reason = .fixedPoint)
    (hm : (Registry.saturateReport rs a fuel).rounds ≤ m) :
    Registry.saturateReport rs a m = Registry.saturateReport rs a fuel :=
  Registry.saturateReport_fixedPoint_extra_fuel rs a fuel m h hm

example {s : Schemas} {p : CertifiedPlan s} (rs : List Rule) (a : Alternative p) (fuel : Nat)
    (h : (Registry.saturateReport rs a fuel).reason = .fuelExhausted) :
    (Registry.saturateReport rs a fuel).rounds = fuel ∧
      ∀ i < fuel, ¬ Registry.IsStableRound rs (Registry.saturateFuel rs a i) :=
  Registry.saturateReport_fuelExhausted_spec rs a fuel h

example {s : Schemas} {p : CertifiedPlan s} (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (Registry.saturateDepReport rs a fuel).result = Registry.saturate rs a fuel :=
  Registry.saturateDepReport_result_eq_saturate rs a fuel

example {s : Schemas} {p : CertifiedPlan s} (rs : List Rule) (a : Alternative p) (fuel k : Nat)
    (h : (Registry.saturateDepReport rs a fuel).reason = .fixedPoint) :
    Registry.saturate rs (Registry.saturateDepReport rs a fuel).result k =
      (Registry.saturateDepReport rs a fuel).result :=
  Registry.saturateDepReport_fixedPoint_stable rs a fuel h k

example (prev curr : Graph) (accepts : Node → Bool)
    (hprev : prev.any accepts = false)
    (hdelta : (changedPrefix prev curr).any accepts = false) :
    curr.any accepts = false :=
  safeSkip_no_accepts prev curr accepts hprev hdelta

example (prev curr : Graph) {p q : Nat}
    (hp : curr.length - Transfer.sharedLength prev curr ≤ p) (hreach : Reach curr p q) :
    curr.length - Transfer.sharedLength prev curr ≤ q :=
  sharedSuffix_no_reach_changedPrefix prev curr hp hreach

example {P : DB → Prop} (ctx : Graph) (n n' : Node) (g : Graph) (roots : List Nat)
    (hnode : RelUnder P .exact
      (fun db => n.exec db (read (tables db g)))
      (fun db => n'.exec db (read (tables db g)))) :
    Refines P .exact ⟨ctx ++ (n :: g), roots⟩ ⟨ctx ++ (n' :: g), roots⟩ :=
  Refines.local_replace_exact ctx n n' g roots hnode

example {P : DB → Prop} {obs : Observation} (ctx : Graph) (n n' : Node) (g : Graph)
    (roots : List Nat) (hguard : ctxPreservesObs obs ctx roots = true)
    (hnode : RelUnder P obs
      (fun db => n.exec db (read (tables db g)))
      (fun db => n'.exec db (read (tables db g)))) :
    Refines P obs ⟨ctx ++ (n :: g), roots⟩ ⟨ctx ++ (n' :: g), roots⟩ :=
  Refines.local_replace_obs_checked ctx n n' g roots hguard hnode

example {obs : Observation} (r : ObservedLocal obs) (m : MultiRoot)
    (hpres : ∀ n ∈ m.graph, n.preservesObs obs = true) :
    Refines (fun _ => True) obs ⟨r.visit m.graph, m.roots⟩ m :=
  r.refines m hpres

example {s : Schemas} (p : CertifiedPlan s) (out : MultiRoot) (h : out.Equivalent p.dag)
    (hne : out.validate s ≠ some p.schemas) :
    Alternative.certify p out h = none :=
  Alternative.certify_eq_none_of_validate_ne p out h hne

example {s : Schemas} {p : CertifiedPlan s} (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (Registry.saturateDepReport rs a fuel).result.output.dag.Equivalent a.output.dag ∧
    (Registry.saturateDepReport rs a fuel).result.output.dag.roots.length = a.output.dag.roots.length ∧
    (Registry.saturateDepReport rs a fuel).result.output.schemas = a.output.schemas :=
  Registry.saturateDepReport_preserves_roots rs a fuel

example {s : Schemas} {p : CertifiedPlan s} (rs : List Rule) (a : Alternative p)
    (μ : MultiRoot → Nat)
    (hdec : ∀ b : Alternative p, (Registry.round rs b).output.dag ≠ b.output.dag →
      μ (Registry.round rs b).output.dag < μ b.output.dag)
    (fuel : Nat) (hfuel : μ a.output.dag < fuel) :
    (Registry.saturateDepReport rs a fuel).reason = .fixedPoint ∧
    (Registry.saturateDepReport rs a fuel).rounds ≤ μ a.output.dag + 1 :=
  Registry.saturateDepReport_terminates_of_measure rs a μ hdec fuel hfuel

example (reg : Registry) (disabled : List String) :
    (reg.schedule disabled).length ≤ 3 * reg.rules.length :=
  reg.schedule_length_le disabled

example (d : RuleDescriptor) (e : Expansion) {s : Schemas} (p : CertifiedPlan s) :
    ((Rule.ofExpansion d e).offer p).length ≤ 1 + (matchingIds p.dag.graph d.accepts).length :=
  Rule.ofExpansion_offer_length_le d e p

example {s : Schemas} (p : CertifiedPlan s) {db : DB} (hdb : db.Conforms s) :
    List.Forall₂ Table.Conforms (p.dag.eval db) p.schemas :=
  p.eval_sound hdb

example {s : Schemas} {p : CertifiedPlan s} (a : Alternative p) {db : DB} (hdb : db.Conforms s) :
    List.Forall₂ Table.Conforms (a.output.dag.eval db) p.schemas :=
  a.eval_sound hdb

#print axioms CertifiedPlan.eval_sound
#print axioms Alternative.eval_sound
#print axioms Alternative.certify_eq_none_of_validate_ne
#print axioms CertifiedPlan.mapAnalysis_entries
#print axioms CertifiedPlan.mapAnalysis_validate
#print axioms ObservedLocal.refines
#print axioms Refines.local_replace_obs_checked
#print axioms Rule.ofExpansion_offer_length_le
#print axioms Registry.schedule_length_le
#print axioms Registry.saturateReport_preserves_roots
#print axioms Registry.saturateReport_terminates_of_measure
#print axioms Registry.saturateDepReport_preserves_roots
#print axioms Registry.saturateDepReport_terminates_of_measure

end SummonDB.Tests.Rewrite.CertifiedHEP
