import SummonDB.DAG.Dependencies.Edges
import SummonDB.Rewrite.Scheduling.HEP

namespace SummonDB.DAG

/-! ## Dependency-Aware Safe Skips and Incremental HEP Reapplication

Uses `Transfer.sharedLength` (cached analysis suffix reuse) and `Reach` / `reach_le`
(DAG topological dependency ordering) to skip scanning unchanged suffixes for rules
known to have no matching nodes on the previous graph, while proving exact agreement
with `Registry.saturate` and `Registry.saturateReport`.
-/

/-- The prefix of `curr` preceding the maximal suffix shared with `prev`. -/
def changedPrefix (prev curr : Graph) : Graph :=
  curr.take (curr.length - Transfer.sharedLength prev curr)

theorem changedPrefix_self (g : Graph) : changedPrefix g g = [] := by
  have hle : g.length ≤ Transfer.sharedLength g g := by
    simpa [List.nil_append] using Transfer.sharedLength_append [] [] g
  unfold changedPrefix
  have hsub : g.length - Transfer.sharedLength g g = 0 := Nat.sub_eq_zero_of_le hle
  simp [hsub]

/-- Because relative-offset edges always point to strictly older (larger-index) nodes,
no node in the shared suffix can depend on (reach) any node in the changed prefix. -/
theorem sharedSuffix_no_reach_changedPrefix (prev curr : Graph) {p q : Nat}
    (hp : curr.length - Transfer.sharedLength prev curr ≤ p) (hreach : Reach curr p q) :
    curr.length - Transfer.sharedLength prev curr ≤ q :=
  Nat.le_trans hp (reach_le hreach)

/-- Cached analysis entries on the shared suffix are preserved verbatim by `Analysis.refresh`. -/
theorem analysis_refresh_sharedSuffix {s : Schemas} (prev curr : MultiRoot)
    (a : Analysis s prev) :
    (a.refresh curr).entries.drop (curr.graph.length - Transfer.sharedLength prev.graph curr.graph) =
      a.entries.drop (prev.graph.length - Transfer.sharedLength prev.graph curr.graph) :=
  Transfer.refresh_suffix (Analysis.transfer s) prev.graph curr.graph a.entries

private theorem any_drop_eq_false {α : Type} (xs : List α) (k : Nat) (p : α → Bool)
    (h : xs.any p = false) : (xs.drop k).any p = false := by
  rw [List.any_eq_false] at h ⊢
  intro x hx
  exact h x (List.mem_of_mem_drop hx)

/-- If `accepts` matched no node in `prev` and matches no node in `changedPrefix prev curr`,
then it matches no node in `curr`. -/
theorem safeSkip_no_accepts (prev curr : Graph) (accepts : Node → Bool)
    (hprev : prev.any accepts = false)
    (hdelta : (changedPrefix prev curr).any accepts = false) :
    curr.any accepts = false := by
  have hsplit : curr = changedPrefix prev curr ++ curr.drop (curr.length - Transfer.sharedLength prev curr) :=
    (List.take_append_drop _ curr).symm
  rw [hsplit, List.any_append, hdelta, Bool.false_or]
  rw [← Transfer.sharedLength_eq prev curr]
  exact any_drop_eq_false prev _ accepts hprev

/-- Safe-skip soundness for `Rule.offer`: if `r.accepts` matched nothing in `prev` and
matches nothing in `changedPrefix prev p.dag.graph`, then `r.offer p = []`. -/
theorem Rule.offer_eq_nil_of_safeSkip (r : Rule) {s : Schemas} (p : CertifiedPlan s)
    (prev : Graph) (hprev : prev.any r.accepts = false)
    (hdelta : (changedPrefix prev p.dag.graph).any r.accepts = false) :
    r.offer p = [] :=
  r.offer_eq_nil_of_no_accepts p (safeSkip_no_accepts prev p.dag.graph r.accepts hprev hdelta)

/-- If `delta` already contains a matching node, then `curr` also contains a matching node. -/
theorem accepts_of_changedPrefix (prev curr : Graph) (accepts : Node → Bool)
    (hdelta : (changedPrefix prev curr).any accepts = true) :
    curr.any accepts = true := by
  have hsplit : curr = changedPrefix prev curr ++ curr.drop (curr.length - Transfer.sharedLength prev curr) :=
    (List.take_append_drop _ curr).symm
  rw [hsplit, List.any_append, hdelta, Bool.true_or]

/-! ## Dependency-Aware HEP Scheduler -/

namespace Registry
variable {s : Schemas} {p : CertifiedPlan s}

/-- Invariant for per-rule negative-match memo entries: every recorded `some g` truly has
no node accepted by its rule. -/
def MemoValid (entries : List (Rule × Option Graph)) : Prop :=
  ∀ r g, (r, some g) ∈ entries → g.any r.accepts = false

def initMemo (rs : List Rule) : List (Rule × Option Graph) :=
  rs.map (·, none)

theorem initMemo_valid (rs : List Rule) : MemoValid (initMemo rs) := by
  intro r g hmem
  simp only [initMemo, List.mem_map] at hmem
  obtain ⟨_, _, heq⟩ := hmem
  cases heq

theorem initMemo_rules (rs : List Rule) : (initMemo rs).map Prod.fst = rs := by
  simp [initMemo, Function.comp_def]

/-- Single dependency-aware rule step. Returns `(nextAlt, stepCounters, updatedMemo)`. -/
def stepDep (rule : Rule) (memo : Option Graph) (current : Alternative p) :
    Alternative p × HepCounters × Option Graph :=
  let curr := current.output.dag.graph
  match memo with
  | some prev =>
    let delta := changedPrefix prev curr
    if delta.any rule.accepts then
      let offered := rule.generate current.output
      let next := (offered.map current.thenDo).headD current
      let changed := next.output.dag != current.output.dag
      let cnt : HepCounters := {
        rulesEvaluated := 1
        matcherCalls := delta.length
        attemptedAlternatives := offered.length
        appliedRewrites := if changed then 1 else 0
        changedNodes := if changed then changedNodesCount current.output.dag next.output.dag else 0
        skippedRules := 0
      }
      (next, cnt, none)
    else
      let cnt : HepCounters := {
        rulesEvaluated := 1
        matcherCalls := delta.length
        attemptedAlternatives := 0
        appliedRewrites := 0
        changedNodes := 0
        skippedRules := 1
      }
      (current, cnt, some curr)
  | none =>
    if curr.any rule.accepts then
      let offered := rule.generate current.output
      let next := (offered.map current.thenDo).headD current
      let changed := next.output.dag != current.output.dag
      let cnt : HepCounters := {
        rulesEvaluated := 1
        matcherCalls := curr.length
        attemptedAlternatives := offered.length
        appliedRewrites := if changed then 1 else 0
        changedNodes := if changed then changedNodesCount current.output.dag next.output.dag else 0
        skippedRules := 0
      }
      (next, cnt, none)
    else
      let cnt : HepCounters := {
        rulesEvaluated := 1
        matcherCalls := curr.length
        attemptedAlternatives := 0
        appliedRewrites := 0
        changedNodes := 0
        skippedRules := 0
      }
      (current, cnt, some curr)

theorem stepDep_result (rule : Rule) (memo : Option Graph) (current : Alternative p)
    (hmemo : ∀ g, memo = some g → g.any rule.accepts = false) :
    (stepDep rule memo current).1 = (rule.follow current).headD current := by
  unfold stepDep
  cases memo with
  | none =>
    dsimp only
    by_cases h : current.output.dag.graph.any rule.accepts = true
    · simp [h, Rule.follow, Rule.offer]
    · have hf : current.output.dag.graph.any rule.accepts = false := Bool.eq_false_iff.mpr h
      simp [hf, Rule.follow, Rule.offer]
  | some prev =>
    dsimp only
    have hprev := hmemo prev rfl
    by_cases hdelta : (changedPrefix prev current.output.dag.graph).any rule.accepts = true
    · have hcurr := accepts_of_changedPrefix prev current.output.dag.graph rule.accepts hdelta
      simp [hdelta, hcurr, Rule.follow, Rule.offer]
    · have hdf : (changedPrefix prev current.output.dag.graph).any rule.accepts = false :=
        Bool.eq_false_iff.mpr hdelta
      have hcurr := safeSkip_no_accepts prev current.output.dag.graph rule.accepts hprev hdf
      simp [hdf, hcurr, Rule.follow, Rule.offer]

theorem stepDep_memo_valid (rule : Rule) (memo : Option Graph) (current : Alternative p)
    (hmemo : ∀ g, memo = some g → g.any rule.accepts = false) :
    ∀ g, (stepDep rule memo current).2.2 = some g → g.any rule.accepts = false := by
  unfold stepDep
  cases memo with
  | none =>
    dsimp only
    by_cases h : current.output.dag.graph.any rule.accepts = true
    · simp [h]
    · have hf : current.output.dag.graph.any rule.accepts = false := Bool.eq_false_iff.mpr h
      intro g hg
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hg
      exact hg ▸ hf
  | some prev =>
    dsimp only
    have hprev := hmemo prev rfl
    by_cases hdelta : (changedPrefix prev current.output.dag.graph).any rule.accepts = true
    · simp [hdelta]
    · have hdf : (changedPrefix prev current.output.dag.graph).any rule.accepts = false :=
        Bool.eq_false_iff.mpr hdelta
      intro g hg
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hg
      exact hg ▸ safeSkip_no_accepts prev current.output.dag.graph rule.accepts hprev hdf

/-- Execute one dependency-aware round over `entries`, returning updated alternative,
counters, and refreshed memo entries. -/
def roundDep : List (Rule × Option Graph) → Alternative p →
    Alternative p × HepCounters × List (Rule × Option Graph)
  | [], a => (a, {}, [])
  | (r, m) :: rest, a =>
    let (a', c1, m') := stepDep r m a
    let (a'', c2, rest') := roundDep rest a'
    (a'', c1.add c2, (r, m') :: rest')

theorem roundDep_result (entries : List (Rule × Option Graph)) (a : Alternative p)
    (hv : MemoValid entries) :
    (roundDep entries a).1 = round (entries.map Prod.fst) a := by
  induction entries generalizing a with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨r, m⟩
    have hm : ∀ g, m = some g → g.any r.accepts = false :=
      fun g hg => hv r g (hg ▸ List.mem_cons_self)
    have hrest : MemoValid rest :=
      fun r' g' hmem => hv r' g' (List.mem_cons_of_mem _ hmem)
    simp only [roundDep, List.map_cons, round_cons]
    rw [ih (stepDep r m a).1 hrest, stepDep_result r m a hm]

theorem roundDep_valid (entries : List (Rule × Option Graph)) (a : Alternative p)
    (hv : MemoValid entries) :
    MemoValid (roundDep entries a).2.2 := by
  induction entries generalizing a with
  | nil => intro r g h; cases h
  | cons entry rest ih =>
    rcases entry with ⟨r, m⟩
    have hm : ∀ g, m = some g → g.any r.accepts = false :=
      fun g hg => hv r g (hg ▸ List.mem_cons_self)
    have hrest : MemoValid rest :=
      fun r' g' hmem => hv r' g' (List.mem_cons_of_mem _ hmem)
    intro r' g' hmem
    simp only [roundDep, List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · obtain ⟨rfl, hg⟩ := Prod.mk.inj heq
      exact stepDep_memo_valid r' m a hm g' hg.symm
    · exact ih (stepDep r m a).1 hrest r' g' hmem

theorem roundDep_rules (entries : List (Rule × Option Graph)) (a : Alternative p) :
    (roundDep entries a).2.2.map Prod.fst = entries.map Prod.fst := by
  induction entries generalizing a with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨r, m⟩
    simp only [roundDep, List.map_cons, ih]

/-- Tail-recursive worker for `saturateDepReport`. -/
def saturateDepReportAux (entries : List (Rule × Option Graph)) (done : Nat) (acc : HepCounters)
    (a : Alternative p) : Nat → HepReport p
  | 0 => { result := a, rounds := done, reason := .fuelExhausted, counters := acc }
  | fuel + 1 =>
    let (b, stepCnt, entries') := roundDep entries a
    let acc' := acc.add stepCnt
    if b.output.dag = a.output.dag then
      { result := a, rounds := done + 1, reason := .fixedPoint, counters := acc' }
    else
      saturateDepReportAux entries' (done + 1) acc' b fuel

/-- Execute dependency-aware certified HEP saturation, skipping unchanged suffixes for
rules known not to match, while preserving exact output and stopping behavior. -/
def saturateDepReport (rs : List Rule) (a : Alternative p) (fuel : Nat) : HepReport p :=
  saturateDepReportAux (initMemo rs) 0 {} a fuel

private theorem saturateDepReportAux_agree (entries : List (Rule × Option Graph))
    (done : Nat) (accDep accFull : HepCounters) (a : Alternative p) (fuel : Nat)
    (hv : MemoValid entries) :
    let dep := saturateDepReportAux entries done accDep a fuel
    let full := saturateReportAux (entries.map Prod.fst) done accFull a fuel
    dep.result = full.result ∧ dep.rounds = full.rounds ∧ dep.reason = full.reason := by
  induction fuel generalizing entries done accDep accFull a with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ fuel ih =>
    simp only [saturateDepReportAux, saturateReportAux]
    have hres : (roundDep entries a).1 = round (entries.map Prod.fst) a :=
      roundDep_result entries a hv
    have hfull : (roundCounted (entries.map Prod.fst) a).1 = round (entries.map Prod.fst) a :=
      roundCounted_fst (entries.map Prod.fst) a
    rw [hres, hfull]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · have hv' := roundDep_valid entries a hv
      have hrules := roundDep_rules entries a
      have hih := ih (roundDep entries a).2.2 (done + 1)
        (accDep.add (roundDep entries a).2.1)
        (accFull.add (roundCounted (entries.map Prod.fst) a).2)
        (round (entries.map Prod.fst) a) hv'
      rw [hrules] at hih
      exact hih

/-- Dependency-aware HEP produces the exact same certified alternative as `Registry.saturate`. -/
theorem saturateDepReport_result_eq_saturate (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (saturateDepReport rs a fuel).result = saturate rs a fuel := by
  have h := saturateDepReportAux_agree (initMemo rs) 0 {} {} a fuel (initMemo_valid rs)
  rw [initMemo_rules] at h
  exact h.1.trans (saturateReport_result_eq_saturate rs a fuel)

theorem saturateDepReport_rounds_eq (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (saturateDepReport rs a fuel).rounds = (saturateReport rs a fuel).rounds := by
  have h := saturateDepReportAux_agree (initMemo rs) 0 {} {} a fuel (initMemo_valid rs)
  rw [initMemo_rules] at h
  exact h.2.1

theorem saturateDepReport_reason_eq (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (saturateDepReport rs a fuel).reason = (saturateReport rs a fuel).reason := by
  have h := saturateDepReportAux_agree (initMemo rs) 0 {} {} a fuel (initMemo_valid rs)
  rw [initMemo_rules] at h
  exact h.2.2

/-- A fixed-point report from dependency-aware HEP implies a stable round and unchanged output. -/
theorem saturateDepReport_fixedPoint_stable (rs : List Rule) (a : Alternative p) (fuel : Nat)
    (h : (saturateDepReport rs a fuel).reason = .fixedPoint) (k : Nat) :
    saturate rs (saturateDepReport rs a fuel).result k = (saturateDepReport rs a fuel).result := by
  rw [saturateDepReport_reason_eq] at h
  rw [saturateDepReport_result_eq_saturate, ← saturateReport_result_eq_saturate rs a fuel]
  exact saturateReport_fixedPoint_stable rs a fuel h k

theorem saturateDepReport_rounds_le (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (saturateDepReport rs a fuel).rounds ≤ fuel := by
  rw [saturateDepReport_rounds_eq]
  exact saturateReport_rounds_le rs a fuel

theorem saturateDepReport_preserves_roots (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (saturateDepReport rs a fuel).result.output.dag.Equivalent a.output.dag ∧
    (saturateDepReport rs a fuel).result.output.dag.roots.length = a.output.dag.roots.length ∧
    (saturateDepReport rs a fuel).result.output.schemas = a.output.schemas := by
  rw [saturateDepReport_result_eq_saturate]
  exact saturate_preserves_roots rs a fuel

theorem saturateDepReport_terminates_of_measure (rs : List Rule) (a : Alternative p)
    (μ : MultiRoot → Nat)
    (hdec : ∀ b : Alternative p, (round rs b).output.dag ≠ b.output.dag →
      μ (round rs b).output.dag < μ b.output.dag)
    (fuel : Nat) (hfuel : μ a.output.dag < fuel) :
    (saturateDepReport rs a fuel).reason = .fixedPoint ∧
    (saturateDepReport rs a fuel).rounds ≤ μ a.output.dag + 1 := by
  rw [saturateDepReport_reason_eq, saturateDepReport_rounds_eq]
  exact saturateReport_terminates_of_measure rs a μ hdec fuel hfuel

end Registry
end SummonDB.DAG
