import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG
variable {s : Schemas} {p : CertifiedPlan s}

def Rule.follow (r : Rule) (a : Alternative p) : List (Alternative p) :=
  (r.offer a.output).map a.thenDo

theorem Rule.follow_eq_nil_of_no_accepts (r : Rule) (a : Alternative p)
    (h : a.output.dag.graph.any r.accepts = false) : r.follow a = [] := by
  simp [follow, r.offer_eq_nil_of_no_accepts a.output h]

theorem Rule.follow_headD_thenDo (r : Rule) (a : Alternative p) (b : Alternative a.output) :
    (r.follow (a.thenDo b)).headD (a.thenDo b) = a.thenDo ((r.follow b).headD b) := by
  unfold follow
  change (List.map (a.thenDo b).thenDo (r.offer b.output)).headD (a.thenDo b) = _
  cases r.offer b.output with
  | nil => rfl
  | cons x xs => exact Alternative.thenDo_assoc a b x

def Registry.round (rs : List Rule) (a : Alternative p) : Alternative p :=
  rs.foldl (fun current rule => (rule.follow current).headD current) a

theorem Registry.round_nil (a : Alternative p) : Registry.round [] a = a := rfl

theorem Registry.round_cons (r : Rule) (rs : List Rule) (a : Alternative p) :
    Registry.round (r :: rs) a = Registry.round rs ((r.follow a).headD a) := rfl

theorem Registry.round_append (rs₁ rs₂ : List Rule) (a : Alternative p) :
    Registry.round (rs₁ ++ rs₂) a = Registry.round rs₂ (Registry.round rs₁ a) := by
  simp [round, List.foldl_append]

theorem Registry.round_thenDo (rs : List Rule) (a : Alternative p) (b : Alternative a.output) :
    Registry.round rs (a.thenDo b) = a.thenDo (Registry.round rs b) := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    rw [round_cons, round_cons, Rule.follow_headD_thenDo]
    exact ih ((r.follow b).headD b)

theorem Registry.round_eq_thenDo_identity (rs : List Rule) (a : Alternative p) :
    Registry.round rs a = a.thenDo (Registry.round rs (Alternative.identity a.output)) := by
  simpa only [Alternative.thenDo_identity] using
    Registry.round_thenDo rs a (Alternative.identity a.output)

theorem Registry.round_eq_of_no_accepts (rs : List Rule) (a : Alternative p)
    (h : ∀ r ∈ rs, a.output.dag.graph.any r.accepts = false) :
    Registry.round rs a = a := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [round_cons, r.follow_eq_nil_of_no_accepts a (h r List.mem_cons_self)]
    exact ih (fun r' hr' => h r' (List.mem_cons_of_mem r hr'))

/-- Package a sequence of rules into a single certified rule representing one deterministic round. -/
def Rule.group (d : RuleDescriptor) (rs : List Rule) : Rule where
  toRuleDescriptor := { d with accepts := fun n => d.accepts n && rs.any (fun r => r.accepts n) }
  generate p :=
    let out := Registry.round rs (Alternative.identity p)
    if out.output.dag = p.dag then [] else [out]

theorem Rule.group_follow_headD (d : RuleDescriptor) (rs : List Rule)
    (hd : d.accepts = fun _ => true) (a : Alternative p) :
    ((Rule.group d rs).follow a).headD a = Registry.round rs a := by
  unfold follow offer group
  dsimp only
  split
  · next h =>
    split
    · next heq =>
      rw [Registry.round_eq_thenDo_identity rs a]
      exact (Alternative.ext heq).symm
    · next _ =>
      exact (Registry.round_eq_thenDo_identity rs a).symm
  · next h =>
    have hfalse : a.output.dag.graph.any (fun n => d.accepts n && rs.any (fun r => r.accepts n)) = false :=
      Bool.eq_false_iff.mpr h
    have hno : ∀ r ∈ rs, a.output.dag.graph.any r.accepts = false := by
      intro r hr
      rw [List.any_eq_false]
      intro n hn
      have h1 := List.any_eq_false.mp hfalse n hn
      rw [hd] at h1
      simp only [Bool.true_and, Bool.eq_false_iff, List.any_eq_true] at h1
      exact fun hacc => h1 ⟨r, hr, hacc⟩
    exact (Registry.round_eq_of_no_accepts rs a hno).symm

def Registry.saturate (rs : List Rule) (a : Alternative p) : Nat → Alternative p
  | 0 => a
  | fuel + 1 =>
    let b := round rs a
    if b.output.dag = a.output.dag then a else saturate rs b fuel

/-- Reference fuelled saturation running `fuel` full rounds without early termination. -/
def Registry.saturateFuel (rs : List Rule) (a : Alternative p) : Nat → Alternative p
  | 0 => a
  | fuel + 1 => round rs (saturateFuel rs a fuel)

/-- A certified alternative is stable under `rs` when one full round leaves its DAG unchanged. -/
def Registry.IsStableRound (rs : List Rule) (a : Alternative p) : Prop :=
  (round rs a).output.dag = a.output.dag

instance (rs : List Rule) (a : Alternative p) : Decidable (Registry.IsStableRound rs a) :=
  inferInstanceAs (Decidable ((Registry.round rs a).output.dag = a.output.dag))

theorem Registry.round_eq_of_stable (rs : List Rule) (a : Alternative p)
    (h : IsStableRound rs a) : round rs a = a :=
  Alternative.ext h

theorem Registry.saturateFuel_round_comm (rs : List Rule) (a : Alternative p) (n : Nat) :
    saturateFuel rs (round rs a) n = round rs (saturateFuel rs a n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [saturateFuel, ih]

theorem Registry.saturateFuel_succ_left (rs : List Rule) (a : Alternative p) (n : Nat) :
    saturateFuel rs a (n + 1) = saturateFuel rs (round rs a) n :=
  (saturateFuel_round_comm rs a n).symm

theorem Registry.saturateFuel_fixed (rs : List Rule) (a : Alternative p)
    (h : IsStableRound rs a) (n : Nat) :
    saturateFuel rs a n = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [saturateFuel, ih, round_eq_of_stable rs a h]

theorem Registry.saturate_eq_fuel (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    saturate rs a fuel = saturateFuel rs a fuel := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    simp only [saturate]
    split
    · next h => exact (saturateFuel_fixed rs a h (fuel + 1)).symm
    · rw [ih, saturateFuel_round_comm, saturateFuel]

theorem Registry.stable (rs : List Rule) (a : Alternative p)
    (h : (round rs a).output.dag = a.output.dag) (fuel : Nat) :
    saturate rs a fuel = a := by
  cases fuel <;> simp [saturate, h]

theorem Registry.saturate_stable (rs : List Rule) (a : Alternative p)
    {k m : Nat} (h : IsStableRound rs (saturate rs a k)) (hkm : k ≤ m) :
    saturate rs a m = saturate rs a k := by
  have hm : k + (m - k) = m := Nat.add_sub_of_le hkm
  simp only [saturate_eq_fuel] at h ⊢
  have hadd : ∀ u v, saturateFuel rs a (u + v) = saturateFuel rs (saturateFuel rs a u) v := by
    intro u v
    induction v with
    | zero => rfl
    | succ v ih => rw [Nat.add_succ, saturateFuel, ih, saturateFuel]
  rw [← hm, hadd, saturateFuel_fixed rs _ h]

/-! ## Certified HEP Stopping Report and Telemetry Counters -/

/-- Distinguishes observing a stable round from exhausting the round budget. -/
inductive StopReason where
  | fixedPoint
  | fuelExhausted
  deriving DecidableEq, Repr, Hashable

/-- Operational counters collected during certified HEP execution. -/
structure HepCounters where
  rulesEvaluated : Nat := 0
  matcherCalls : Nat := 0
  attemptedAlternatives : Nat := 0
  appliedRewrites : Nat := 0
  changedNodes : Nat := 0
  skippedRules : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def HepCounters.add (a b : HepCounters) : HepCounters where
  rulesEvaluated := a.rulesEvaluated + b.rulesEvaluated
  matcherCalls := a.matcherCalls + b.matcherCalls
  attemptedAlternatives := a.attemptedAlternatives + b.attemptedAlternatives
  appliedRewrites := a.appliedRewrites + b.appliedRewrites
  changedNodes := a.changedNodes + b.changedNodes
  skippedRules := a.skippedRules + b.skippedRules

/-- Number of rebuilt prefix nodes between `before` and `after`, using `Transfer.sharedLength`. -/
def changedNodesCount (before after : MultiRoot) : Nat :=
  if before = after then 0
  else after.graph.length - Transfer.sharedLength before.graph after.graph

/-- Certified result of running HEP saturation with stopping reason and counters. -/
structure HepReport (p : CertifiedPlan s) where
  result : Alternative p
  rounds : Nat
  reason : StopReason
  counters : HepCounters

/-- Execute one full round of `rs` while recording matcher calls, attempted alternatives,
and changed nodes. -/
def Registry.roundCounted (rs : List Rule) (a : Alternative p) : Alternative p × HepCounters :=
  rs.foldl (fun (current, cnt) rule =>
    let g := current.output.dag.graph
    let matched := g.any rule.accepts
    let offered := if matched then rule.generate current.output else []
    let next := (offered.map current.thenDo).headD current
    let changed := next.output.dag != current.output.dag
    let stepCnt : HepCounters := {
      rulesEvaluated := 1
      matcherCalls := g.length
      attemptedAlternatives := offered.length
      appliedRewrites := if changed then 1 else 0
      changedNodes := if changed then changedNodesCount current.output.dag next.output.dag else 0
      skippedRules := 0
    }
    (next, cnt.add stepCnt)) (a, {})

theorem Registry.roundCounted_fst (rs : List Rule) (a : Alternative p) :
    (roundCounted rs a).1 = round rs a := by
  have hgen : ∀ (cnt : HepCounters),
      (rs.foldl (fun (current, cnt) rule =>
        let g := current.output.dag.graph
        let matched := g.any rule.accepts
        let offered := if matched then rule.generate current.output else []
        let next := (offered.map current.thenDo).headD current
        let changed := next.output.dag != current.output.dag
        let stepCnt : HepCounters := {
          rulesEvaluated := 1
          matcherCalls := g.length
          attemptedAlternatives := offered.length
          appliedRewrites := if changed then 1 else 0
          changedNodes := if changed then changedNodesCount current.output.dag next.output.dag else 0
          skippedRules := 0
        }
        (next, cnt.add stepCnt)) (a, cnt)).1 = round rs a := by
    induction rs generalizing a with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro cnt
      simp only [List.foldl_cons, round_cons]
      exact ih _ _
  exact hgen {}

/-- Tail-recursive worker for `Registry.saturateReport`. -/
def Registry.saturateReportAux (rs : List Rule) (done : Nat) (acc : HepCounters)
    (a : Alternative p) : Nat → HepReport p
  | 0 => { result := a, rounds := done, reason := .fuelExhausted, counters := acc }
  | fuel + 1 =>
    let (b, stepCnt) := roundCounted rs a
    let acc' := acc.add stepCnt
    if b.output.dag = a.output.dag then
      { result := a, rounds := done + 1, reason := .fixedPoint, counters := acc' }
    else
      saturateReportAux rs (done + 1) acc' b fuel

/-- Execute certified HEP saturation with early stopping, reporting stop reason and counters. -/
def Registry.saturateReport (rs : List Rule) (a : Alternative p) (fuel : Nat) : HepReport p :=
  saturateReportAux rs 0 {} a fuel

private theorem HepCounters.add_assoc (a b c : HepCounters) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp [HepCounters.add, Nat.add_assoc]

private theorem HepCounters.zero_add (a : HepCounters) :
    ({} : HepCounters).add a = a := by
  cases a
  simp [HepCounters.add]

private theorem Registry.saturateReportAux_shift (rs : List Rule) (done k : Nat)
    (acc shift : HepCounters) (a : Alternative p) (fuel : Nat) :
    saturateReportAux rs (done + k) (shift.add acc) a fuel =
      let rep := saturateReportAux rs done acc a fuel
      { rep with rounds := rep.rounds + k, counters := shift.add rep.counters } := by
  induction fuel generalizing done acc a with
  | zero => rfl
  | succ fuel ih =>
    simp only [saturateReportAux]
    split
    · simp only [Nat.add_right_comm, HepCounters.add_assoc]
    · have h1 : done + k + 1 = (done + 1) + k := by omega
      rw [h1, HepCounters.add_assoc]
      exact ih (done + 1) (acc.add (roundCounted rs a).2) (roundCounted rs a).1

theorem Registry.saturateReport_zero (rs : List Rule) (a : Alternative p) :
    saturateReport rs a 0 = { result := a, rounds := 0, reason := .fuelExhausted, counters := {} } := rfl

theorem Registry.saturateReport_succ (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    saturateReport rs a (fuel + 1) =
      let (b, stepCnt) := roundCounted rs a
      if b.output.dag = a.output.dag then
        { result := a, rounds := 1, reason := .fixedPoint, counters := stepCnt }
      else
        let rep := saturateReport rs b fuel
        { rep with rounds := rep.rounds + 1, counters := stepCnt.add rep.counters } := by
  simp only [saturateReport, saturateReportAux, HepCounters.zero_add]
  split
  · rfl
  · have h := saturateReportAux_shift rs 0 1 {} (roundCounted rs a).2 (roundCounted rs a).1 fuel
    simpa [HepCounters.zero_add, saturateReport] using h

theorem Registry.saturateReport_result_eq_saturate (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (saturateReport rs a fuel).result = saturate rs a fuel := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    rw [saturateReport_succ, saturate]
    dsimp only
    rw [roundCounted_fst]
    split
    · rfl
    · exact ih (round rs a)

theorem Registry.saturateReport_result_eq_fuel (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (saturateReport rs a fuel).result = saturateFuel rs a fuel :=
  (saturateReport_result_eq_saturate rs a fuel).trans (saturate_eq_fuel rs a fuel)

theorem Registry.saturateReport_rounds_le (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    (saturateReport rs a fuel).rounds ≤ fuel := by
  induction fuel generalizing a with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [saturateReport_succ]
    dsimp only
    split
    · exact Nat.succ_le_succ (Nat.zero_le fuel)
    · exact Nat.succ_le_succ (ih (roundCounted rs a).1)

theorem Registry.saturateReport_fixedPoint_spec (rs : List Rule) (a : Alternative p) (fuel : Nat)
    (h : (saturateReport rs a fuel).reason = .fixedPoint) :
    IsStableRound rs (saturateReport rs a fuel).result ∧
      1 ≤ (saturateReport rs a fuel).rounds ∧
      (saturateReport rs a fuel).result = saturateFuel rs a ((saturateReport rs a fuel).rounds - 1) := by
  induction fuel generalizing a with
  | zero => cases h
  | succ fuel ih =>
    rw [saturateReport_succ] at h ⊢
    dsimp only at h ⊢
    rw [roundCounted_fst] at h ⊢
    by_cases hfp : (round rs a).output.dag = a.output.dag
    · simp [hfp, IsStableRound, saturateFuel]
    · simp only [if_neg hfp] at h ⊢
      obtain ⟨hstab, hpos, hprev⟩ := ih (round rs a) h
      refine ⟨hstab, by omega, ?_⟩
      have hsub : (saturateReport rs (round rs a) fuel).rounds + 1 - 1 =
          ((saturateReport rs (round rs a) fuel).rounds - 1) + 1 := by omega
      rw [hsub, saturateFuel_succ_left]
      exact hprev

/-- A fixed-point report implies a stable round and unchanged scheduled output for any further fuel. -/
theorem Registry.saturateReport_fixedPoint_stable (rs : List Rule) (a : Alternative p) (fuel : Nat)
    (h : (saturateReport rs a fuel).reason = .fixedPoint) (k : Nat) :
    saturate rs (saturateReport rs a fuel).result k = (saturateReport rs a fuel).result :=
  stable rs _ (saturateReport_fixedPoint_spec rs a fuel h).1 k

theorem Registry.saturateReport_fixedPoint_extra_fuel (rs : List Rule) (a : Alternative p)
    (fuel m : Nat) (h : (saturateReport rs a fuel).reason = .fixedPoint)
    (hm : (saturateReport rs a fuel).rounds ≤ m) :
    saturateReport rs a m = saturateReport rs a fuel := by
  induction fuel generalizing a m with
  | zero => cases h
  | succ fuel ih =>
    rw [saturateReport_succ] at h hm ⊢
    dsimp only at h hm ⊢
    by_cases hfp : (roundCounted rs a).1.output.dag = a.output.dag
    · simp only [if_pos hfp] at hm ⊢
      cases m with
      | zero => omega
      | succ m' =>
        rw [saturateReport_succ]
        simp [hfp]
    · simp only [if_neg hfp] at h hm ⊢
      cases m with
      | zero => omega
      | succ m' =>
        rw [saturateReport_succ]
        dsimp only
        simp only [if_neg hfp]
        have hsub := ih (roundCounted rs a).1 m' h (by omega)
        rw [hsub]

theorem Registry.saturateReport_fuelExhausted_spec (rs : List Rule) (a : Alternative p) (fuel : Nat)
    (h : (saturateReport rs a fuel).reason = .fuelExhausted) :
    (saturateReport rs a fuel).rounds = fuel ∧
      ∀ i < fuel, ¬ IsStableRound rs (saturateFuel rs a i) := by
  induction fuel generalizing a with
  | zero => exact ⟨rfl, fun i hi => by omega⟩
  | succ fuel ih =>
    rw [saturateReport_succ] at h ⊢
    dsimp only at h ⊢
    rw [roundCounted_fst] at h ⊢
    by_cases hfp : (round rs a).output.dag = a.output.dag
    · simp [hfp] at h
    · simp only [if_neg hfp] at h ⊢
      obtain ⟨hr, hall⟩ := ih (round rs a) h
      refine ⟨by omega, ?_⟩
      intro i hi
      cases i with
      | zero => exact hfp
      | succ i' =>
        rw [saturateFuel_succ_left]
        exact hall i' (by omega)

theorem Registry.saturateReport_reason_fixedPoint_iff (rs : List Rule) (a : Alternative p)
    (fuel : Nat) :
    (saturateReport rs a fuel).reason = .fixedPoint ↔
      ∃ k < fuel, IsStableRound rs (saturateFuel rs a k) := by
  constructor
  · intro h
    obtain ⟨hstab, hpos, hprev⟩ := saturateReport_fixedPoint_spec rs a fuel h
    have hle := saturateReport_rounds_le rs a fuel
    refine ⟨(saturateReport rs a fuel).rounds - 1, by omega, ?_⟩
    rw [← hprev]
    exact hstab
  · rintro ⟨k, hk, hstab⟩
    cases h : (saturateReport rs a fuel).reason with
    | fixedPoint => rfl
    | fuelExhausted =>
      exact False.elim ((saturateReport_fuelExhausted_spec rs a fuel h).2 k hk hstab)

/-! ## Per-Step Root Preservation and Measure-Bounded Termination -/

/-- Every single HEP rule step preserves all root bags, root count, and schemas. -/
theorem Rule.follow_headD_preserves_roots (r : Rule) (a : Alternative p) :
    Refines (fun db => db.Conforms s) .bag ((r.follow a).headD a).output.dag a.output.dag ∧
    ((r.follow a).headD a).output.dag.roots.length = a.output.dag.roots.length ∧
    ((r.follow a).headD a).output.schemas = a.output.schemas := by
  let b := (r.follow a).headD a
  refine ⟨b.preserves.trans a.preserves.symm,
    b.roots_length_eq.trans a.roots_length_eq.symm,
    b.schemaEq.trans a.schemaEq.symm⟩

/-- Every full HEP round preserves all root bags, root count, and schemas. -/
theorem Registry.round_preserves_roots (rs : List Rule) (a : Alternative p) :
    Refines (fun db => db.Conforms s) .bag (round rs a).output.dag a.output.dag ∧
    (round rs a).output.dag.roots.length = a.output.dag.roots.length ∧
    (round rs a).output.schemas = a.output.schemas := by
  let b := round rs a
  refine ⟨b.preserves.trans a.preserves.symm,
    b.roots_length_eq.trans a.roots_length_eq.symm,
    b.schemaEq.trans a.schemaEq.symm⟩

/-- Fuelled HEP saturation preserves all root bags, root count, and schemas. -/
theorem Registry.saturate_preserves_roots (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    Refines (fun db => db.Conforms s) .bag (saturate rs a fuel).output.dag a.output.dag ∧
    (saturate rs a fuel).output.dag.roots.length = a.output.dag.roots.length ∧
    (saturate rs a fuel).output.schemas = a.output.schemas := by
  let b := saturate rs a fuel
  refine ⟨b.preserves.trans a.preserves.symm,
    b.roots_length_eq.trans a.roots_length_eq.symm,
    b.schemaEq.trans a.schemaEq.symm⟩

/-- Reported HEP saturation preserves all root bags, root count, and schemas. -/
theorem Registry.saturateReport_preserves_roots (rs : List Rule) (a : Alternative p) (fuel : Nat) :
    Refines (fun db => db.Conforms s) .bag (saturateReport rs a fuel).result.output.dag a.output.dag ∧
    (saturateReport rs a fuel).result.output.dag.roots.length = a.output.dag.roots.length ∧
    (saturateReport rs a fuel).result.output.schemas = a.output.schemas := by
  rw [saturateReport_result_eq_saturate]
  exact saturate_preserves_roots rs a fuel

/-- Measure-bounded termination for certified HEP: if a non-negative rank `μ : MultiRoot → Nat`
strictly decreases on every non-fixed-point round, then any fuel strictly greater than
`μ a.output.dag` terminates at `.fixedPoint` within at most `μ a.output.dag + 1` rounds.
Without such a decreasing rank (e.g. oscillating rules), structural recursion terminates by
strictly decreasing `fuel : Nat` with `rounds ≤ fuel`. -/
theorem Registry.saturateReport_terminates_of_measure (rs : List Rule) (a : Alternative p)
    (μ : MultiRoot → Nat)
    (hdec : ∀ b : Alternative p, (round rs b).output.dag ≠ b.output.dag →
      μ (round rs b).output.dag < μ b.output.dag)
    (fuel : Nat) (hfuel : μ a.output.dag < fuel) :
    (saturateReport rs a fuel).reason = .fixedPoint ∧
    (saturateReport rs a fuel).rounds ≤ μ a.output.dag + 1 := by
  induction fuel generalizing a with
  | zero => exact absurd hfuel (Nat.not_lt_zero _)
  | succ fuel ih =>
    rw [saturateReport_succ]
    dsimp only
    rw [roundCounted_fst]
    by_cases hfp : (round rs a).output.dag = a.output.dag
    · simp [hfp]
    · simp only [if_neg hfp]
      have hlt : μ (round rs a).output.dag < μ a.output.dag := hdec a hfp
      obtain ⟨hreason, hrounds⟩ := ih (round rs a) (by omega)
      exact ⟨hreason, by omega⟩

end SummonDB.DAG
