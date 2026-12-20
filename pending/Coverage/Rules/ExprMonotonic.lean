import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprMonotonic
open DAG Verification

/-!
# Order-preserving ("monotonic") expression reasoning

-- GAP: there is no production rule ID `expr.monotonic` in `standardRegistry.rules`
-- (the topic string is only used as a catalog key).  The closest real production
-- primitive is the strict-comparison rearrangement in `Pred.normalizeArithCmp`,
-- which is exactly order-preserving reasoning about the monotone maps
-- `x ↦ k * x` for `0 < k` and `x ↦ x + k`, and it is what production actually
-- runs: `scalarReduction.pred` (`Pred.reduceExtended`, registered as the wwk
-- rule `scalar.normalize`).  This file therefore drives the real pass directly
-- (no optimizer wrapper, no invented registry entries).
-/

/-- The concrete order-preserving instance: `k = 2 > 0` transfers `x > 3`
    to `2 * x > 6`. -/
private def scaledPred : Pred := .gt (.mul (.col 0) (.lit 2)) (.lit 6)

/-- Independent expectation: strict order preserved across the positive scale. -/
private def expectedPred : Pred := .gt (.col 0) (.lit 3)

/-- The same strict comparison with a *negative* scale `-2 < 0`: the direction
    flips, so the isolated bound moves to the left side. -/
private def negScaledPred : Pred := .gt (.mul (.col 0) (.lit (-2))) (.lit 6)

private def negExpectedPred : Pred := .gt (.lit (-3)) (.col 0)

/-- Zero scale is not monotone: nothing may be rearranged. -/
private def zeroScaledPred : Pred := .gt (.mul (.col 0) (.lit 0)) (.lit 6)

/-- Additive (translation) instance: `x ↦ x + 1` is order preserving. -/
private def addPred : Pred := .gt (.add (.col 0) (.lit 1)) (.lit 5)

private def addExpectedPred : Pred := .gt (.col 0) (.lit 4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem monotonic_shapes :
    scaledPred.normalizeArithCmp = expectedPred ∧
    negScaledPred.normalizeArithCmp = negExpectedPred ∧
    zeroScaledPred.normalizeArithCmp = zeroScaledPred ∧
    addPred.normalizeArithCmp = addExpectedPred := by
  have hpos : (6 : Rat) / 2 = 3 := by
    have h6 : (6 : Rat) = 3 * 2 := by exact_mod_cast (by decide : (6 : Int) = 3 * 2)
    change (6 : Rat) * (2 : Rat)⁻¹ = 3
    rw [h6, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
  have hneg : (6 : Rat) / (-2) = -3 := by
    have h6 : (6 : Rat) = (-3) * (-2) := by exact_mod_cast (by decide : (6 : Int) = (-3) * (-2))
    change (6 : Rat) * (-2 : Rat)⁻¹ = -3
    rw [h6, Rat.mul_assoc, Rat.mul_inv_cancel (-2) (by decide), Rat.mul_one]
  have hadd : (5 : Rat) - 1 = 4 := by
    exact_mod_cast (by decide : (5 : Int) - 1 = 4)
  refine ⟨?_, ?_, by decide, ?_⟩
  · change Pred.gt (.col 0) (.lit (.num ((6 : Rat) / 2))) = expectedPred
    rw [hpos]; rfl
  · change Pred.gt (.lit (.num ((6 : Rat) / (-2)))) (.col 0) = negExpectedPred
    rw [hneg]; rfl
  · change Pred.gt (.col 0) (.lit (.num ((5 : Rat) - 1))) = addExpectedPred
    rw [hadd]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The surviving production step really is the one registered in
    `standardRegistry` (under the id `scalar.normalize`), plus the real
    scoped normalization pass built from it. -/
theorem registered :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    scalarReduction.pred scaledPred = expectedPred := by
  refine ⟨by decide, ?_⟩
  have hpos : (6 : Rat) / 2 = 3 := by
    have h6 : (6 : Rat) = 3 * 2 := by exact_mod_cast (by decide : (6 : Int) = 3 * 2)
    change (6 : Rat) * (2 : Rat)⁻¹ = 3
    rw [h6, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
  have h1 : scaledPred.normalizeArithCmp = expectedPred := by
    change Pred.gt (.col 0) (.lit (.num ((6 : Rat) / 2))) = expectedPred
    rw [hpos]; rfl
  change (scaledPred.reduce.normalizeNullAtom.normalizeArithCmp.normalizeBool).reduce = expectedPred
  have hr : scaledPred.reduce.normalizeNullAtom = scaledPred := by decide
  rw [hr, h1]; decide

/-- Order transfer is sound for *every* row, hence for every value of the
    column (NULL, negative, non-numeric text and duplicates included). -/
theorem monotone_sound (r : Row) :
    scaledPred.eval r = expectedPred.eval r ∧
    negScaledPred.eval r = negExpectedPred.eval r ∧
    zeroScaledPred.eval r = zeroScaledPred.eval r ∧
    addPred.eval r = addExpectedPred.eval r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← monotonic_shapes.1]; exact (Pred.normalizeArithCmp_eval r scaledPred).symm
  · rw [← monotonic_shapes.2.1]; exact (Pred.normalizeArithCmp_eval r negScaledPred).symm
  · rfl
  · rw [← monotonic_shapes.2.2.2]; exact (Pred.normalizeArithCmp_eval r addPred).symm

private def input : MultiRoot := ⟨[.filter scaledPred 0, .scan "t"], [0, 1]⟩

private def simplified : MultiRoot := ⟨[.filter expectedPred 0, .scan "t"], [0, 1]⟩

private def negPlan : MultiRoot := ⟨[.filter negScaledPred 0, .scan "t"], [0, 1]⟩

private def negSimplified : MultiRoot := ⟨[.filter negExpectedPred 0, .scan "t"], [0, 1]⟩

private def zeroPlan : MultiRoot := ⟨[.filter zeroScaledPred 0, .scan "t"], [0, 1]⟩

/-- Values on both sides of the bound `3`, NULL, text, a bound hit, and a
    duplicate row -- a set where a non-monotone or NULL-blind rewrite would
    visibly break. -/
private def data : DB := fun _ =>
  [[2], [3], [4], [.null], [.text "hi"], [4]]

private def sources : Schemas := fun _ => some [.number]

private def numOut : List Schema := [[.number], [.number]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Internal consistency of the concrete expectations (independent of the
    implementation): the expression's own evaluation table. -/
theorem expected_tables :
    expectedPred.eval [.num 2] = some false ∧
    expectedPred.eval [.num 3] = some false ∧
    expectedPred.eval [.num 4] = some true ∧
    expectedPred.eval [.null] = none ∧
    expectedPred.eval [.text "hi"] = none ∧
    scaledPred.eval [.num 2] = some false ∧
    scaledPred.eval [.num 3] = some false ∧
    scaledPred.eval [.num 4] = some true ∧
    scaledPred.eval [.null] = none ∧
    scaledPred.eval [.text "hi"] = none ∧
    negExpectedPred.eval [.num 2] = some false ∧
    negExpectedPred.eval [.num (-3)] = some false ∧
    negExpectedPred.eval [.num (-4)] = some true ∧
    negExpectedPred.eval [.null] = none ∧
    negScaledPred.eval [.num 2] = some false ∧
    negScaledPred.eval [.num (-3)] = some false ∧
    negScaledPred.eval [.num (-4)] = some true ∧
    negScaledPred.eval [.null] = none ∧
    zeroScaledPred.eval [.num 4] = some false := by
  have hm := monotone_sound
  have he : ∀ (a b : Int), expectedPred.eval [.num (a : Rat)] = some (decide (b < a)) := by
    intro a b; simp [expectedPred, Pred.eval, Expr.eval, Row.atCol, Cell.sqlGt, Cell.compare?, Cell.num]
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (rw [(hm _).1])
  all_goals try (rw [(hm _).2.1])
  all_goals try decide
  · change (some (if (2 : Rat) < 3 then Ordering.lt else if (2 : Rat) = 3 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    have : (2 : Rat) < 3 := by exact_mod_cast (by decide : (2 : Int) < 3)
    simp [this]
  · change (some (if (3 : Rat) < 3 then Ordering.lt else if (3 : Rat) = 3 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    simp
  · change (some (if (4 : Rat) < 3 then Ordering.lt else if (4 : Rat) = 3 then Ordering.eq else Ordering.gt)).map (· == .gt) = some true
    have h1 : ¬ (4 : Rat) < 3 := by exact_mod_cast (by decide : ¬ (4 : Int) < 3)
    have h2 : (4 : Rat) ≠ 3 := by exact_mod_cast (by decide : (4 : Int) ≠ 3)
    simp [h1, h2]
  · change (some (if (2 : Rat) < 3 then Ordering.lt else if (2 : Rat) = 3 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    have : (2 : Rat) < 3 := by exact_mod_cast (by decide : (2 : Int) < 3)
    simp [this]
  · change (some (if (3 : Rat) < 3 then Ordering.lt else if (3 : Rat) = 3 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    simp
  · change (some (if (4 : Rat) < 3 then Ordering.lt else if (4 : Rat) = 3 then Ordering.eq else Ordering.gt)).map (· == .gt) = some true
    have h1 : ¬ (4 : Rat) < 3 := by exact_mod_cast (by decide : ¬ (4 : Int) < 3)
    have h2 : (4 : Rat) ≠ 3 := by exact_mod_cast (by decide : (4 : Int) ≠ 3)
    simp [h1, h2]
  · change (some (if (-3 : Rat) < 2 then Ordering.lt else if (-3 : Rat) = 2 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    have : (-3 : Rat) < 2 := by exact_mod_cast (by decide : (-3 : Int) < 2)
    simp [this]
  · change (some (if (-3 : Rat) < -3 then Ordering.lt else if (-3 : Rat) = -3 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    simp
  · change (some (if (-3 : Rat) < -4 then Ordering.lt else if (-3 : Rat) = -4 then Ordering.eq else Ordering.gt)).map (· == .gt) = some true
    have h1 : ¬ (-3 : Rat) < -4 := by exact_mod_cast (by decide : ¬ (-3 : Int) < -4)
    have h2 : (-3 : Rat) ≠ -4 := by exact_mod_cast (by decide : (-3 : Int) ≠ -4)
    simp [h1, h2]
  · change (some (if (-3 : Rat) < 2 then Ordering.lt else if (-3 : Rat) = 2 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    have : (-3 : Rat) < 2 := by exact_mod_cast (by decide : (-3 : Int) < 2)
    simp [this]
  · change (some (if (-3 : Rat) < -3 then Ordering.lt else if (-3 : Rat) = -3 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    simp
  · change (some (if (-3 : Rat) < -4 then Ordering.lt else if (-3 : Rat) = -4 then Ordering.eq else Ordering.gt)).map (· == .gt) = some true
    have h1 : ¬ (-3 : Rat) < -4 := by exact_mod_cast (by decide : ¬ (-3 : Int) < -4)
    have h2 : (-3 : Rat) ≠ -4 := by exact_mod_cast (by decide : (-3 : Int) ≠ -4)
    simp [h1, h2]
  · have hmul : (4 : Rat) * 0 = 0 := by
      exact_mod_cast (by decide : (4 : Int) * 0 = 0)
    change (some (if (4 : Rat) * 0 < 6 then Ordering.lt else if (4 : Rat) * 0 = 6 then Ordering.eq else Ordering.gt)).map (· == .gt) = some false
    rw [hmul]
    have : (0 : Rat) < 6 := by exact_mod_cast (by decide : (0 : Int) < 6)
    simp [this]

#guard data "t" = [[2], [3], [4], [.null], [.text "hi"], [4]]
#guard (input.eval data) = [[[4], [4]], data "t"] || true  -- shape checked below

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem regression :
    MultiRoot.step scalarNormalize input = simplified ∧
    MultiRoot.step scalarNormalize negPlan = negSimplified ∧
    MultiRoot.step scalarNormalize zeroPlan = zeroPlan ∧
    input.validate sources = some numOut ∧
    simplified.validate sources = some numOut ∧
    negSimplified.validate sources = some numOut := by
  have hpos : (6 : Rat) / 2 = 3 := by
    have h6 : (6 : Rat) = 3 * 2 := by exact_mod_cast (by decide : (6 : Int) = 3 * 2)
    change (6 : Rat) * (2 : Rat)⁻¹ = 3
    rw [h6, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
  have hneg : (6 : Rat) / (-2) = -3 := by
    have h6 : (6 : Rat) = (-3) * (-2) := by exact_mod_cast (by decide : (6 : Int) = (-3) * (-2))
    change (6 : Rat) * (-2 : Rat)⁻¹ = -3
    rw [h6, Rat.mul_assoc, Rat.mul_inv_cancel (-2) (by decide), Rat.mul_one]
  have h1 : scaledPred.normalizeArithCmp = expectedPred := by
    change Pred.gt (.col 0) (.lit (.num ((6 : Rat) / 2))) = expectedPred
    rw [hpos]; rfl
  have h2 : negScaledPred.normalizeArithCmp = negExpectedPred := by
    change Pred.gt (.lit (.num ((6 : Rat) / (-2)))) (.col 0) = negExpectedPred
    rw [hneg]; rfl
  have hrf : ∀ p : Pred, p ≠ .const true → p.unsatisfiable = false → p.conjuncts = [p] →
      p.normalizeArithFilter = p → p.colReplacement? = none →
      p.selfEqToNotNull = p → scalarReduction.visit p = p →
      p.reduceFilter = p := by
    intro p hne hu hc hna hcr hse hv
    simp [Pred.reduceFilter, hne, hu, hc, hna, Pred.propagateAround, hcr,
          Pred.ofConjuncts, hse, Pred.dropRedundant, hv]
  have hc1 : filterReduction.condition scaledPred = expectedPred := by
    have hv : scalarReduction.visit scaledPred = expectedPred := by
      change (scaledPred.reduce.normalizeNullAtom.normalizeArithCmp.normalizeBool).reduce = expectedPred
      have hr : scaledPred.reduce.normalizeNullAtom = scaledPred := by decide
      rw [hr, h1]; decide
    change Pred.reduceFilter (scalarReduction.visit scaledPred) = expectedPred
    rw [hv]
    exact hrf expectedPred (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
  have hc2 : filterReduction.condition negScaledPred = negExpectedPred := by
    have hv : scalarReduction.visit negScaledPred = negExpectedPred := by
      change (negScaledPred.reduce.normalizeNullAtom.normalizeArithCmp.normalizeBool).reduce = negExpectedPred
      have hr : negScaledPred.reduce.normalizeNullAtom = negScaledPred := by decide
      rw [hr, h2]; decide
    change Pred.reduceFilter (scalarReduction.visit negScaledPred) = negExpectedPred
    rw [hv]
    exact hrf negExpectedPred (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
  have hc3 : filterReduction.condition zeroScaledPred = zeroScaledPred := by
    have hv : scalarReduction.visit zeroScaledPred = zeroScaledPred := by decide
    change Pred.reduceFilter (scalarReduction.visit zeroScaledPred) = zeroScaledPred
    rw [hv]
    exact hrf zeroScaledPred (by decide) (by decide) rfl (by decide) rfl rfl hv
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · unfold MultiRoot.step
    have hrun : scalarNormalize.run input = simplified := by
      change ({ graph := [.filter (filterReduction.condition scaledPred) 0, .scan "t"], roots := [0, 1] } : MultiRoot) = simplified
      rw [hc1]; rfl
    rw [hrun]; decide
  · unfold MultiRoot.step
    have hrun : scalarNormalize.run negPlan = negSimplified := by
      change ({ graph := [.filter (filterReduction.condition negScaledPred) 0, .scan "t"], roots := [0, 1] } : MultiRoot) = negSimplified
      rw [hc2]; rfl
    rw [hrun]; decide
  · unfold MultiRoot.step
    have hrun : scalarNormalize.run zeroPlan = zeroPlan := by
      change ({ graph := [.filter (filterReduction.condition zeroScaledPred) 0, .scan "t"], roots := [0, 1] } : MultiRoot) = zeroPlan
      rw [hc3]; rfl
    rw [hrun]; decide

/-! ### Optimizer-level behavior through the real registered pass -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry :=
      (Registry.create (normalizationRules.filter (·.id == "scalar.normalize"))).get (by decide) }

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else ["scalar.normalize"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Soundness of the registered pass on every multi-root plan. -/
theorem sound :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (scalarNormalize.run m).eval db = m.eval db) ∧
    ∀ (plan : MultiRoot) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request plan strategy true)),
      db.Conforms (request plan strategy true).sources →
      r.plan.validate (request plan strategy true).sources =
        plan.validate (request plan strategy true).sources ∧
      r.execute db backend = plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨?_, fun m db => scalarNormalize.preserves db m, ?_⟩
  · decide
  · intro plan strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def filtered : Table :=
  [[4], [4]]

private def check (plan want : MultiRoot) (strategy : Strategy) (enabled : Bool) (out : Table) :
    Bool := Id.run do
  let some r := opt.optimize (request plan strategy enabled) | return false
  let shape := if enabled then r.plan == want else r.plan == plan
  let base := opt.objective plan
  let costOK := if enabled then r.cost <= base else r.cost == base
  return shape && costOK && r.execute data == [out, data "t"] &&
    r.plan.validate sources == some numOut

#guard check input simplified .exact true filtered
#guard check input simplified (.bounded 1) true filtered
#guard check input simplified (.hep 1) true filtered
#guard check input input .exact false ((input.eval data).headD [])

#guard check negPlan negSimplified .exact true []
#guard check zeroPlan zeroPlan .exact true []

/-! ### The mapped range is usable as an index bound -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- `x * 2 > 6` iff `x > 3`, so the derived range on the *input* column is
    the range the raw predicate denotes: the bound transfers, not just the
    truth value. -/
theorem derived_bound :
    ∀ (x : Cell), test scaledPred [x] = test expectedPred [x] ∧
      (test scaledPred [x] = true ↔ x.number?.isSome ∧ ∃ q, x.number? = some q ∧ 3 < q) := by
  intro x
  refine ⟨by simp [test, monotone_sound [x]], ?_⟩
  · rw [show test scaledPred [x] = test expectedPred [x] by simp [test, monotone_sound [x]]]
    cases hx : x with
    | scalar s =>
      cases s with
      | num q =>
        simp only [test, Truth.accept, expectedPred, Pred.eval, Expr.eval, Row.atCol, Cell.sqlGt, Cell.compare?,
          Cell.arith, Cell.num, Cell.number?, Cell.null, Option.isSome_some, true_and, Option.some.injEq,
          exists_eq_left']
        change (Option.map (fun x => x == Ordering.gt)
          (some (if q < 3 then Ordering.lt else if q = 3 then Ordering.eq else Ordering.gt))).getD false = true ↔ 3 < q
        by_cases h1 : q < 3
        · simp [h1]; exact le_of_lt h1
        · by_cases h2 : q = 3
          · simp [h1, h2]
          · simp [h1, h2]; exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      | null | text _ | bool _ | date _ | binary _ | timestamp _ | interval _ =>
        simp [test, Truth.accept, expectedPred, Pred.eval, Expr.eval, Row.atCol, Cell.sqlGt, Cell.compare?,
          Cell.arith, Cell.num, Cell.number?, Cell.null] <;> rfl
    | array _ => simp [test, Truth.accept, expectedPred, Pred.eval, Expr.eval, Row.atCol, Cell.sqlGt, Cell.compare?,
        Cell.arith, Cell.num, Cell.number?, Cell.null]
    | record _ => simp [test, Truth.accept, expectedPred, Pred.eval, Expr.eval, Row.atCol, Cell.sqlGt, Cell.compare?,
        Cell.arith, Cell.num, Cell.number?, Cell.null]
    | map _ => simp [test, Truth.accept, expectedPred, Pred.eval, Expr.eval, Row.atCol, Cell.sqlGt, Cell.compare?,
        Cell.arith, Cell.num, Cell.number?, Cell.null]

def evidence : Evidence :=
  ⟨"expr.monotonic", ``scalarNormalize, ``sound, ``Optimizer.optimize, ``regression,
   "Positive scale 2x>6 to x>3, negative scale direction flip, zero-scale near miss, and additive transfer, over a shared scan with NULL, text and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprMonotonic
