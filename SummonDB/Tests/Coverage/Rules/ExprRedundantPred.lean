import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
`expr.redundant-pred`: redundant predicate removal.

The production implementation confirmed in `SummonDB/Rules/Predicate/Filter.lean` is
`Pred.dropRedundant`, which deletes conjuncts that are `.const true` or implied (by
`Pred.conjunctImplies` / `Pred.rangeImplies`) by a sibling conjunct.  It is invoked from
`Pred.reduceFilter`, which is the acceptance hook of `DAG.filterReduction` and therefore the
predicate half of `DAG.scalarReduction`.  `DAG.scalarNormalizeLocal` is
`DAG.filterReduction.localRule`, and its pass `DAG.scalarNormalize` is the rule body of the
registered rule `"scalar.normalize"` (`normalizationRules`).

-- GAP: no registered rule id spells the topic as `expr.redundant-pred`; the closest real
-- registered rule carrying this rewrite end to end is `"scalar.normalize"`, which is what the
-- optimizer is exercised with below.
-/

namespace SummonDB.Tests.Coverage.ExprRedundantPred
open DAG Verification

/-! ## Predicates under test -/

private def c0 : Expr := .col 0
private def c1 : Expr := .col 1
private def paid : Pred := .eq c0 (.lit (.text "paid"))
private def paidComm : Pred := .eq (.lit (.text "paid")) c0
private def gt100 : Pred := .gt c1 (.lit (.num 100))
private def gt0 : Pred := .gt c1 (.lit (.num 0))

/-- `amount > 0 AND amount > 100 AND status = paid AND paid = status`. -/
private def pRedundant : Pred :=
  .and (.and gt0 gt100) (.and paid paidComm)

/-- What the redundant conjuncts collapse to: `amount > 100 AND status = paid`. -/
private def pCanonical : Pred := .and gt100 paidComm

/-- Duplicate-only redundancy, used for the `dropRedundant` substitution check. -/
private def pDup : Pred := .and (.and paid paid) (.const true)

private def pDupExpected : Pred := paid

/-! ## Registered implementation -/

private def rules := normalizationRules.filter (·.id == "scalar.normalize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

/-- Three roots, one shared scan: redundant filter repeated across roots `0` and `2`,
with raw scan at root `1`. -/
private def input : MultiRoot :=
  ⟨[.filter pRedundant 0, .scan "orders"], [0, 1, 0]⟩

private def rewritten : MultiRoot :=
  ⟨[.filter (.and gt100 paid) 0, .scan "orders"], [0, 1, 0]⟩

private def data : DB := fun name =>
  if name == "orders" then
    [[.text "paid", .num 200], [.null, .num 300], [.text "paid", .num 50],
     [.text "paid", .num 200], [.text "paid", .num 200], [.text "open", .num 900]]
  else []

private def expected : Table :=
  [[.text "paid", .num 200], [.text "paid", .num 200], [.text "paid", .num 200]]

private def sources : Schemas := fun _ => some [.scalar .text, .number]

private def expectedSchemas : Option (List Schema) :=
  some [[.scalar .text, .number], [.scalar .text, .number], [.scalar .text, .number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["scalar.normalize"] }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem registered : "scalar.normalize" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Soundness: the rewrite preserves predicate truth for every row -/

theorem redundant_test (r : Row) :
    test (Pred.ofConjuncts (Pred.dropRedundant [] pRedundant.conjuncts)) r =
      test pRedundant r := by
  rw [Pred.test_ofConjuncts, Pred.dropRedundant_test]
  simp [pRedundant, gt0, gt100, paid, paidComm, Pred.conjuncts, Pred.dropRedundant,
    Pred.conjunctImplies, test_and, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

/-- `Pred.dropRedundant` on the conjunct list of the example drops exactly the implied and
duplicate conjuncts, and the rebuilt conjunction is the canonical one. -/
theorem dropRedundant_shape :
    Pred.dropRedundant [] pRedundant.conjuncts = pCanonical.conjuncts ∧
    Pred.ofConjuncts (Pred.dropRedundant [] pRedundant.conjuncts) = pCanonical ∧
    Pred.dropRedundant [] pDup.conjuncts = pDupExpected.conjuncts ∧
    Pred.conjunctImplies gt100 gt0 = true ∧
    Pred.conjunctImplies paid paidComm = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Conjunct-level implication is what removes the conjuncts: `amount > 100 ⊢ amount > 0`
and `status = paid ⊢ paid = status`, in filter context (NULL rows are rejected either way). -/
theorem redundant_implied (r : Row) (h : test pCanonical r = true) :
    test gt0 r = true ∧ test paidComm r = true := by
  simp only [pCanonical, test_and, Bool.and_eq_true] at h
  exact ⟨Pred.conjunctImplies_sound gt100 gt0 r (by decide) h.1,
    h.2⟩

/-! ## Soundness of the registered end-to-end rewrite -/

theorem sound :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (scalarNormalize.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => scalarNormalize.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## All-database equivalence of the pass, and typedness of both plans -/

theorem naive_equivalence (m : MultiRoot) (db : DB) :
    (scalarNormalize.run m).eval db = m.eval db :=
  scalarNormalize.preserves db m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    input.validate sources == expectedSchemas ∧
    rewritten.validate sources == expectedSchemas := by
  exact ⟨rfl, rfl⟩

/-! ## Executable optimizer checks -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == rewritten else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == [expected, data "orders", expected] &&
    r.plan.validate sources == expectedSchemas

#guard (data "orders").length == 6
#guard (MultiRoot.step scalarNormalize input) == rewritten
#guard (MultiRoot.step scalarNormalize input).validate sources == expectedSchemas
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- A non-redundant predicate must survive: `amount > 100 AND status = 'paid'` keeps both conjuncts.
#guard Pred.dropRedundant [] [gt100, paid] == [gt100, paid]
-- An implied conjunct *is* removed, and so is a literal `TRUE`.
#guard Pred.dropRedundant [] [gt100, gt0] == [gt100]
#guard Pred.dropRedundant [] [paid, .const true] == [paid]
-- Empty conjunction list stays empty, and `dropRedundant` never invents rows.
#guard Pred.dropRedundant [] ([] : List Pred) == []
#guard Pred.ofConjuncts (Pred.dropRedundant [] ([] : List Pred)) == .const true

def evidence : Evidence :=
  ⟨"expr.redundant-pred", ``Pred.dropRedundant, ``sound, ``Optimizer.optimize, ``regression,
   "Redundant conjunct removal in filter context: duplicate and implied conjuncts across duplicate roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprRedundantPred
