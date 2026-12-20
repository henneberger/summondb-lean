import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprDistinctFromSimplify
open DAG

/-!
# `IS [NOT] DISTINCT FROM` simplification

The topic inventory string `expr.distinct-from-simplify` appears in `SummonDB/Rules/Predicate/NonNull.lean`,
and is implemented by `Pred.simplifyNonNull` and `DAG.nonNullSimplifyRule` (whose rule id is
`scalar.nonnull-simplify`). This test exercises:
  * `Pred.simplifyNonNull` (the exact 3-valued predicate simplifier), and
  * `nonNullSimplifyLocal` / `nonNullSimplify` / `nonNullSimplifyRule` (the certified pass).
-/

/-! ## The production primitive: `Pred.simplifyNonNull` -/

/-- `x IS NOT DISTINCT FROM NULL` is NOT simplified to `x IS NULL` by `Pred.simplifyNonNull`,
because `Cell.null` is not certified non-null by `exprNonNull`. -/
theorem distinctFromNull_not_simplified :
    Pred.simplifyNonNull [0] (.notDistinct (.col 0) (.lit .null)) =
      .notDistinct (.col 0) (.lit .null) ∧
    Pred.simplifyNonNull [1] (.notDistinct (.col 0) (.lit .null)) =
      .notDistinct (.col 0) (.lit .null) := by
  decide

/-- `notDistinct a b` collapses to `a = b` exactly when both operands are certified non-null. -/
theorem nullSafe_comparison_simplification :
    Pred.simplifyNonNull [0, 1] (.notDistinct (.col 0) (.col 1)) =
      .eq (.col 0) (.col 1) ∧
    Pred.simplifyNonNull [0] (.notDistinct (.col 0) (.col 1)) =
      .notDistinct (.col 0) (.col 1) ∧
    Pred.simplifyNonNull [0] (.neg (.notDistinct (.col 0) (.col 1))) =
      .neg (.notDistinct (.col 0) (.col 1)) ∧
    Pred.simplifyNonNull [] (.notDistinct (.col 0) (.lit .null)) =
      .notDistinct (.col 0) (.lit .null) := by
  decide

/-- Negative boundary: without non-null certificates, the simplifier is the identity. -/
theorem no_certificate_no_rewrite :
    Pred.simplifyNonNull [] (.notDistinct (.col 0) (.col 1)) =
      .notDistinct (.col 0) (.col 1) ∧
    Pred.simplifyNonNull [0] (.notDistinct (.lit .null) (.col 0)) =
      .notDistinct (.lit .null) (.col 0) ∧
    Pred.simplifyNonNull [] (.isNull (.col 0)) = .isNull (.col 0) ∧
    Pred.simplifyNonNull [] (.gt (.col 0) (.lit 4)) = .gt (.col 0) (.lit 4) := by
  decide

/-! ## Concrete evaluation evidence over real data -/

private def sources : Schemas :=
  fun
    | "orders" => some [.number, .number]
    | "customers" => some [.number]
    | _ => none

/-- `orders`: nullable `promo_code`, with a `NULL` and a duplicate row. -/
private def data : DB
  | "orders" => [[1, .null], [2, 5], [3, .null], [3, .null], [5, 9]]
  | "customers" => [[1], [2], [.null], [3]]
  | _ => []

/-- `o.promo_code IS DISTINCT FROM NULL` keeps exactly the non-null `promo_code` rows. -/
private def filterNull : MultiRoot :=
  ⟨[.filter (.neg (.notDistinct (.col 1) (.lit .null))) 0, .scan "orders"], [0]⟩

/-- `o.customer_id IS NOT DISTINCT FROM o.promo_code` over `orders`. -/
private def filterDistinct : MultiRoot :=
  ⟨[.filter (.notDistinct (.col 0) (.col 1)) 0, .scan "orders"], [0]⟩

#guard (filterNull.eval data) == [[[2, 5], [5, 9]]]
#guard (filterDistinct.eval data) == [[]]

/-- Repeated roots and a shared consumer: the same filter appears twice in `roots`. -/
private def sharedRoots : MultiRoot :=
  ⟨[.filter (.notDistinct (.col 0) (.col 1)) 1, .filter (.neg (.notDistinct (.col 1) (.lit .null))) 0,
    .scan "orders"], [0, 0, 1, 2]⟩

#guard (sharedRoots.eval data).length == 4
#guard (sharedRoots.eval data)[0]! == []

/- Empty data is the identity boundary of both the filter and the scan. -/
#guard (sharedRoots.eval (fun _ => [])).all (· == []) == true

/- The shared-root plan validates with the declared schemas. -/
#guard validate sources sharedRoots.graph == some [.number, .number]

/-! ## The certified pass `nonNullSimplify` on a DAG -/

/-- A DAG whose filter is over a column certified non-null upstream by `filter (c0 > 0)`.
`nonNullSimplifyLocal` must rewrite the `notDistinct` predicate on `c0` to `=`. -/
private def nonNullGraph : Graph :=
  [.filter (.notDistinct (.col 0) (.lit 5)) 0, .filter (.gt (.col 0) (.lit 0)) 0, .scan "orders"]

/-- Soundness of `nonNullSimplify` via the production theorem `step_sound`. -/
theorem nonNullSimplify_preserves_eval (db' : DB) (g : Graph) :
    DAG.eval db' (step nonNullSimplify g) = DAG.eval db' g :=
  step_sound nonNullSimplify g db'

/-- Negative boundary: without an upstream non-null guarantee, the `notDistinct`
predicate must NOT be simplified. -/
private def nullableGraph : Graph :=
  [.filter (.notDistinct (.col 0) (.col 1)) 0, .scan "orders"]

#guard (match CertifiedPlan.check sources (.single nullableGraph) with
  | some ⟨cp, _⟩ => (nonNullSimplifyRule.offer cp).isEmpty
  | none => false)

/-! ## Soundness of the registered pass via `Rule.offer` -/

theorem nonNullSimplifyLocal_sound :
    ∀ (db' : DB) (g : Graph) (n : Node),
      (nonNullSimplifyLocal.apply g n).exec db' (read (tables db' g)) =
        n.exec db' (read (tables db' g)) :=
  fun db' g n => nonNullSimplifyLocal.sound db' g n

/-- The rule id registered for `nonNullSimplifyRule` is `scalar.nonnull-simplify`. -/
theorem registered_id_is_nonnull_simplify :
    nonNullSimplifyRule.id = "scalar.nonnull-simplify" := rfl

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create [nonNullSimplifyRule]).get (by decide) }

private def nonNullMultiRoot : MultiRoot := ⟨nonNullGraph, [0, 1, 0]⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let req : OptimizationRequest :=
    { plan := nonNullMultiRoot, sources, strategy,
      disabled := if enabled then [] else ["scalar.nonnull-simplify"] }
  let some r := opt.optimize req | return false
  return r.execute data == nonNullMultiRoot.eval data &&
    r.plan.validate sources == nonNullMultiRoot.validate sources &&
    (if enabled then r.cost <= opt.objective nonNullMultiRoot
     else r.cost == opt.objective nonNullMultiRoot)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Verification.Evidence :=
  ⟨"expr.distinct-from-simplify", ``Pred.simplifyNonNull, ``nonNullSimplify_preserves_eval,
   ``Optimizer.optimize, ``nullSafe_comparison_simplification,
   "IS [NOT] DISTINCT FROM simplification via Pred.simplifyNonNull and scalar.nonnull-simplify preserves 3VL evaluation, NULLs, duplicates, and schemas end-to-end through Optimizer.optimize and execute"⟩

run_cmd do
  if let .error msg := Verification.audit (← Lean.getEnv) [evidence] then throwError msg

/-- The topic id `expr.distinct-from-simplify` is distinct from the rule id `scalar.nonnull-simplify`. -/
theorem topic_id_differs_from_rule_id :
    nonNullSimplifyRule.id ≠ "expr.distinct-from-simplify" := by
  decide

/- The `nonNullSimplifyRule` accepts a node and produces a certified alternative for a real
`CertifiedPlan` whose upstream filter certifies column 0 non-null. -/
#guard (match CertifiedPlan.check sources (.single nonNullGraph) with
  | some ⟨cp, _⟩ =>
    let offers := nonNullSimplifyRule.offer cp
    !offers.isEmpty &&
    offers.all (fun a =>
      a.output.dag.graph.any (fun n => n == .filter (.eq (.col 0) (.lit 5)) 0) == true &&
      a.output.dag.eval data == cp.dag.eval data &&
      a.output.dag.validate sources == some cp.schemas)
  | none => false)

end SummonDB.Tests.Coverage.ExprDistinctFromSimplify
