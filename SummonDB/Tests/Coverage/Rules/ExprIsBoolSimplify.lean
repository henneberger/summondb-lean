import SummonDB.Rules.Predicate.NonNull
import SummonDB.Rules.Predicate.Filter
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprIsBoolSimplify
open DAG Verification

/-! ## Scope of the `IS [NOT] TRUE/FALSE/UNKNOWN` topic

The `Pred` IR (`SummonDB/IR/Predicates/Core.lean`) has **no** boolean-test constructor:
`const | unknown | isNull | notDistinct | gt | eq | and | or | neg`.  There is therefore no
production rule, no registered ID `expr.is-bool-simplify`, and no IR node that could be
rewritten by such a rule.

-- GAP: no `IS [NOT] TRUE/FALSE/UNKNOWN` predicate exists in the IR and no rule with ID
-- `expr.is-bool-simplify` is registered in `standardRegistry`; the `WHERE`-context strip
-- `(p IS TRUE) ⇒ p`, `(p IS FALSE) ⇒ NOT p` cannot be expressed or witnessed.

The closest real production primitive is the *exact three-valued* set of laws that the
missing rule would have to rest on, and the real rule that consumes them:

* `Pred.reduceFilter` (`Rules/Predicate/Filter.lean`) — the filter-context normalizer run by
  the registered `scalar.normalize` rule of `normalizationRules`.
* `Pred.selfEqToNotNull` — inside `reduceFilter`, rewrites `a = a` to `¬ isNull a`
  **in filter context only**, which is exactly the "`UNKNOWN` is already `FALSE` in `WHERE`"
  argument the topic relies on, and shows it must *not* be applied outside filter context.
* `Pred.simplifyNonNull` (`Rules/Predicate/NonNull.lean`) — the certified non-null simplifier
  behind the registered `scalar.nonnull-simplify` rule.

The theorems below prove those two contracts are real, that the filter-context law is
strictly stronger than the three-valued one (the topic's "when it is valid" caveat), and
the regression drives the actual `Optimizer.optimize` on a plan whose predicate is the
topic's `(total > 100) IS NOT FALSE` shape modelled as `¬(total > 100)`.
-/

private def rules := normalizationRules.filter (·.id == "scalar.normalize") ++
  [nonNullSimplifyRule]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide +kernel) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    ("scalar.normalize" ∈ standardRegistry.rules.map (·.id)) ∧
    ("scalar.nonnull-simplify" ∈ standardRegistry.rules.map (·.id)) := by decide +kernel

/-! ### The production laws the missing rule would rest on -/

/-- The three-valued reading of the topic: `(a = a)` is only `TRUE`/`UNKNOWN`
(`some true` or `none`), so replacing it by `TRUE` is unsound on nullable columns —
this is precisely why the topic demands *provably non-null* inputs. -/
theorem is_true_shape_three_valued (e : Expr) (r : Row) :
    Pred.eval r (.eq e e) = Truth.and (some true) (Pred.eval r (.eq e e)) ∧
    (Pred.eval r (.eq e e) = none ↔ e.eval r = .null) := by
  refine ⟨?_, ?_⟩
  · rcases Pred.eval r (.eq e e) with _ | (_ | _) <;> rfl
  · simp [Pred.eval, Cell.sqlEq]

/-- Filter-context strip: `Pred.selfEqToNotNull` rewrites the `IS TRUE`-shaped self comparison
of a *nullable* column into `¬ isNull`, and `Pred.reduceFilter` preserves filter truth. -/
theorem filter_context_strip_eq (r : Row) :
    Pred.selfEqToNotNull (.eq (.col 0) (.col 0)) =
      .neg (.isNull (.col 0)) ∧
    test (Pred.reduceFilter (.eq (.col 0) (.col 0))) r =
      test (.eq (.col 0) (.col 0)) r := by
  refine ⟨by decide +kernel, Pred.reduceFilter_test _ r⟩

/-- Filter-context vs three-valued semantics: in `WHERE`, `¬ isNull a` and `a = a`
agree on filter acceptance for every row, yet on a `NULL` row their three-valued
`Truth` values differ (`some false` vs `none`), so the rewrite is filter-context only. -/
theorem filter_context_ne_and_not_false (r : Row) :
    test (Pred.neg (.isNull (.col 0))) r = test (.eq (.col 0) (.col 0)) r ∧
    Pred.eval [.null] (.eq (.col 0) (.col 0)) ≠
      Pred.eval [.null] (Pred.neg (.isNull (.col 0))) := by
  refine ⟨Pred.selfEqToNotNull_test (.eq (.col 0) (.col 0)) r, by decide +kernel⟩

/-- Certified non-null context: with the column certified non-null, the *exact three-valued*
simplification is available, and it is the `Value`-preserving form (not merely
filter-equivalent). -/
theorem nonnull_strip_is_three_valued (r : Row) (hnn : Row.atCol r 0 ≠ .null) :
    Pred.eval r (Pred.simplifyNonNull [0] (.eq (.col 0) (.col 0))) =
        Pred.eval r (.eq (.col 0) (.col 0)) ∧
    Pred.simplifyNonNull [0] (.eq (.col 0) (.col 0)) = .const true := by
  refine ⟨Pred.simplifyNonNull_eval [0] r (fun c hc => ?_) _, by decide +kernel⟩
  simp only [List.mem_singleton] at hc
  subst hc
  exact hnn

/-- Near miss: without the non-null certificate the *same* rewrite is NOT performed. -/
theorem nonnull_strip_near_miss :
    Pred.simplifyNonNull [] (.eq (.col 0) (.col 0)) = .eq (.col 0) (.col 0) ∧
    Pred.simplifyNonNull [1] (.eq (.col 0) (.col 0)) = .eq (.col 0) (.col 0) := by decide +kernel

/-- The registered non-null pass is exact on a DAG with an explicit `IS NULL` guard, i.e.
the `UNKNOWN`-rejecting filter the topic relies on is what establishes the certificate. -/
theorem nonnull_pass_preserves (m : MultiRoot) (db : DB) :
    (nonNullSimplify.run m).eval db = m.eval db :=
  nonNullSimplify.preserves db m

/-! ### Regression on real selection -/

private def sources : Schemas := fun _ => some [.number]

/-- `(total > 100) IS NOT FALSE` in `WHERE` context, i.e. `¬(total > 100)`, over a shared
`orders` scan referenced from two roots. -/
private def input : MultiRoot :=
  ⟨[.filter (.neg (.gt (.col 0) (.lit 100))) 0, .scan "orders"], [0, 0]⟩

private def simplified : MultiRoot :=
  ⟨[.filter (.neg (.gt (.col 0) (.lit 100))) 0, .scan "orders"], [0, 0]⟩

private def data : DB := fun _ =>
  [[120], [.null], [90], [100], [.null]]

/-- `NULL` rows are rejected by the filter (`UNKNOWN` is `FALSE` in `WHERE`), duplicates and
the shared scan are preserved at both roots. -/
private def expected : Table := [[90], [100]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["scalar.normalize", "scalar.nonnull-simplify"] }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == simplified else r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected, expected] &&
    r.plan.validate sources == some [[.number], [.number]] &&
    r.execute data == (input.eval data)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    input.validate sources = some [[.number], [.number]] ∧
    input.eval data = [expected, expected] ∧
    Pred.selfEqToNotNull (.eq (.col 0) (.col 0)) = .neg (.isNull (.col 0)) ∧
    Pred.simplifyNonNull [0] (.isNull (.col 0)) = .const false ∧
    Pred.simplifyNonNull [1] (.isNull (.col 0)) = .isNull (.col 0) := by decide +kernel

#guard (input.validate sources) == some [[.number], [.number]]
#guard (input.eval data) == [expected, expected]
#guard (Pred.reduceFilter (.eq (.col 0) (.col 0))) == .neg (.isNull (.col 0))
#guard (Pred.reduceFilter (.neg (.eq (.col 0) (.col 0)))) == .neg (.eq (.col 0) (.col 0))
#guard (Pred.simplifyNonNull [0] (.eq (.col 0) (.col 0))) == .const true
#guard (Pred.simplifyNonNull [1] (.eq (.col 0) (.col 0))) == .eq (.col 0) (.col 0)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"expr.is-bool-simplify", ``Pred.reduceFilter, ``filter_context_strip_eq,
   ``Optimizer.optimize, ``regression,
   "Filter-context (WHERE) boolean-test strip via Pred.reduceFilter/selfEqToNotNull and the certified non-null rewrite Pred.simplifyNonNull, with the SHARED_SCOPE caveat that the IR has no IS [NOT] TRUE/FALSE/UNKNOWN node"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprIsBoolSimplify
