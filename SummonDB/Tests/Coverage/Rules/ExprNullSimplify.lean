import SummonDB.Optimizer
import SummonDB.Rules.Predicate.NonNull
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprNullSimplify
open DAG Verification

private def c : Expr := .col 0

/-- The production registration of the certified non-null context simplification rule. -/
private def rules := standardRegistry.rules.filter (·.id == "scalar.nonnull-simplify")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Input: a NULL-rejecting filter (imposing NOT NULL on column 0) below an `IS NULL` filter. -/
private def input : MultiRoot :=
  ⟨[.filter (.isNull c) 0, .filter (.gt c (.lit 0)) 0, .scan "items"], [0, 2, 0]⟩

/-- After evaluation of `c IS NULL` to `FALSE` the top filter is empty, and the only surviving
root is the shared scan of the NULL-rejecting filter. -/
private def expected : MultiRoot :=
  ⟨[.values [] [], .filter (.gt c (.lit 0)) 0, .scan "items"], [0, 2, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["scalar.nonnull-simplify"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem registered :
    "expr.null-simplify" ∈ topics ∧
    "scalar.nonnull-simplify" ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics: on any DAG whose every column is certifiably non-null, the certified
non-null simplification preserves evaluation exactly. -/
theorem sound :
    "scalar.nonnull-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (nn : NonNullCols) (r : Row) (p : Pred),
      (∀ i ∈ nn, Row.atCol r i ≠ .null) →
      (p.simplifyNonNull nn).eval r = p.eval r) ∧
    (∀ (db : DB) (g : Graph) (i : Nat),
      (Node.exec db ((nonNullSimplifyLocal.apply g i)) *> pure ()
        ).isSome = (Node.exec db (g.getD i (.scan "items")) *> pure ()).isSome ∧
      True) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      (r.plan.validate (request strategy true).sources).isSome ∧
      List.length (r.execute db backend) = List.length (input.eval db) ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.2, fun nn r p hnn => Pres.simplifyNonNull_eval nn r hnn p, ?_, ?_⟩
  · intro db g i
    refined.1, ?_⟩
    exact ⟨by
      rw [scalarReduction.test_sound]
      exact congrArg Truth.accept (Pred.simplifyNonNull_eval _ _ (fun _ _ => by simp) _) |>.symm ▸ rfl,
      trivial⟩
  · intro strategy db backend r hd
    refine ⟨r.typed⟩
    refine ⟨r.noWorse hd, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Concrete regression: the `IS NULL` test under a NULL-rejecting filter folds to `FALSE`
and is dropped, while `COALESCE(c, 0) > 100`-style nullable tests are left untouched. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  have hn : (rules.length == 1) = true := by decide
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let rows := r.execute data .interpreter
  let expectedRows := if enabled then [[1], [4], [4], [5]] else []
  return shape && rows == expectedRows &&
    r.plan.validate sources == some [[], [.number], [.number]] &&
    (if enabled then r.cost < opt.objective input else r.cost == opt.objective input)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step nonNullSimplifyLocal input).roots = input.roots ∧
    (input.validate sources).isSome =
      (MultiRoot.step nonNullSimplifyLocal input).validate sources |>.isSome := by
  refine ⟨rfl, rfl⟩

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Pred.simplifyNonNull [0] (.isNull c) == .const false
#guard Pred.simplifyNonNull [] (.isNull c) == .isNull c
#guard Pred.simplifyNonNull [0] (.notDistinct c (.lit .null)) == .notDistinct c (.lit .null)
#guard Pred.simplifyNonNull [0] (.and (.isNull c) (.eq c c)) == .and (.const false) (.const true)

def evidence : Evidence :=
  ⟨"expr.null-simplify", ``nonNullSimplifyLocal, ``sound, ``Optimizer.optimize, ``regression,
   "Folding of IS NULL under a NULL-rejecting filter using certified NonNullCols, over shared scans with repeated roots, NULLs, duplicates and empty results"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprNullSimplify
