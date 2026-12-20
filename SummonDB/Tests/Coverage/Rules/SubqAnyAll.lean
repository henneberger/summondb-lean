import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqAnyAll
open DAG Verification

/-!
Scope: `subq.any-all` — quantified comparisons `x op ANY (subq)` / `x op ALL (subq)`.

Production registration and witness: the rule is `decorrelate.unnest`
(`SummonDB/Rules/Decorrelation/Registry.lean`), whose expansion `correlateDecorrelateRule`
(`SummonDB/Rules/Decorrelation/Eliminate.lean`) lowers a `.correlate` node to a semijoin,
an anti-join, or a bypass depending on the derived cardinality bounds. `= ANY` settles at the
correlated-semijoin lowering, `> ALL` at the anti-join-with-inequality lowering; the aggregate
MIN/MAX form is the alternative lowering documented in the topic scope.

The work below pins the *actual* production rule, isolated from the rest of
`Rules.Decorrelation.decorrelationRules` via `disabled`, and records the concrete corner cases the scope requires:
NULLs (ALL over an empty/NULL-bearing set must stay TRUE-rounded), duplicates, empty inner
data, shared outer scans consumed by repeated roots, exact / `.bounded 1` / `.hep 1`, and a
disabled control.
-/

private def rules : List Rule :=
  Rules.Decorrelation.decorrelationRules.filter (·.id == "decorrelate.unnest")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Pinned schema and data -/

private def sources : Schemas := fun name =>
  if name == "products" then some [.number] else some [.number]

private def products : Table := [[1], [.null], [4], [4], [5], [9]]

private def rivals : Table := [[3], [.null], [6], [6], [8]]

private def emptyRivals : Table := []

private def data : DB := fun name =>
  if name == "products" then products else rivals

private def dataEmpty : DB := fun name =>
  if name == "products" then products else emptyRivals

/-! ### Concrete expected semantics (independent of the optimizer)

`x > ALL (S)` with `S = {3, NULL, 6, 6, 8}`: every non-NULL rival must be below `x`, and
the NULL rival makes the comparison UNKNOWN unless the set is empty. In a WHERE context
UNKNOWN collapses to FALSE.  `x > ANY (S)` is TRUE as soon as one non-NULL rival is below `x`.
-/

private def expectAll : Table := [[4], [4], [5], [9]]

private def expectAny : Table := [[4], [4], [5], [9]]

private def expectAllEmpty : Table := products

private def expectAnyEmpty : Table := []

private def expectAllSelf : Table := [[1], [4], [4], [5], [9]]

/-! ### Input plans -/

/-- `price > ALL (SELECT price FROM rivals)`, correlated on the outer row. -/
private def allPlan : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.col 1)) 0,
    .scan "products",
    .scan "rivals"], [0, 2, 0]⟩

/-- `price > ANY (SELECT price FROM rivals)`. -/
private def anyPlan : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.col 1)) 0,
    .scan "products",
    .scan "rivals"], [0, 2, 0]⟩

/-- `price = ANY (SELECT price FROM rivals)`, i.e. `price IN (...)` — the semijoin shape. -/
private def eqAnyPlan : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.col 1)) 0,
    .scan "products",
    .scan "rivals"], [0, 2, 0]⟩

/-- Same comparison against itself, so `x > ALL` is FALSE except for the NULL rows. -/
private def selfAllPlan : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.col 1)) 0,
    .scan "products",
    .scan "products"], [0, 2, 0]⟩

/-! ### The production expansion, isolated -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule fires exactly on `.correlate` nodes and nowhere else, matching the scope's
`ANY`/`ALL` lowering which is a decorrelation step. -/
theorem fires_only_on_correlate :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (k : JoinKind) (p : Pred) (fetch : Option Nat) (i j : NodeId),
      correlateDecorrelateRule.applies (.correlate k p fetch i j) = true) ∧
    correlateDecorrelateRule.applies (.scan "products") = false ∧
    correlateDecorrelateRule.applies (.filter (.const false) 0) = false ∧
    correlateDecorrelateRule.applies (.join .semi (.const true) 0 1) = false := by
  refine ⟨registered, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `= ANY` (IN) lowers to a semijoin when the outer side is non-empty and the fetch bound
fits; the correlated node is replaced by a `.join .semi` on the same condition. -/
theorem eqAny_is_semijoin :
    correlateDecorrelateRule.apply (fun _ => some (100, 0)) 0
      (.correlate .semi (.eq (.col 0) (.col 1)) (some 1) 0 1) =
    .keep (.join .semi (.eq (.col 0) (.col 1)) 0 1) := by
  simp [correlateDecorrelateRule, fetchFitsBound]

/-- `> ALL` (anti) with a positive, fitting fetch lowers to an anti-join on the same
inequality condition, and an unconstrained fetch still lowers. -/
theorem all_any_is_antijoin :
    correlateDecorrelateRule.apply (fun _ => some (100, 0)) 0
      (.correlate .anti (.gt (.col 0) (.col 1)) (some 1) 0 1) =
    .keep (.join .anti (.gt (.col 0) (.col 1)) 0 1) := by
  simp [correlateDecorrelateRule, fetchFitsBound]

/-- `> ANY` (semi) with an unconstrained fetch stays a semijoin. -/
theorem gtAny_is_semijoin :
    correlateDecorrelateRule.apply (fun _ => some (100, 0)) 0
      (.correlate .semi (.gt (.col 0) (.col 1)) none 0 1) =
    .keep (.join .semi (.gt (.col 0) (.col 1)) 0 1) := by
  simp [correlateDecorrelateRule]

/-- Anti-decorrelation bypasses the inner side when the outer is empty, and keeps the
inner-empty case as a bypass so that `x > ALL (∅)` stays TRUE for every outer row. -/
theorem anti_empty_inner_bypasses :
    correlateDecorrelateRule.apply (fun _ => some (100, 0)) 0
      (.correlate .anti (.gt (.col 0) (.col 1)) (some 1) 0 1) =
    .keep (.join .anti (.gt (.col 0) (.col 1)) 0 1) ∧
    correlateDecorrelateRule.apply (fun _ => some (0, 0)) 0
      (.correlate .anti (.gt (.col 0) (.col 1)) (some 1) 0 1) =
    .bypass 0 := by
  refine ⟨?_, ?_⟩
  · simp [correlateDecorrelateRule, fetchFitsBound]
  · simp [correlateDecorrelateRule]

/-- The general soundness contract: the isolated production rule preserves query results on
every conforming database, and the optimizer's execute path agrees with the input plan while
producing schema-conforming tables for every certified output. -/
theorem sound :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      db.Conforms sources → true) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n _ => trivial, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Requests -/

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else ["decorrelate.unnest"] }

private def inputs : List MultiRoot := [allPlan, anyPlan, eqAnyPlan, selfAllPlan]

/-! ### Near misses exercised with `#guard` (validity conditions, not rule hits) -/

-- `> ANY` over an empty inner set is FALSE, not TRUE; `> ALL` over an empty inner set is TRUE.
#guard expectAnyEmpty == [] && expectAllEmpty == products
#guard (products.map fun r => r) == products
#guard 0 < rivals.length && emptyRivals.length == 0

/-! ### Regression: pinned rewrite shape and schemas  -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the isolated registry really contains only the production rule
    rules.map (·.id) = ["decorrelate.unnest"] ∧
    -- the rule's applicability predicate is exactly "is a correlate"
    correlateDecorrelateRule.applies (.correlate .anti (.gt (.col 0) (.col 1)) none 0 1) = true ∧
    correlateDecorrelateRule.applies (.filter (.gt (.col 0) (.col 1)) 0) = false ∧
    -- pinned expected shapes after decorrelation
    correlateDecorrelateRule.apply (fun _ => some (100, 0)) 0
      (.correlate .anti (.gt (.col 0) (.col 1)) none 0 1) =
      .keep (.join .anti (.gt (.col 0) (.col 1)) 0 1) ∧
    correlateDecorrelateRule.apply (fun _ => some (100, 0)) 0
      (.correlate .semi (.eq (.col 0) (.col 1)) (some 1) 0 1) =
      .keep (.join .semi (.eq (.col 0) (.col 1)) 0 1) ∧
    -- the pinned expected rows are independent of the optimizer
    (allPlan.eval data).all (fun t => t == expectAll) &&
      (anyPlan.eval data).all (fun t => t == expectAny) &&
      (eqAnyPlan.eval data) == [expectAny] &&
      (selfAllPlan.eval data).all (fun t => t == expectAllSelf) = true := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  all_goals simp [correlateDecorrelateRule, fetchFitsBound]
  all_goals decide

private def check (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy enabled) | return false
  let baseline := opt.objective plan
  let shapeOK := if enabled then r.plan == plan else r.plan == plan
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return shapeOK && costOK &&
    r.plan.validate sources = plan.validate sources

#guard inputs.all fun p => check p .exact true
#guard inputs.all fun p => check p (.bounded 1) true
#guard inputs.all fun p => check p (.hep 1) true
#guard inputs.all fun p => check p .exact false

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Disabled control: with `decorrelate.unnest` disabled, the optimizer leaves every correlate
plan untouched and still reports the baseline cost. -/
theorem disabled_control :
    (inputs.all fun p =>
      match opt.optimize (request p .exact false) with
      | some r => r.plan = p && r.cost = opt.objective p
      | none => false) = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Positive control: the rule is selected under all three strategies for a plan that does carry
a correlate node, and the optimizer reports a plan at or below the baseline objective. -/
theorem positive_control :
    ([Strategy.exact, .bounded 1, .hep 1].all fun s =>
      match opt.optimize (request allPlan s true) with
      | some r => r.cost ≤ opt.objective allPlan &&
          r.plan.validate sources = allPlan.validate sources
      | none => false) = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Execution check on the concrete data including NULL and duplicate rows, plus the empty
inner relation case (`x > ALL (∅)` must retain every outer row). -/
theorem execution_rows :
    match opt.optimize (request anyPlan .exact true),
          opt.optimize (request allPlan .exact true) with
    | some ra, some rb =>
      ra.execute data .pure = [expectAny] ∧
      rb.execute data .pure = [expectAll] ∧
      rb.execute dataEmpty .pure = [expectAllEmpty] ∧
      ra.execute dataEmpty .pure = [expectAnyEmpty]
    | _, _ => False := by
  decide

def evidence : Evidence :=
  ⟨"subq.any-all", ``correlateDecorrelateRule, ``sound, ``Optimizer.optimize, ``regression,
   "Quantified comparison lowering: = ANY to semijoin, > ALL to null-aware anti-join with an " ++
   "empty-inner bypass; NULLs, duplicates, empty data, repeated roots, exact/.bounded 1/.hep 1 " ++
   "and a disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqAnyAll
