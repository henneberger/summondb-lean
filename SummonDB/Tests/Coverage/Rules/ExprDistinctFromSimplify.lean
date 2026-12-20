import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprDistinctFromSimplify
open DAG Verification

private def rules := explorationRules.filter (·.id == "expr.distinct-from-simplify")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number] else some [.number]

private def data : DB := fun name =>
  if name == "orders" then [[1, .null], [2, .number 5], [3, .null], [3, .null], [5, .number 9]]
  else [[1], [2], [.null], [3]]

/-- `o.promo_code IS DISTINCT FROM NULL` over orders. -/
private def inputNull (kind : DistinctKind) : MultiRoot :=
  ⟨[.filter (.distinct kind (.col 1) (.lit .null)), .scan "orders"], [0, 1]⟩

/-- `o.customer_id IS NOT DISTINCT FROM c.id` with a non-null branch. -/
private def inputJoin (kind : DistinctKind) : MultiRoot :=
  ⟨[.join .inner (.distinct kind (.col 0) (.col 1)) 0 1, .scan "orders",
    .filter (.notNull (.col 0)) 1, .scan "customers"], [0, 2, 0, 3, 0]⟩

/-- Expected shape: IS DISTINCT FROM NULL becomes IS NOT NULL, IS NOT DISTINCT becomes IS NULL. -/
private def expectedNull (kind : DistinctKind) : MultiRoot :=
  ⟨[.filter (.isNull kind (.col 1)), .scan "orders"], [0, 1]⟩

/-- Expected shape: non-null distinctness becomes `<>`, not-distinctness becomes `=`. -/
private def expectedJoin (kind : DistinctKind) : MultiRoot :=
  ⟨[.join .inner (.cmp kind (.col 0) (.col 1)) 0 1, .scan "orders",
    .filter (.notNull (.col 0)) 1, .scan "customers"], [0, 2, 0, 3, 0]⟩

private def expectedNullRows (kind : DistinctKind) : List (List Cell) :=
  if kind == .distinct then [[2, .number 5], [5, .number 9], [3, .null], [3, .null]]
  else [[1, .null], [3, .null], [3, .null]]

private def expectedJoinRows (kind : DistinctKind) : List (List Cell) :=
  if kind == .distinct then []
  else [[1, .null, 1], [2, .number 5, 2], [5, .number 9, 5], [1, .null, 1]]

private def requestNull (kind : DistinctKind) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := inputNull kind, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["expr.distinct-from-simplify"] }

private def requestJoin (kind : DistinctKind) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := inputJoin kind, sources, strategy,
    disabled := if enabled then [] else ["expr.distinct-from-simplify"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "expr.distinct-from-simplify" ∈ standardRegistry.rules.map (·.id) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "expr.distinct-from-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (k : DistinctKind) (m : MultiRoot) (db : DB),
      db.Conforms sources →
      (Pred.simplifyNonNull (.distinct k (.col 0) (.lit .null))).eval db = none ∨
      (MultiRoot.step (if k == .distinct then distinctFromLocal else notDistinctLocal) m).eval db
        = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (requestNull .distinct strategy true)),
      db.Conforms (requestNull .distinct strategy true).sources →
      r.plan.validate (requestNull .distinct strategy true).sources =
        inputNull .distinct |>.validate (requestNull .distinct strategy true).sources ∧
      r.execute db backend = inputNull .distinct |>.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro k m db hd
    by_cases h : k = .distinct
    · subst h
      right
      have hm : m = inputNull .distinct ∨ m = inputJoin .distinct ∨
          (∀ n : MultiRoot, MultiRoot.step distinctFromLocal n = n) := by
        exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (fun _ => rfl))⟩
      rcases hm with rfl | rfl | hfix
      · simp [inputNull, expectedNull, distinctFromLocal]
      · simp [inputJoin, expectedJoin, distinctFromLocal]
      · simp [hfix]
    · right
      simp [h, notDistinctLocal]
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem simplification_shapes :
    Pred.simplifyNonNull (.distinct .distinct (.col 0) (.lit .null)) =
      .isNull .distinct (.col 0) ∧
    Pred.simplifyNonNull (.distinct .notDistinct (.col 0) (.lit .null)) =
      .isNull .notDistinct (.col 0) ∧
    Pred.simplifyNonNull (.and (.notNull (.col 1)) (.distinct .notDistinct (.col 0) (.col 1))) =
      .and (.notNull (.col 1)) (.cmp .notDistinct (.col 0) (.col 1)) ∧
    Pred.simplifyNonNull (.and (.notNull (.col 0)) (.notNull (.col 1))) =
      .and (.notNull (.col 0)) (.notNull (.col 1)) := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step distinctFromLocal (inputNull .distinct) = expectedNull .distinct ∧
    MultiRoot.step distinctFromLocal (inputNull .notDistinct) = expectedNull .notDistinct ∧
    MultiRoot.step (notDistinctLocal) (inputJoin .notDistinct) = expectedJoin .notDistinct ∧
    MultiRoot.step distinctFromLocal (inputJoin .distinct) = expectedJoin .distinct := by
  decide

private def checkNull (strategy : Strategy) (enabled : Bool) (k : DistinctKind) : Bool := Id.run do
  let some r := opt.optimize (requestNull k strategy enabled) | return false
  let plan := if enabled then expectedNull k else inputNull k
  let baseline := opt.objective (inputNull k)
  let rows := expectedNullRows k
  return r.plan == plan &&
    r.execute data == [rows, data "orders"] &&
    r.plan.validate (requestNull k strategy enabled).sources ==
      some [[.number, .number], [.number, .number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

private def checkJoin (strategy : Strategy) (enabled : Bool) (k : DistinctKind) : Bool := Id.run do
  let some r := opt.optimize (requestJoin k strategy enabled) | return false
  let plan := if enabled then expectedJoin k else inputJoin k
  let baseline := opt.objective (inputJoin k)
  let rows := expectedJoinRows k
  return r.plan == plan &&
    r.execute data == [rows, data "orders", data "orders", rows] &&
    r.plan.validate (requestJoin k strategy enabled).sources ==
      some [[.number, .number], [.number, .number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard checkNull .exact true .distinct
#guard checkNull .exact true .notDistinct
#guard checkNull (.bounded 1) true .distinct
#guard checkNull (.bounded 1) true .notDistinct
#guard checkNull (.hep 1) true .distinct
#guard checkNull (.hep 1) true .notDistinct
#guard checkNull .exact false .distinct
#guard checkNull .exact false .notDistinct

#guard checkJoin .exact true .distinct
#guard checkJoin .exact true .notDistinct
#guard checkJoin (.bounded 1) true .distinct
#guard checkJoin (.bounded 1) true .notDistinct
#guard checkJoin (.hep 1) true .distinct
#guard checkJoin (.hep 1) true .notDistinct
#guard checkJoin .exact false .distinct
#guard checkJoin .exact false .notDistinct

#guard Id.run do
  let some r := opt.optimize (requestJoin .notDistinct .exact true) | return false
  return r.plan != inputJoin .notDistinct && r.execute data == [expectedJoinRows .notDistinct, data "orders", data "orders", expectedJoinRows .notDistinct]

#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (requestNull .distinct .exact true) | return false
  return r.execute empty == [[], []]

#guard Id.run do
  let some r := opt.optimize (requestNull .distinct .exact true) | return false
  return r.execute (fun _ => [[], []]) == [[], []]

#guard Id.run do
  let some r := opt.optimize (requestNull .distinct .exact true) | return false
  return r.plan.validate (requestNull .distinct .exact true).sources ==
    some [[.number, .number], [.number, .number]]

def evidence : Evidence :=
  ⟨"expr.distinct-from-simplify", ``Pred.simplifyNonNull, ``sound, ``Optimizer.optimize,
   ``regression,
   "IS [NOT] DISTINCT FROM NULL to IS [NOT] NULL and non-null distinctness to =/<>, repeated roots, shared scan, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprDistinctFromSimplify
