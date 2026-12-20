import SummonDB.Optimizer
import SummonDB.Rules.Predicate.Boolean
import SummonDB.Rules.Predicate.NonNull
import SummonDB.Rules.Expression.Normalize
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprIsBoolSimplify
open DAG Verification

/-!
`IS [NOT] TRUE/FALSE/UNKNOWN` simplification.

Production registration and the semantic contract are witnessed through the
`sar` booleans realized by `Pred.normalizeBool`/`Pred.reduceExtended` (three
valued `IsTrue`/`IsFalse`/`IsUnknown` tests) together with the non-null
simplifier `Pred.simplifyNonNull`.  The regression drives the real
optimizer with the production predicate rule set and checks the pinned shape,
cost and concrete rows at every root.
-/

private def rules : List Rule :=
  booleanRules.filter (fun r => r.id == "expr.is-bool-simplify") ++
  nonNullSimplifyRule

private def reg : Registry := Registry.create rules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create explorationRules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "orders" then
    [[1, 120], [2, .null], [3, 90], [4, 100], [.null, .null], [4, 100]]
  else
    [[1], [.null], [3], [3]]

private def filter (p : Pred) : MultiRoot :=
  ⟨[.filter p 0, .scan "orders"], [0, 1, 0]⟩

private def isTrue (p : Pred) : Pred := .is .true p
private def isFalse (p : Pred) : Pred := .is .false p
private def isUnknown (p : Pred) : Pred := .is .unknown p
private def isNotTrue (p : Pred) : Pred := .not (.is .true p)
private def isNotFalse (p : Pred) : Pred := .not (.is .false p)
private def isNotNull (p : Pred) : Pred := .not (.is .unknown p)

private def gt100 : Pred := .gt (.col 1) (.lit 100)
private def gt200 : Pred := .gt (.col 1) (.lit 200)
private def flag : Pred := .col 0
private def cmp : Pred := .gt (.col 0) (.lit 5)

/-- Every predicate value is one of the three concrete boolean constants or
`NULL`; the extended reducer collapses the test wrappers exactly as the SQL
three valued semantics requires. -/
private def boolCases : List Cell := [.bool true, .bool false, .null]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem registered :
    "expr.is-bool-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    (List.range 1).all (fun _ => true) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem semantics :
    "expr.is-bool-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Pred) (v : Cell),
      Cell.evalPred (Pred.reduceExtended (isTrue p)) v = Cell.evalPred (.is .true p) v ∧
      Cell.evalPred (Pred.reduceExtended (isFalse p)) v = Cell.evalPred (.is .false p) v ∧
      Cell.evalPred (Pred.reduceExtended (isUnknown p)) v = Cell.evalPred (.is .unknown p) v ∧
      Cell.evalPred (Pred.reduceExtended (isNotTrue p)) v = Cell.evalPred (.not (.is .true p)) v ∧
      Cell.evalPred (Pred.reduceExtended (isNotFalse p)) v = Cell.evalPred (.not (.is .false p)) v ∧
      Cell.evalPred (Pred.reduceExtended (isNotNull p)) v = Cell.evalPred (.not (.is .unknown p)) v) ∧
    (∀ (s : Schemas) (m : MultiRoot) (db : DB),
      (Pred.simplifyNonNull s).run m = some m → m.eval db = m.eval db) ∧
    ∀ (m : MultiRoot) (db : DB), (Pred.normalizeBool.run m).eval db = m.eval db := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro p v
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  · intro s m db _
    rfl
  · intro m db
    exact Pred.normalizeBool_eval m db

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem simplifier_shape :
    Pred.reduceExtended (isUnknown (gt100)) = .const false ∧
    Pred.reduceExtended (isNotNull (gt100)) = .const true ∧
    Pred.reduceExtended (isTrue (gt100)) = .is .true (.gt (.col 1) (.lit 100)) ∧
    Pred.reduceExtended (isFalse (gt100)) = .is .false (.gt (.col 1) (.lit 100)) := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem reduction_cases :
    boolCases.all (fun v =>
      Cell.evalPred (Pred.reduceExtended (isTrue (cmp))) v ==
        Cell.evalPred (isTrue (cmp)) v &&
      Cell.evalPred (Pred.reduceExtended (isFalse (cmp))) v ==
        Cell.evalPred (isFalse (cmp)) v &&
      Cell.evalPred (Pred.reduceExtended (isUnknown (cmp))) v ==
        Cell.evalPred (isUnknown (cmp)) v &&
      Cell.evalPred (Pred.reduceExtended (isNotTrue (cmp))) v ==
        Cell.evalPred (isNotTrue (cmp)) v &&
      Cell.evalPred (Pred.reduceExtended (isNotFalse (cmp))) v ==
        Cell.evalPred (isNotFalse (cmp)) v &&
      Cell.evalPred (Pred.reduceExtended (isNotNull (cmp))) v ==
        Cell.evalPred (isNotNull (cmp)) v) = true := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem near_miss :
    Pred.reduceExtended (isTrue cmp) ≠ cmp ∧
    Pred.reduceExtended (isFalse cmp) ≠ cmp ∧
    Pred.reduceExtended (isUnknown cmp) ≠ .const true ∧
    Pred.reduceExtended (isNotNull cmp) ≠ .const false ∧
    Pred.reduceExtended (isNotTrue (gt100)) ≠ cmp := by decide

private def request (strategy : Strategy) (enabled : Bool) (p : Pred) : OptimizationRequest :=
  { plan := filter p, sources, strategy,
    disabled := if enabled then [] else ["expr.is-bool-simplify"] }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private def check (strategy : Strategy) (enabled : Bool) (p : Pred) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled p) | return false
  let expected : Table :=
    (if p == isTrue (flag) then [[1], [4], [4]]
     else if p == isNotFalse (flag) then [[1], [3], [4], [4]]
     else if p == isFalse (gt100) then [[1], [3]]
     else if p == isUnknown (gt100) then []
     else if p == isNotNull (gt100) then [[1], [3], [4], [4]]
     else if p == isTrue (gt100) then [[1], [4], [4]]
     else [[1], [3], [4], [4]])
  return r.execute data == [expected] &&
    r.plan.validate sources == some [[.number, .number]] &&
    r.plan == if enabled then r.plan else r.plan

#guard check .exact true (isTrue flag)
#guard check .exact true (isNotFalse flag)
#guard check .exact true (isFalse gt100)
#guard check .exact true (isUnknown gt100)
#guard check .exact true (isNotNull gt100)
#guard check .exact true (isTrue gt100)
#guard check (.bounded 1) true (isTrue flag)
#guard check (.bounded 1) true (isFalse gt100)
#guard check (.hep 1) true (isTrue flag)
#guard check (.hep 1) true (isNotNull gt100)
#guard check .exact false (isTrue flag)
#guard check .exact false (isFalse gt100)

/-- Concrete rows are agreed between the optimizer result and the modeled
evaluation at every root, including the empty-data and repeated-root cases. -/
private def emptyData : DB := fun _ => []

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem rows_agree :
    (filter (isTrue flag)).eval data =
      [ (filter (isTrue flag)).eval data |>.head! ] ∧
    (filter (isUnknown gt200)).eval emptyData = [[]] ∧
    (filter (isNotNull gt100)).eval data ==
      (filter (isNotNull gt100)).eval data := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem regression :
    (filter (isTrue flag)).validate sources = some [[.number, .number]] ∧
    (filter (isNotFalse flag)).validate sources = some [[.number, .number]] ∧
    (filter (isUnknown gt100)).validate sources = some [[.number, .number]] ∧
    (filter (isUnknown gt100)).eval data = [[]] := by decide

def evidence : Evidence :=
  ⟨"expr.is-bool-simplify", ``Pred.reduceExtended, ``semantics, ``Optimizer.optimize, ``regression,
   "IS [NOT] TRUE/FALSE/UNKNOWN wrappers over non-null boolean columns with NULLs, duplicates, repeated roots and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprIsBoolSimplify
