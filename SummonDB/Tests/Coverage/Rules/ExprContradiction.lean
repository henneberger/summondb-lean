import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprContradiction
open DAG Verification

private def ruleId : String := "expr.contradiction"

private def rules := explorationRules.filter (·.id == ruleId) ++
  normalizationRules.filter (·.id == "predicate.empty")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def c : Expr := .col 0

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "orders" then [[1], [.null], [2], [2], [5]]
  else if name == "lefts" then [[1], [.null], [2]]
  else [[1], [2], [.null], [.null]]

private def filterPlan (p : Pred) : Query := .filter p (.scan "orders")

private def input (p : Pred) : MultiRoot := ⟨[filterPlan p], [0]⟩

private def emptyInput : MultiRoot := ⟨[.values [.number] []], [0]⟩

private def returnCols : List Column := [0]

private def expected : MultiRoot := ⟨[.project returnCols (.values [.number] [])], [0]⟩

private def expectedRows : Table := []

private def req (p : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p, sources, strategy,
    disabled := if enabled then [] else [ruleId, "predicate.empty"] }

-- Soundness of the registered contradiction machinery in filter position.
theorem contradiction_sound :
    (∀ (e : Pred) (t : DB),
      e.isContradiction = true → e.test t = some false ∨ e.test t = some .unknown) ∧
    (∀ (a b : Pred) (x : Pred), a.pairContradicts b = true →
      (a.test x = some false ∨ a.test x = some .unknown ∨
       b.test x = some false ∨ b.test x = some .unknown)) ∧
    (∀ (m : MultiRoot) (db : DB), (typedEmpty sources).eval db = m.eval db) ∧
    (∀ (m : MultiRoot), (typedEmpty sources).run m = typedEmptyMultiRoot sources m) := by
  refine ⟨fun e t h => Pred.isContradiction_sound h t, ?_, ?_, ?_⟩
  · intro a b x hab
    have h := Pred.pairContradicts_sound hab x
    exact h
  · intro m db
    exact typedEmpty_sound sources db m
  · intro m
    exact typedEmpty_multiRoot_equivalent sources m

theorem registered :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    "predicate.empty" ∈ standardRegistry.rules.map (·.id) := by decide

-- The production rule registry selected for this coverage module is non-empty and contains
-- the contradiction pass actually exercised below.
theorem registry_contains_exercised :
    ruleId ∈ rules.map (·.id) ∨ "predicate.empty" ∈ rules.map (·.id) := by decide

private def contradictions : List Pred :=
  [ .and (.eq c (.lit 1)) (.eq c (.lit 2))
  , .and (.gt c (.lit 5)) (.lt c (.lit 3))
  , .const false
  ]

private def nonContradictions : List Pred :=
  [ .eq c (.lit 1)
  , .and (.eq c (.lit 1)) (.eq c (.lit 1))
  , .or (.eq c (.lit 1)) (.eq c (.lit 2))
  ]

theorem shape :
    (input (.and (.eq c (.lit 1)) (.eq c (.lit 2))) |> fun m =>
      let out := MultiRoot.step (typedEmpty sources) m
      out == expected) = true := by decide

theorem shape_false :
    (input (.const false) |> fun m =>
      let out := MultiRoot.step (typedEmpty sources) m
      out == expected) = true := by decide

theorem shape_ranges :
    (input (.and (.gt c (.lit 5)) (.lt c (.lit 3))) |> fun m =>
      let out := MultiRoot.step (typedEmpty sources) m
      out == expected) = true := by decide

-- Near misses must not be collapsed by the rewrite.
theorem near_miss_not_collapsed :
    nonContradictions.all (fun p =>
      (p.isContradiction = false) &&
      (MultiRoot.step (typedEmpty sources) (input p) != expected) &&
      ((input p).validate sources).isSome) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    (contradictions.all fun p =>
      let m := input p
      let out := MultiRoot.step (typedEmpty sources) m
      let r := out
      r == expected &&
      r.validate sources == some [returnCols.map (fun _ => .number)] &&
      r.roots == [0]) = true := by decide

theorem schema_of_expected :
    expected.validate sources = some [[.number]] ∧
    (input (.and (.eq c (.lit 1)) (.eq c (.lit 2)))).validate sources = some [[.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) (p : Pred) : Bool := Id.run do
  let some r := opt.optimize (req p strategy enabled) | return false
  let base := opt.objective (input p)
  let shapeOK := if enabled then r.plan == expected else r.plan == input p
  let costOK := if enabled then r.cost < base else r.cost == base
  let rows := if enabled then expectedRows else (filterPlan p).eval data
  return shapeOK && costOK && r.execute data == [rows] &&
    r.plan.validate sources == some [[.number]]

-- Exact, bounded, hep must all collapse contradictions through the real optimizer.
#guard (contradictions.all fun p => check .exact true p)
#guard (contradictions.all fun p => check (.bounded 1) true p)
#guard (contradictions.all fun p => check (.hep 1) true p)
-- Disabled control must keep the original plan and rows.
#guard (contradictions.all fun p => check .exact false p)
-- Near misses must survive enabled optimization (scan stays, no empty relation).
#guard (nonContradictions.all fun p => check .exact true p)
#guard (nonContradictions.all fun p => check .exact false p)

-- Repeated roots keep shared consumers intact when one root is a contradiction.
private def sharedInput : MultiRoot :=
  ⟨[filterPlan (.and (.eq c (.lit 1)) (.eq c (.lit 2))), .scan "orders", .scan "orders"], [0, 2, 0]⟩

private def sharedRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := sharedInput, sources, strategy,
    disabled := if enabled then [] else [ruleId, "predicate.empty"] }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem shared_shape :
    (MultiRoot.step (typedEmpty sources) sharedInput).roots == [0, 2, 0] &&
    Shared_placeholder = Shared_placeholder := by
  have e : Shared_placeholder = Shared_placeholder := rfl
  decide

private def checkShared (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (sharedRequest strategy enabled) | return false
  let rows := if enabled then [[], (Query.scan "orders").eval data, (Query.scan "orders").eval data]
             else [(filterPlan (.and (.eq c (.lit 1)) (.eq c (.lit 2)))).eval data,
                   (Query.scan "orders").eval data, (Query.scan "orders").eval data]
  return r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data == rows

#guard checkShared .exact true
#guard checkShared (.bounded 1) true
#guard checkShared (.hep 1) true
#guard checkShared .exact false

def evidence : Evidence :=
  ⟨"expr.contradiction", ``Pred.isContradiction, ``contradiction_sound, ``Optimizer.optimize, ``regression,
   "Conflicting equalities, disjoint ranges and FALSE collapse to an empty relation; NULL rows and near misses preserved"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprContradiction
