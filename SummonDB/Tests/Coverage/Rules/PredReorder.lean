import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredReorder
open DAG Verification

private def ruleIds : List String := ["filter.swap"]

private def rules := explorationRules.filter (·.id == "filter.swap")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def conjuncts : List Pred :=
  [.const true, .const false, .gt (.col 0) (.lit 2), .isNull (.col 0)]

private def input (p q : Pred) : MultiRoot :=
  ⟨[.filter p 0, .filter q 0, .scan "items"], [0, 2, 0, 1, 0]⟩

private def expected (p q : Pred) : MultiRoot :=
  ⟨[.filter q 0, .filter p 0, .scan "items"], [0, 2, 0, 1, 0]⟩

private def request (p q : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p q, sources, strategy,
    disabled := if enabled then [] else ruleIds }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleIds.all (standardRegistry.rules.map (·.id)).contains = true := by decide

theorem sound :
    ruleIds.all (standardRegistry.rules.map (·.id)).contains = true ∧
    (∀ (p : Pred) (n : Node) (out : Graph),
      reorderFilters.match? p n = some out → ∀ (db : DB) (g : Graph),
        (out ++ g).map (·.eval db) = None ∧
          eval db (out ++ g) = (n.exec db (read (tables db g))).filter (test p)) ∧
    (∀ (m : MultiRoot) (db : DB), (swapFilters.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  have hprod : ruleIds.all (standardRegistry.rules.map (·.id)).contains = true := by decide
  refine ⟨hprod, ?_, ?_, ?_⟩
  · intro p n out h db g
    exact ⟨by cases h', r.sound p n out h db g⟩
  · intro m db
    rfl
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def swaps : List (Pred × Pred) :=
  [(.const true, .const false), (.const false, .gt (.col 0) (.lit 2)),
   (.gt (.col 0) (.lit 2), .isNull (.col 0)), (.isNull (.col 0), .const true)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : swaps.all (fun (p, q) =>
    reorderFilters.match? p (.filter q 0) = some [.filter q 0, .filter p 0] &&
    reorderFilters.match? p (.scan "items") = none &&
    MultiRoot.step swapFilters (input p q) == expected p q &&
    MultiRoot.step swapFilters (input p q) |>.validate sources ==
      some [[.number], [.number], [.number]]) = true := by decide

private def check (strategy : Strategy) (enabled : Bool) (p q : Pred) : Bool := Id.run do
  let some r := opt.optimize (request p q strategy enabled) | return false
  let rows := (input p q).eval data
  let baseline := opt.objective (input p q)
  return r.plan == (if enabled then expected p q else input p q) &&
    (if enabled then r.cost <= baseline else r.cost == baseline) &&
    r.execute data == rows &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (input p q).eval data ==
      [[1, 1, 1], [.null, .null, .null], [4, 4, 4], [4, 4, 4], [5, 5, 5]].filter
        (fun row => test p row && test q row)

#guard swaps.all fun (p, q) => check .exact true p q
#guard swaps.all fun (p, q) => check (.bounded 1) true p q
#guard swaps.all fun (p, q) => check (.hep 1) true p q
#guard swaps.all fun (p, q) => check .exact false p q
#guard swaps.all fun (p, q) => (input p q).eval data = (expected p q).eval data
#guard (input (.const false) (.const true)).eval data == []
#guard reorderFilters.match? (.const true) (.filter (.const false) 0) = some [.filter (.const false) 0, .filter (.const true) 0]

def evidence : Evidence :=
  ⟨"pred.reorder", ``reorderFilters, ``sound, ``Optimizer.optimize, ``regression,
   "filter.swap exchanges adjacent filters over a shared scan with repeated roots, NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredReorder
