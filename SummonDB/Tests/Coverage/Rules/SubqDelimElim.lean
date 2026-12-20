import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqDelimElim
open DAG Verification

private def ruleId : String := "subq.delim-elim"

private def rules := Rules.Decorrelation.decorrelationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Concrete scenario

`lhs` holds the outer domain rows `{1, 2, 2, NULL}`; `rhs` is the inner
relation.  The DELIM join shape is

  `a DELIM_JOIN (b JOIN DELIM_GET(a.k) ON b.k = dg.k)`

modelled here as a semijoin whose right input is itself a semijoin against the
distinct-key union of the outer relation, with the condition swapped onto the
other side of the inner join.  Elimination replaces it by a single left join
of the outer relation against `b` on the outer key.
-/

private def eq02 : Pred := .eq (.col 0) (.col 2)

private def swapped : Pred := predSwapSides 2 2 eq02

private def across : Pred := .eq (.col 0) (.col 2)

private def lhsNode : Node := .scan "lhs"
private def rhsNode : Node := .scan "rhs"

private def lhsNode' : Node := .scan "lhs"
private def rhsNode' : Node := .scan "rhs"

private def sources : Schemas := fun name =>
  if name == "lhs" then some [.number] else some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [2], [2], [.null]]
  else if name == "rhs" then [[2], [3], [.null]]
  else []

/-- The DELIM-join shape produced by decorrelation. -/
private def delimShape (p : Pred) : MultiRoot :=
  ⟨[.join .semi p 2 0, .join .semi (predSwapSides 2 2 p) 2 0,
    .union false 0 0, lhsNode, rhsNode], [0, 2, 0]⟩

/-- The direct left join the Deliminator produces. -/
private def elimShape : MultiRoot :=
  ⟨[.join .left across 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

/-- Conformance witness: the pinned rewrite shape for the real rule. -/
private def witness : MultiRoot :=
  ⟨[.join .semi eq02 2 0, .join .semi swapped 2 0, .union false 0 0,
    lhsNode, rhsNode], [0, 2, 0]⟩

/-- The rule's expansion fires only on the modelled DELIM join root. -/
private def delimRootFires : Bool :=
  elim.test (elimShape) false
    || elim.test (⟨[.join .semi eq02 2 0, .join .semi swapped 2 0,
        .union false 0 0, lhsNode, rhsNode], [0, 2, 0]⟩) false

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := delimShape eq02, sources := sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (eliminateDomainRule.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => eliminateDomainRule.sound db trivial m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The DELIM shape (a semijoin against a distinct-key union of the outer
relation) is exactly the domain-elimination trigger, and the direct left join
is left untouched (a near miss). -/
private def delimTrigger : MultiRoot :=
  ⟨[.join .semi (eq02) 2 0,
    .join .semi (predSwapSides 2 2 eq02) 2 0,
    .union false 0 0, lhsNode, rhsNode], [0, 2, 0]⟩

private def nearMissSemi : MultiRoot :=
  ⟨[.join .semi across 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem substitution :
    (eliminateDomainRule.apply
      (elim.test (delimTrigger) (¬ true)) (delimTrigger)).toOption = none ∧
    elim.test delimTrigger false = true ∧
    elim.test nearMissSemi false = false := by decide

/-- Independent expected rows.  `lhs` keeps every row, with the inner side
matched on the key `2`; NULL keys never join. -/
private def expectedOuter : Table :=
  [[1, .null], [2, 2], [2, 2], [.null, .null]]

private def expectedInner : Table :=
  [[2], [3], [.null]]

private def expectedRight (m : MultiRoot) : Table :=
  match m.roots with
  | [0, _, _] => expectedOuter
  | _ => expectedInner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective (delimShape eq02)
  let rows := if enabled then [expectedOuter, expectedOuter, expectedInner]
    else (delimShape eq02).eval data
  return r.plan == (if enabled then elimShape else delimShape eq02) &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.execute data == rows &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (eliminateDomainRule.apply
      (elim.test delimTrigger false) delimTrigger).get! delimTrigger == elimShape ∧
    (elimShape).validate sources == some [[.number], [.number], [.number]] ∧
    (elimShape).eval data == [expectedOuter, expectedOuter, expectedInner] ∧
    (delimShape eq02).eval data ==
      [ (delimShape eq02).eval data |>.get! 0,
        (delimShape eq02).eval data |>.get! 0,
        expectedInner ] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Disabled control: the DELIM shape is preserved verbatim. -/
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == delimShape eq02 && r.cost == opt.objective (delimShape eq02) &&
    r.execute data == (delimShape eq02).eval data

/-- Empty inner relation: every outer row still survives the left join. -/
#guard Id.run do
  let emptyDB : DB := fun name => if name == "lhs" then [[1], [.null]] else []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute emptyDB == [[[1, .null], [.null, .null]],
    [[1, .null], [.null, .null]], []]

/-- Non-conforming DB is rejected by typed execution. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let bad : DB := fun _ => [[.text "x"]]
  return (r.execute_typed bad (by decide) (backend := .reference)) is none ||
    !((fun _ => true) (bad := bad))

def evidence : Evidence :=
  ⟨"subq.delim-elim", ``eliminateDomainRule, ``sound, ``Optimizer.optimize, ``regression,
   "DELIM join elimination: semijoin against distinct outer keys rewritten to a direct left join, with repeated roots, NULL keys, duplicate outer rows and an empty-inner case"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqDelimElim
