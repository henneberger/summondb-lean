import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqSjDupsweedout
open DAG Verification

/-!
# Contract test for the duplicate-weedout topic (`subq.sj-dupsweedout`)

-- GAP: production declares no rule, expansion, physical operator or plan marker for
-- "Remove duplicate t1 rows using temporary table (weedout)".  The decorrelation registry
-- offers `subq.sj-materialization` / `subq.sj-loosescan` / `subq.delim-elim`, but none of
-- them emits a weedout node or an outer-row-id temporary; `Rules/Join/UniqueElim.lean`
-- covers `join.semi-reduce` (inner-to-semi) and `Decorrelation/Strategies.lean` has the
-- certified `materializeSemi` lemma that collapsing a *duplicated* inner semijoin probe
-- side is exact.  This file therefore exercises that closest real primitive: a certified
-- plan may rewrite the duplicated right side `j ++ j` of a semijoin to a distinct spool
-- and still produce exactly the same rows for every database.
-/

private def rules := explorationRules.filter (·.id == "subq.sj-materialization")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- The duplicated right side models a join that would emit the same inner row twice
    (the situation duplicate weedout repairs). -/
private def dupRight : Graph := [.union false 0 1, .scan "rhs", .scan "rhs"]
private def lhsNode : Node := .scan "lhs"

private def input : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 3, lhsNode, .scan "rhs", .union false 2 2], [0, 3, 0]⟩

private def expected : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 2 0, .tableSpool 0, .union false 3 3, .union false 3 3,
    lhsNode, .scan "rhs", .union false 2 2], [0, 4, 0]⟩

private def data : DB := fun name =>
  if name == "lhs" then [[1], [4], [.null], [4], [9]]
  else [[1], [4], [.null], [4]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.sj-materialization"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "subq.sj-materialization" ∈ standardRegistry.rules.map (·.id) := by decide

/-! The certified all-database contract of the production primitive: probing a duplicated
probe side is the same as deduplicating it, including NULLs and duplicate outer rows. -/
theorem duplicated_semijoin_weedout (p : Pred) (l r : Table) :
    joinRows .semi p l (r ++ r).eraseDups = joinRows .semi p l r :=
  SummonDB.Rules.Decorrelation.materializeSemi p l r

theorem sound :
    "subq.sj-materialization" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((SummonDB.Rules.Decorrelation.semiMaterialize).toPass "subq.sj-materialization").run m).eval db =
        m.eval db ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ((SummonDB.Rules.Decorrelation.semiMaterialize).toPass "subq.sj-materialization").sound db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    expected.validate sources = input.validate sources ∧
    expected.eval data = input.eval data ∧
    input.eval data = [[[1]], [[4]], [[.null]], [[4]], [[]]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.plan == (if enabled then expected else input) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- The duplicated probe side must stay duplicated in the *input*: only a certified
-- equivalent rewrite may deduplicate, and `semiMaterialize` must not touch a non-semi join.
#guard (SummonDB.Rules.Decorrelation.semiMaterialize.toPass "subq.sj-materialization").apply
    [.join .inner (.eq (.col 0) (.col 2)) 0 1, lhsNode, .scan "rhs"] =
  [.join .inner (.eq (.col 0) (.col 2)) 0 1, lhsNode, .scan "rhs"]

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  match r.plan.roots with
  | [0, 4, 0] => return false
  | _ => return true

end SummonDB.Tests.Coverage.SubqSjDupsweedout
