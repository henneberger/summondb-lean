import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopToFilter
open DAG Verification

/-! ## Production rule identity

`setop.to-filter` is registered in `SummonDB.Rules.SetOperation.Registry` and is enabled only for
`.intersect true` (INTERSECT ALL) nodes whose two inputs are both ordinary `.filter` nodes over
the same source node.  The rewrite replaces the set operation with a single filter carrying the
conjunction of the two predicates.
-/

private def rules := setOpCandidateRules.filter (·.id == "setop.to-filter")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

/-- Both branches are filters over the *same* source node (`0`); node `1` is one branch, node `2`
the other, so the shared source keeps root references pointing at the identical node. -/
private def input (p q : Pred) : MultiRoot :=
  ⟨[.intersect true 1 2, .filter p 0, .filter q 0, .scan "items"], [1, 3, 1]⟩

private def expected (p q : Pred) : MultiRoot :=
  ⟨[.filter (.and p q) 0, .scan "items"], [0, 0]⟩

private def p0 : Pred := .gt (.col 0) (.lit 1)
private def q0 : Pred := .lt (.col 0) (.lit 5)

private def request (p q : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p q, sources, strategy,
    disabled := if enabled then [] else ["setop.to-filter"] }

private theorem read_of_asFilter_setop :
    ∀ (db : DB) (i : Nat) (p : Pred) (k : Nat),
      DAG.prior (⟨[.filter p k], 0⟩ : MultiRoot) i = .filter p k →
      DAG.read (DAG.tables db (DAG.mkGraph [.filter p k])) i =
        (DAG.read (DAG.tables db (DAG.mkGraph [.filter p k])) k).filter (test p) := by
  intro db i p k h
  have := DAG.prior_exec db (DAG.mkGraph [.filter p k]) i
  rw [h] at this
  exact this.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.to-filter" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.to-filter" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
        (setOpToFilterRule.apply g n).result db g = Node.exec db g n) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request p0 q0 strategy true)),
      db.Conforms (request p0 q0 strategy true).sources →
      r.plan.validate (request p0 q0 strategy true).sources =
        input p0 q0 |>.validate (request p0 q0 strategy true).sources ∧
      r.execute db backend = (input p0 q0).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n => setOpToFilterRule.sound db g n, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Rule semantics: same source admitted, different source rejected -/

theorem same_source_rewrites :
    setOpToFilterRule.apply (DAG.mkGraph [.scan "items", .filter p0 0, .filter q0 0])
      (.intersect true 1 2) =
      .keep (.filter (.and p0 q0) 0) := by decide

/-- Near miss: the two branches read *different* source nodes, so the rewrite must not fire. -/
theorem different_source_kept :
    setOpToFilterRule.apply (DAG.mkGraph [.scan "a", .scan "b", .filter p0 0, .filter q0 1])
      (.intersect true 2 3) =
      .keep (.intersect true 2 3) := by decide

/-- Near miss: INTERSECT DISTINCT keeps its deduplicating match-bag semantics and is not
eligible; the predicate only admits `.intersect true`. -/
theorem distinct_not_eligible :
    setOpToFilterRule.apply (DAG.mkGraph [.scan "items", .filter p0 0, .filter q0 0])
      (.intersect false 1 2) =
      .keep (.intersect false 1 2) := by decide

/-- Near miss: a non-filter branch blocks the rule. -/
theorem non_filter_branch_kept :
    setOpToFilterRule.apply (DAG.mkGraph [.scan "items", .filter p0 0, .scan "items"])
      (.intersect true 1 2) =
      .keep (.intersect true 1 2) := by decide

#guard (setOpCandidateRules.filter (·.id == "setop.to-filter")).length == 1
#guard !(setOpCandidateRules.any (fun r => r.id == "setop.to-filter" &&
  match r with | .ofExpansion e => false | _ => true))

/-! ## Concrete regression at the pinned rewrite shape -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step setOpToFilterRule (input p0 q0) = expected p0 q0 ∧
    (MultiRoot.step setOpToFilterRule (input p0 q0)).validate (request p0 q0 .exact true).sources =
      some [[.number], [.number]] := by decide

private def expectedRows : Table := [[4], [4]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request p0 q0 strategy enabled) | return false
  let baseline := opt.objective (input p0 q0)
  let plan := if enabled then expected p0 q0 else input p0 q0
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return r.plan == plan && costOK &&
    r.plan.validate sources == some [[.number], [.number]] &&
    r.execute data == [expectedRows, data "items", expectedRows] &&
    List.Forall₂ Table.Conforms (r.execute data) r.input.schemas

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Empty data and NULL rows through the real optimizer: the conjunction is three-valued, so
NULL rows are dropped and duplicates are preserved (INTERSECT ALL, not DISTINCT). -/
#guard Id.run do
  let empty : DB := fun _ => []
  let withNulls : DB := fun _ => [[.null], [2], [4], [.null], [4]]
  let some r1 := opt.optimize (request p0 q0 .exact true) | return false
  let some r2 := opt.optimize (request (.and p0 q0) (.not q0) .exact true) |
    return false
  return r1.execute empty == [[], [], []] &&
    r1.execute withNulls == [expectedRows, [[.null], [2], [4], [.null], [4]], expectedRows] &&
    r2.execute data == [[], data "items", []] &&
    r1.cost < opt.objective (input p0 q0)

/-- Disabled control leaves the INTERSECT ALL plan, and its rows still equal the filter row set
by `sound`, so disabling never changes observable results. -/
#guard Id.run do
  let some on := opt.optimize (request p0 q0 .exact true) | return false
  let some off := opt.optimize (request p0 q0 .exact false) | return false
  return off.plan == input p0 q0 && off.execute data == on.execute data &&
    off.cost == opt.objective (input p0 q0)

def evidence : Evidence :=
  ⟨"setop.to-filter", ``setOpToFilterRule, ``sound, ``Optimizer.optimize, ``regression,
   "INTERSECT ALL of two filters over one shared scan collapses to a single filter with the \
    conjunction; distinct, non-filter and different-source near misses are rejected; \
    NULLs, duplicates, empty tables and repeated roots pinned with exact/bounded/hep and a \
    disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopToFilter
