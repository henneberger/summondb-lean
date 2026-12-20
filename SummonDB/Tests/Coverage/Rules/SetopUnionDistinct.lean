import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.SetOperation.Registry

namespace SummonDB.Tests.Coverage.SetopUnionDistinct
open DAG Verification

private def rules := setOpCandidateRules.filter (·.id == "setop.union-distinct")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def lhs : MultiRoot :=
  ⟨[.values [.number] [[1], [2], [.null]]], [0]⟩

private def rhs : MultiRoot :=
  ⟨[.values [.number] [[4], [5]]], [0]⟩

private def separate : MultiRoot :=
  ⟨[.union false 0 1, .values [.number] [[1], [2], [.null]],
    .values [.number] [[4], [5]]], [0]⟩

private def overlap : MultiRoot :=
  ⟨[.union false 0 1, .values [.number] [[1], [1]],
    .values [.number] [[1], [2]]], [0]⟩

private def nullOverlap : MultiRoot :=
  ⟨[.union false 0 1, .values [.number] [[1], [.null]],
    .values [.number] [[.null]]], [0]⟩

private def expectedShape : MultiRoot :=
  ⟨[.union true 0 1, .values [.number] [[1], [2], [.null]],
    .values [.number] [[4], [5]]], [0]⟩

private def data : DB := fun _ => []

private def unionRows (b1 b2 : Table) : Table :=
  (b1 ++ b2).eraseDups

private def filterDisjoint : MultiRoot :=
  ⟨[.union false 0 1,
    .filter (.gt (.col 0) (.lit 15)) 2,
    .filter (.neg (.gt (.col 0) (.lit 15))) 3,
    .values [.number] [[17], [18]],
    .values [.number] [[3], [4]]], [0]⟩

private def filterOverlap : MultiRoot :=
  ⟨[.union false 0 1,
    .filter (.gt (.col 0) (.lit 15)) 2,
    .filter (.gt (.col 0) (.lit 15)) 3,
    .values [.number] [[17], [18]],
    .values [.number] [[17], [19]]], [0]⟩

private def shared : MultiRoot :=
  ⟨[.union false 0 2,
    .values [.number] [[1], [2]],
    .scan "other",
    .values [.number] [[4], [5]]], [0, 2, 0]⟩

private def request (p : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := p, sources, strategy,
    disabled := if enabled then [] else ["setop.union-distinct"] }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request separate strategy enabled) | return false
  let plan := if enabled then expectedShape else separate
  let baseline := opt.objective separate
  return r.plan == plan &&
    r.execute data == [unionRows [[1],[2],[.null]] [[4],[5]]] &&
    r.plan.validate sources == some [[.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

private def checkOverlap (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request overlap strategy enabled) | return false
  return r.plan == overlap &&
    r.execute data == [unionRows [[1],[1]] [[1],[2]]] &&
    r.plan.validate sources == some [[.number]]

private def checkNullOverlap (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request nullOverlap strategy enabled) | return false
  return r.plan == nullOverlap &&
    r.execute data == [unionRows [[1],[.null]] [[.null]]] &&
    r.plan.validate sources == some [[.number]]

private def checkFilterDisjoint (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request filterDisjoint strategy enabled) | return false
  let plan := if enabled then
    ⟨[.union true 0 1,
      .filter (.gt (.col 0) (.lit 15)) 2,
      .filter (.neg (.gt (.col 0) (.lit 15))) 3,
      .values [.number] [[17], [18]],
      .values [.number] [[3], [4]]], [0]⟩
    else filterDisjoint
  return r.plan == plan && r.plan.validate sources == some [[.number]]

private def checkFilterOverlap (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request filterOverlap strategy enabled) | return false
  return r.plan == filterOverlap && r.plan.validate sources == some [[.number]]

private def checkShared (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request shared strategy enabled) | return false
  let plan := if enabled then
    ⟨[.union true 0 2, .values [.number] [[1], [2]], .scan "other",
      .values [.number] [[4], [5]]], [0, 2, 0]⟩
    else shared
  return r.plan == plan && r.plan.validate (fun n => if n == "other" then some [.number] else some [.number]) == some [[.number], [.number], [.number]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.union-distinct" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.union-distinct" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (unionDistinctRule.run m).eval db = m.eval db) ∧
    ∀ (p : MultiRoot) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request p strategy true)),
      db.Conforms (request p strategy true).sources →
      r.execute db backend = p.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    cases m with
    | union all i j =>
      cases all with
      | true =>
        simp [unionDistinctRule, Expansion.run, DAG.Expansion.run]
      | false =>
        simp [unionDistinctRule]
    | _ => rfl
  · intro p strategy db backend r hd
    refine ⟨r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def checkUnionRows (b1 b2 : Table) : Bool :=
  unionRows b1 b2 == (b1 ++ b2).eraseDups

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regression :
    let out := unionDistinctRule.run separate
    out = expectedShape ∧
    out.validate sources = some [[.number]] ∧
    out.eval data = [unionRows [[1],[2],[.null]] [[4],[5]]] ∧
    (unionDistinctRule.run overlap) = overlap ∧
    (unionDistinctRule.run nullOverlap) = nullOverlap ∧
    (unionDistinctRule.run filterDisjoint).validate sources = some [[.number]] := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard checkOverlap .exact true
#guard checkOverlap (.bounded 1) true
#guard checkNullOverlap .exact true
#guard checkNullOverlap (.bounded 1) true
#guard checkFilterDisjoint .exact true
#guard checkFilterDisjoint (.bounded 1) true
#guard checkFilterOverlap .exact true
#guard checkFilterOverlap (.bounded 1) true
#guard checkShared .exact true
#guard checkShared (.bounded 1) true
#guard checkShared .exact false

#guard
  (let r := unionDistinctRule.run separate
   r.eval data = [unionRows [[1],[2],[.null]] [[4],[5]]])
#guard
  (let r := unionDistinctRule.run overlap
   r.eval data = [unionRows [[1],[1]] [[1],[2]]])

def evidence : Evidence :=
  ⟨"setop.union-distinct", ``unionDistinctRule, ``sound, ``Optimizer.optimize, ``regression,
   "UNION DISTINCT to UNION ALL for disjoint unique literal branches, complementary-filter nodup branches, with NULL, duplicates, overlap refusals and shared repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopUnionDistinct
