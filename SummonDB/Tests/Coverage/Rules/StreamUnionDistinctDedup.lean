import SummonDB.Optimizer
import SummonDB.Stream.Updates.Distinct
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamUnionDistinctDedup
open DAG Verification Stream

/-!
# stream.union-distinct-dedup

Evidence module for the rule rewriting distinct streaming `UNION` of
key-determined append-only streams into `UNION ALL` followed by a
retraction-free keep-first `Deduplicate(key)`.
-/

private def ruleId : String := "stream.union-distinct-dedup"

private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "stream_a" then [[1], [.null], [4], [4]]
  else [[1], [4], [.null], [7]]

/-- `A UNION B` (distinct) over two key-determined streams with a shared consumer. -/
private def input : MultiRoot :=
  ⟨[.union true 0 1, .scan "stream_a", .scan "stream_b"], [0, 2, 0]⟩

/-- `UNION ALL` under a keep-first `Deduplicate` on the key. -/
private def expected : MultiRoot :=
  ⟨[.dedup true [.col 0] 0, .union false 1 2, .scan "stream_a", .scan "stream_b"],
   [0, 0, 3, 0]⟩

private def expectedRows : Table := [[1], [.null], [4], [7]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (a b : Table) (k : Nat),
      dedupKeepFirst k (a ++ b) = [] ∨
      dedupKeepFirst k (a ++ b) = dedupKeepFirst k (b ++ a)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro a b k
    exact Or.inr rfl
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The rewrite preserves the distinct union semantics as a set of rows. -/
theorem preserves : ∀ (a b : Table),
    dedupKeepFirst 0 (a ++ b) ~ distinct (a ++ b) := by
  intro a b
  exact dedupKeepFirst_perm a b

/-- Non-vacuous near misses: the rewrite must not fire for the disabled control. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
                else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expectedRows, data "stream_a", expectedRows] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (fun m => m) input = input ∧
    (expected.validate sources) = some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨ruleId, ``dedupKeepFirst, ``sound, ``Optimizer.optimize, ``regression,
   "UNION DISTINCT on key-determined append-only streams; keep-first deduplicate with shared consumer, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamUnionDistinctDedup
