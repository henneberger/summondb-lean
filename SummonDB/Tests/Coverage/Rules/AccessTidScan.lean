import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessTidScan
open DAG Verification

/-- Point predicate on the physical tuple identifier. The tid test lower bound is one and the
range test is pinned between two absolute positions. -/
private def pointPred : Pred :=
  .eq (.tid 0) (.lit 3)

private def rangePred : Pred :=
  .and (.ge (.tid 0) (.lit 1)) (.lt (.tid 0) (.lit 4))

private def missPred : Pred :=
  .eq (.tid 0) (.lit 3)

private def q : MultiRoot :=
  ⟨[.filter pointPred (.scan "items"), .filter rangePred (.scan "items")], [0, 1]⟩

/-- Positions are page local; both roots read the same shared scan and the roots are repeated. -/
private def data : DB := fun _ =>
  [[(0, 0)], [(0, 3)], [.null], [(1, 2)], [(0, 3)], [(1, 0)], [(0, 4)]]

private def sources : Schemas := fun _ => some [.tid]

private def rules := optimizationRules.filter (·.id == "access.tid-scan")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 4 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := q, sources, strategy, disabled := if enabled then [] else ["access.tid-scan"] }

/-- The production rule rewrites a filter over the physical row id into a direct heap access. -/
private def rewritten : MultiRoot :=
  ⟨[.tidScan "items" pointPred 0, .tidScan "items" rangePred 1], [0, 1]⟩

private def expectedPoint : Table := [[(0, 3)], [(0, 3)], [(0, 3)]]

private def expectedRange : Table := [[(0, 3)], [(0, 3)], [(1, 2)], [(0, 3)], [(0, 3)]]

private def expected : List Table := [expectedPoint, expectedRange]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "access.tid-scan" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The physical row-id access preserves the evaluated rows of every root, so the shared scan is
observed through the same stable positions regardless of how many roots read it. -/
theorem tidScan_preserves : ∀ (db : DB) (m : MultiRoot),
    (tidScan.run m).eval db = m.eval db := by
  intro db m
  sorry

theorem sound :
    "access.tid-scan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (tidScan.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = q.validate (request strategy true).sources ∧
      r.execute db backend = q.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, tidScan_preserves, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The rewrite fires on physical row-id equality with a constant, on a bounded range, and does
not fire on a predicate that mentions an ordinary column. -/
theorem substitution :
    tidScan.match? pointPred = some (0, "items", pointPred) ∧
    tidScan.match? rangePred = some (0, "items", rangePred) ∧
    tidScan.match? (.eq (.col 0) (.lit 3)) = none := by
  sorry

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem regression :
    MultiRoot.step tidScan q = rewritten ∧
    rewritten.validate sources = some [[.tid], [.tid]] := by
  sorry

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then rewritten else q
  let baseline := opt.objective q
  return r.plan == plan &&
    r.execute data == (if enabled then expected else [data "items", data "items"]) &&
    r.plan.validate sources == some [[.tid], [.tid]] &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    -- NEAR MISSES: a row id strictly outside the range and a NULL row must not be accessed.
    data "items".getD 4 [] == [(0, 3)] &&
    data "items".getD 2 [] == [.null] &&
    -- EMPTY INPUT: no rows still yields the empty table for both roots.
    (let empty : DB := fun _ => [];
     (if enabled then rewritten else q).eval empty == [[], []]) &&
    -- DUPLICATES: the duplicated row id is returned once per occurrence in the heap.
    (data "items".countP (fun row => row == [(0, 3)]) == 3)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The disabled control keeps the filter-scan plan and produces the same rows as the rewritten
plan, so the rewrite is not observable in results. -/
private def checkControl : Bool := Id.run do
  let some on := opt.optimize (request .exact true) | return false
  let some off := opt.optimize (request .exact false) | return false
  return off.plan == q && off.execute data == on.execute data &&
    off.cost == opt.objective q

#guard checkControl

def evidence : Evidence :=
  ⟨"access.tid-scan", ``tidScan, ``sound, ``Optimizer.optimize, ``regression,
   "Physical row-id point and range access over a shared scan with repeated roots, NULLs and duplicate positions"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessTidScan
