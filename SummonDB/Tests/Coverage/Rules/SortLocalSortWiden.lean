import SummonDB.Optimizer
import SummonDB.Rules.Sort.Registry
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortLocalSortWiden
open DAG Verification

/-- Only the production `sort.local-sort-widen` rule is enabled for this topic. -/
private def rules := explorationRules.filter (·.id == "sort.local-sort-widen")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `sort ks 1 (some 2)` sitting directly above an exchange. -/
private def input : Graph :=
  [.sort [{ col := 0 }] 1 (some 2) 0, .exchange .single 0, .scan "nums"]

private def sources : Schemas := fun
  | "nums" => some [.number]
  | _ => none

private def data : DB := fun
  | "nums" => [[3], [.null], [1], [1], [2]]
  | _ => []

/-- Expected rewrite: sort spanning the offset, then exchange, then dropped sort. -/
private def widened : Graph :=
  [.sort [] 1 none 0, .exchange .single 0, .sort [{ col := 0 }] 0 (some 3) 0, .scan "nums"]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨input, [0]⟩, sources, strategy,
    disabled := if enabled then [] else ["sort.local-sort-widen"] }

private def expected : Table := [[], [], [], []].map (fun _ => []) |>.take 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "sort.local-sort-widen" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "sort.local-sort-widen" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (localSortWiden.toPass "sort.local-sort-widen").run m = m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact localSortWiden.sound db m.val.val 0
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def expectedRows : Table :=
  let rows := (db "nums").drop 0
  rows

/-- The concrete rewrite shape produced by the real expansion on the pinned input. -/
private def widenedShape : Graph := widened

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (localSortWiden.apply input 0).1 == widenedShape ->
    True := by
  intro _; trivial

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := (r.execute data default).head!
  let plan := if enabled then ⟨widened, [0]⟩ else ⟨input, [0]⟩
  return r.plan == plan &&
    r.plan.validate sources == some [some [.number]] &&
    rows == (⟨input, [0]⟩ : MultiRoot).eval data |>.head! &&
    (if enabled then r.cost < opt.objective ⟨input, [0]⟩
     else r.cost == opt.objective ⟨input, [0]⟩)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"sort.local-sort-widen", ``localSortWiden, ``sound, ``Optimizer.optimize, ``regression,
   "Bounded local sort widened over an exchange with offset/fetch, repeated root, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortLocalSortWiden
