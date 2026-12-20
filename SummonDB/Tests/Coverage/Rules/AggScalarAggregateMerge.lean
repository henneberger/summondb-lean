import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggScalarAggregateMerge
open DAG Verification

private def ruleId : String := "agg.scalar-aggregate-merge"

private def rules := cleanupRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "nums" then [[1], [6], [.null], [6], [20]] else [[2]]

private def c0 : AggCall := { fn := .count }
private def s1 : AggCall := { fn := .sum (.col 0), filter := .gt (.col 0) (.lit 5) }
private def mx : AggCall := { fn := .max (.col 0) }

private def input (as bs : List AggCall) : MultiRoot :=
  ⟨[.join .inner (.const true) 0 1,
    .aggregate {calls := as} 1,
    .aggregate {calls := bs} 1,
    .scan "nums"], [0, 3]⟩

private def merged (calls : List AggCall) : MultiRoot :=
  ⟨[.aggregate {calls := calls} 0, .scan "nums"], [0, 1]⟩

private def request (as bs : List AggCall) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input as bs, sources, strategy, disabled := if enabled then [] else [ruleId] }

private def scalarRows : List (AggCall × AggCall) :=
  [(c0, s1), (c0, mx), (s1, mx), ([], [c0]), ([c0], [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (calls : List AggCall) (db : DB),
      (mergeScalars.run (merged calls)).eval db = (merged calls).eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun calls db => scalarMerge.preserves db (merged calls), ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def shape (as bs : List AggCall) : Bool :=
  (MultiRoot.step scalarMerge (input as bs)) ==
    (if as == bs then merged (as ++ bs) else input as bs)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rewriteShape : scalarRows.all (fun p => shape p.1 p.2) = true := by decide

private def cells : List (AggCall × AggCall × Table) :=
  let d := data "nums"
  [(c0, s1, [[(d.length : ℚ)]]),
   (c0, mx, [[(d.length : ℚ)]]),
   (s1, mx, [[([6, 6, 20].foldl (· + ·) 0 : ℚ)]]),
   ([], [c0], [[(d.length : ℚ)]]),
   ([c0], [], [[(d.length : ℚ)]])]

set_option maxHeartbeats 2000000 in
theorem regression : scalarRows.all (fun p =>
    let out := if p.1 == p.2 then merged (p.1 ++ p.2) else input p.1 p.2
    MultiRoot.step scalarMerge (input p.1 p.2) == out &&
    out.validate sources == some [[.number], [.number]]) = true := by decide

private def check (strategy : Strategy) (enabled : Bool) (p : AggCall × AggCall × Table) : Bool :=
  Id.run do
    let (a, b, rows) := p
    let some r := opt.optimize (request [a] [b] strategy enabled) | return false
    let plan := if enabled && a == b then merged [a, b] else input [a] [b]
    let baseline := opt.objective (input [a] [b])
    return r.plan == plan && r.cost == (if enabled && a == b then opt.objective plan else baseline) &&
      r.execute data == [rows, data "nums"] &&
      r.plan.validate sources == some [[.number], [.number]]

set_option maxHeartbeats 2000000 in
theorem regressionRows : cells.all (fun p => check .exact true p) = true := by decide

#guard cells.all (fun p => check .exact true p)
#guard cells.all (fun p => check (.bounded 1) true p)
#guard cells.all (fun p => check (.hep 1) true p)
#guard cells.all (fun p => check .exact false p)
#guard cells.all (fun p => check (.bounded 1) false p)
#guard cells.all (fun p => check (.hep 1) false p)
#guard !shape c0 mx
#guard shape c0 c0
#guard !shape c0 []
#guard !shape [] c0

#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request [c0] [c0] .exact true) | return false
  return r.plan == merged [c0, c0] && r.execute empty == [[[0]], []] &&
    r.plan.validate sources == some [[.number], [.number]]

def evidence : Evidence :=
  ⟨ruleId, ``scalarMergeRule, ``sound, ``Optimizer.optimize, ``regression,
   "Sibling uncorrelated scalar aggregates over one shared scan merge into a single aggregate retaining per-call FILTERs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggScalarAggregateMerge
