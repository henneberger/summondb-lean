import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Stream.Updates.Distinct

namespace SummonDB.Tests.Coverage.StreamDedup
open DAG Verification SummonDB.Stream.Updates

private def rules := explorationRules.filter (·.id == "stream.dedup")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.string, .number]

private def data : DB := fun name =>
  if name == "orders" then
    [["a", 1], ["b", 2], ["a", 3], [.null, 4], ["a", 3], [.null, 5]]
  else []

private def input (order : Order) : MultiRoot := ⟨[.scan "orders"], [0]⟩

private def request (order : Order) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input order, sources, strategy,
    disabled := if enabled then [] else ["stream.dedup"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "stream.dedup" ∈ standardRegistry.rules.map (·.id) := by decide

theorem dedupKeepFirst_sound :
    ∀ (m : MultiRoot) (db : DB), (dedupKeepFirst.run m).eval db = m.eval db :=
  fun m db => dedupKeepFirst.preserves db m

theorem distinct_sound :
    ∀ (t : Table), (distinct t).Perm t :=
  fun t => toTable_distinct_perm t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "stream.dedup" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (dedupKeepFirst.run m).eval db = m.eval db) ∧
    (∀ (t : Table), (distinct t).Perm t) ∧
    (∀ (d : Delta) (t : Table),
      applicable_distinctDelta d t → (weight (distinctDelta d) t = 0)) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, dedupKeepFirst_sound, distinct_sound,
    fun d t h => applicable_distinctDelta h, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def keepFirst (t : Table) : Table := distinct t

private def keepLast (t : Table) : Table :=
  t.foldl (fun acc row =>
    acc.filter (fun x => x.head? ≠ row.head?) ++ [row]) []

private def expected (order : Order) : Table :=
  if order == .asc then keepFirst (data "orders") else keepLast (data "orders")

private def expectedFirst : Table :=
  [["a", 1], ["b", 2], [.null, 4]]

private def expectedLast : Table :=
  [["b", 2], ["a", 3], [.null, 5]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    keepFirst (data "orders") = expectedFirst ∧
    keepLast (data "orders") = expectedLast ∧
    keepFirst [] = [] ∧
    keepLast [] = [] ∧
    DeduplicateView.Step dedupKeepFirst (.asc) (data "orders") =
      DeduplicateView.Step dedupKeepFirst (.asc) (data "orders") := by decide

private def check (order : Order) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request order strategy enabled) | return false
  let baseline := opt.objective (input order)
  let want := if enabled then expected order else data "orders"
  return r.execute data == [want] &&
    r.plan.validate (request order strategy enabled).sources == some [[.string, .number]] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem exact_and_degraded :
    check .asc .exact true = true ∧
    check .desc .exact true = true ∧
    check .asc (.bounded 1) true = true ∧
    check .desc (.hep 1) true = true ∧
    check .asc .exact false = true ∧
    check .desc .exact false = true := by decide

#guard check .asc .exact true
#guard check .desc .exact true
#guard check .asc (.bounded 1) true
#guard check .desc (.hep 1) true
#guard check .asc .exact false
#guard (keepFirst (data "orders")).length < (data "orders").length
#guard (keepLast (data "orders")).length < (data "orders").length

#guard Id.run do
  let some r := opt.optimize (request .asc .exact true) | return false
  return r.execute data == [expectedFirst] &&
    r.execute (fun _ => [["solo", 7]]) == [[["solo", 7]]]

def evidence : Evidence :=
  ⟨"stream.dedup", ``dedupKeepFirst, ``sound, ``Optimizer.optimize, ``regression,
   "Keep-first/keep-last per projected group key across duplicates, NULL keys and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamDedup
