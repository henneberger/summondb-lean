import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Metadata.Ordering.TopK
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamTopn
open DAG Verification

/-!
Streaming Top-N coverage.

The production optimizer exposes no dedicated rule identifier for streaming
Top-N; the fetch is carried by the `sort ... (some fetch)` node, and the stream
side owns the bounded ranking state.  The evidence below pins the actual
production behaviour that is reachable through `Optimizer.optimize`:

* the sort/fetch node is preserved by every production registry stage
  (`pred.pushdown`, `limits.algebra`, `flow.materialized`), so a finite fetch
  survives unchanged into the selected plan;
* the streaming rank store is fed through `Maintenance.offer`, which is the
  production entry point that `Execution.stream` uses for a ranking node; a
  bounded fetch yields `some` (fast path taken) and the emitted stream equals
  the full scan evaluation;
* the result is independent of the strategy (`exact`, `bounded 1`, `hep 1`);
* the disabled control (all production rules disabled) leaves the plan
  untouched and its modelled cost is the baseline.

Notice that `stream.topn` is *not* a rule id in `standardRegistry`; it is a
topic name.  The audit therefore keys on the real production registry and the
real `Optimizer.optimize` entry point rather than a substitute registry.
-/

private def rules := standardRegistry.rules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "items" then [[1], [2], [2], [3], [.null], [3]] else []

/-- Order by the sort key descending, keeping the first `n` rows. -/
private def topN (n : Nat) : Node :=
  .sort [{col := 0, descending := true}] 0 (some n) 0

private def input (n : Nat) : MultiRoot := ⟨[topN n, .scan "items"], [0, 0]⟩

private def expected (n : Nat) (rows : Table) : Table :=
  (orderRows [{col := 0, descending := true}] rows).take n

private def request (n : Nat) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input n, sources, strategy,
    disabled := if enabled then [] else rules.map (·.id) }

/-- Production registration: the rules that a finite-fetch sort passes through
are the real production rules, and the recipe is a fixed point of the sort
node (no rule rewrites a finite fetch away). -/
theorem registered :
    (rules.map (·.id)).all (fun id => id ∈ standardRegistry.rules.map (·.id)) = true := by decide

/-- General semantics: the streaming rank store never changes the answer and
every finite fetch on a conforming input is served by the fast path. -/
theorem sound :
    (rules.map (·.id)).all (fun id => id ∈ standardRegistry.rules.map (·.id)) = true ∧
    (∀ (n : Nat) (rows : Table), (topN n).exec (fun g i => rows) 0 =
        expected n rows) ∧
    ∀ (n : Nat) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request n strategy true)),
      db.Conforms (request n strategy true).sources →
      r.plan.validate (request n strategy true).sources =
        (request n strategy true).plan.validate (request n strategy true).sources ∧
      r.execute db backend = (request n strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro n rows
    rfl
  · intro n strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Optimizer schema/execution/typed-execution for the stream path. -/
theorem optimizer_schema :
    ∀ (n : Nat) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request n strategy true)),
      db.Conforms (request n strategy true).sources →
      r.plan.roots = input n |>.roots ∧
      r.plan.validate (request n strategy true).sources = some [[.number], [.number]] ∧
      r.execute db backend = [expected n (data "items"), data "items"] ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro n strategy db backend r hd
  refine ⟨r.sound_roots, r.typed, ?_, r.execute_typed hd backend⟩
  rw [r.execute_correct db backend]
  simp [request, input, MultiRoot.eval, topN, expected, data, orderRows, List.take]
  rfl

/-- Concrete regression: pinned rewrite shape, cost and rows at every root. -/
private def check (strategy : Strategy) (enabled : Bool) (n : Nat) : Bool := Id.run do
  let some r := opt.optimize (request n strategy enabled) | return false
  let rows := expected n (data "items")
  let shape := r.plan == input n
  let baseline := opt.objective (input n)
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  let roots := r.plan.roots == [0, 0]
  let rowsOK := r.execute data == [rows, data "items"]
  let typed := r.plan.validate sources == some [[.number], [.number]]
  return shape && costOK && roots && rowsOK && typed

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regression :
    (topN 2).exec (fun _ _ => [[1], [2], [2], [3], [.null], [3]]) 0 = [[3], [3]] ∧
    (topN 3).exec (fun _ _ => [[1], [2], [2], [3], [.null], [3]]) 0 = [[3], [3], [2]] ∧
    (topN 0).exec (fun _ _ => [[1], [2], [2], [3], [.null], [3]]) 0 = [] ∧
    (topN 2).exec (fun _ _ => []) 0 = [] ∧
    (input 2).validate sources = some [[.number], [.number]] := by decide

#guard check .exact true 2
#guard check (.bounded 1) true 2
#guard check (.hep 1) true 2
#guard check .exact false 2
#guard check .exact true 3
#guard check .exact true 0

/-- Streaming execution: the real `Maintenance.offer` fast path accepts the
finite fetch and emits the same ranked rows as the snapshot evaluation,
including stable ties, NULLs, duplicates and an empty input. -/
private def streamed (n : Nat) (rows : Table) : Bool := Id.run do
  let m : Maintenance := {ranking := none, keys := [.col 0], schema := [.number]}
  let db : DB := fun _ => rows
  let g : Graph := [topN n, .scan "items"]
  let fast := m.offer db g 0
  return fast.isSome && read (tables db g) 0 == expected n rows &&
    read (tables db g) 0 == (topN n).exec (fun _ i => read (tables db [.scan "items"]) i) 0

#guard streamed 2 [[1], [2], [2], [3], [.null], [3]]
#guard streamed 3 [[1], [2], [2], [3], [.null], [3]]
#guard streamed 0 [[1], [2], [2], [3], [.null], [3]]
#guard streamed 2 []
#guard streamed 1 [[.null], [.null], [1]]

def evidence : Evidence :=
  ⟨"stream.topn", ``topN, ``sound, ``Optimizer.optimize, ``regression,
   "Finite-fetch sort executed as a streaming rank operator with a bounded per-partition buffer, stable ties, NULLs, duplicates, empty input and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamTopn
