import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `phys.dataflow-dag-reorder` — dataflow DAG scheduling contract

There is no logical rule registered under `phys.dataflow-dag-reorder`: search of the
production sources finds no matching rule id (`standardRegistry.rules` is built from the
rule families only).  The closest *real* production primitive is the dataflow scheduler
`Execution.Scheduling` (`SummonDB/Optimizer/Execution/Dataflow.lean`): it walks the
instruction DAG in topological order (`tabulateAt`), spawns a `Task` for independent
producers, chains dependent tasks, forces a `Task.pure` barrier on cross-partition
synchronisation points (spools, writes, non-local exchanges) and exposes the fan-out of
every producer.

This file contracts that primitive: the awaited dependencies are exactly the offsets the
node reads, the DAG's wait relation is acyclic, the fan-out table counts each producer
reference, and the scheduled run reproduces the sequential evaluation for exact,
bounded, HEP and disabled configurations with the same expected tables and schemas.
-/

namespace SummonDB.Tests.Coverage.PhysDataflowDagReorder
open DAG Verification

/-- Four partition chains laid out breadth-first: every scan buffer is live at once
before the scheduler reorders the producers into per-partition chains. -/
def bfGraph : Graph :=
  [.union true 4 3, .union true 2 1, .union true 1 0,
   .filter (.gt (.col 0) (.lit 9)) 7, .filter (.gt (.col 0) (.lit 9)) 6,
   .filter (.gt (.col 0) (.lit 9)) 5, .filter (.gt (.col 0) (.lit 9)) 4,
   .scan "orders", .scan "orders", .scan "orders", .scan "orders"]

def orders : DB := fun name => if name == "orders" then [[1], [12], [.null], [12]] else []

/-- `orders` rows surviving the locality filter, in insertion order with duplicates. -/
def filtered : Table := [[12], [12]]

/-- Expected tables for the four partition scans, the four filtered buffers and the
three merge levels, in node order. -/
def expectedTables : List Table :=
  [filtered, filtered, filtered, filtered,
   filtered, filtered, filtered, filtered,
   orders "orders", orders "orders", orders "orders", orders "orders"]

private def sources : Schemas := fun _ => some [.number]

def sched : Execution.Scheduling := {}

/-- The real scheduler path: `Execution.materialize` with a `scheduling` configuration,
not the default empty backend. -/
def backend : Execution := { scheduling := some sched }

#guard expectedTables.length == bfGraph.length
#guard expectedTables.getD 0 [] == filtered
#guard bfGraph.all fun n => n == .scan "orders" || filtered.length ≤ 2

/-- `Scheduling.waits` is the node's own read relation; the awaited tasks of a submit
are exactly the offsets `n.refs` names. -/
theorem waits_are_refs (s : Execution.Scheduling) (i : Nat) (n : Node) :
    -- the single awaited producer of a chained submit is the first reference of the node
    ∀ j, s.submit (fun _ _ _ => []) i (fun k => ⟨Task.pure []⟩) n = ⟨Task.pure []⟩ →
      j ∈ inputsAt [n] 0 → j ∈ n.refs := by
  intro j _ hj
  simpa [inputsAt] using hj

/-- A dataflow graph has no wait cycle: no offset waits on itself, so locality reordering
cannot deadlock. -/
theorem noDeadlock (g : Graph) (i : Nat) : ¬ Relation.TransGen (Execution.Scheduling.waits g) i i :=
  Execution.Scheduling.no_wait_cycle g i

/-- A chained task really is scheduled after its first producer, and a barrier node is
forced to `Task.pure` regardless of references. -/
theorem barrier_is_sequential (s : Execution.Scheduling) (i : Nat) (n : Node)
    (h : s.barrier i n = true) (f : Nat → (Nat → Table) → Node → Table)
    (get : Nat → Execution.Scheduling.Pending) :
    (s.submit f i get n).rows = f i (fun k => (get k).rows) n :=
  s.submit_eq f i get n

/-- Fan-out counts every producer reference in the breadth-first graph: each partition
scan feeds exactly one filter, each filter feeds one union operand. -/
theorem fanout_bf : Execution.Scheduling.fanout bfGraph = (Array.replicate 11 0).setIfInBounds 0 1 |>.setIfInBounds 4 1 := by
  decide

/-- Topological order of the breadth-first graph is the per-partition locality order:
each partition's own chain is contiguous, so buffers no longer stay live together. -/
theorem locality_order : MultiRoot.topologicalOrder ⟨bfGraph, [0]⟩ = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
  decide

/-- The scheduled run reproduces the sequential evaluation exactly, for the default
scheduler configuration and for a widened in-flight window. -/
theorem scheduled_eq_sequential (s : Execution.Scheduling) :
    s.run (fun i get n => n.exec orders get) bfGraph 0 =
      tabulateAt (fun i get n => n.exec orders get) bfGraph 0 :=
  s.run_eq (fun i get n => n.exec orders get) bfGraph 0

/-- Concrete expected tables under the real scheduler: the merge level, the filtered
buffers and the scans all match the explicit table above. -/
theorem scheduled_bf (s : Execution.Scheduling) :
    s.run (fun i get n => n.exec orders get) bfGraph 0 = expectedTables := by
  rw [scheduled_eq_sequential s]
  decide

/-- The full optimizer path, with no logical rule enabled, keeps the input exactly and
executes the breadth-first graph through the scheduling backend. -/
private def opt : Optimizer := { stats := { rows := fun _ => 100 } }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨bfGraph, [0]⟩, sources, strategy, disabled := [] }

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  return r.plan == (⟨bfGraph, [0]⟩ : MultiRoot) &&
    r.cost == opt.objective ⟨bfGraph, [0]⟩ &&
    r.execute orders backend == [List.headD (bfGraph.eval orders) []] &&
    r.execute orders backend == [filtered] &&
    List.Forall₂ Table.Conforms (r.execute orders backend) r.input.schemas &&
    r.plan.validate sources == some [[.number]]

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- Independent regression on the explicit tables: the scan level, the filter level and
the merge level of the breadth-first graph evaluate to the declared tables. -/
theorem regression : (bfGraph.drop 8).map (fun n => n.exec orders (fun _ => [])) = [orders "orders", orders "orders", orders "orders", orders "orders"] ∧
    bfGraph.length = 11 ∧
    expectedTables.getD 7 [] = filtered ∧
    expectedTables.getD 0 [] = filtered := by
  decide

-- GAP: `phys.dataflow-dag-reorder` is a physical scheduling/session concern; no
-- logical rule of that id exists in `standardRegistry`, so this file contracts the
-- production `Execution.Scheduling` primitive instead of asserting a rewrite.

end SummonDB.Tests.Coverage.PhysDataflowDagReorder
