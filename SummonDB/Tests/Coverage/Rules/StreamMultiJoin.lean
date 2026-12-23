import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage
import SummonDB.Catalog.Schedule
import SummonDB.Rules.Stream.Registry
import SummonDB.Optimizer.Request.Core
import SummonDB.Optimizer.Execution.Run
import SummonDB.Optimizer.Pipeline.Optimize

/-!

## `stream.multi-join` — the closest real production primitive

The production tree contains **no registered rule, topic ID or operator constructor** for
a single-operator multi-way streaming join, and no delta join:

* `standardRules` / `standardRegistry.rules` have no member with id `stream.multi-join`
  (`noRegistration` below is a `decide`d fact about the real registries).
* `SummonDB.IR.Relational.Node` only has binary `join` / `correlate`, so "all inputs of
  one operator sharing a key chain" cannot even be written down in the IR.
* `SummonDB.Stream.Maintenance.offer` is the executed streaming path for
  `.join .inner p i j`, and it only builds *binary* helpers (`sharedJoin`, `parents`,
  `indexedRewrite`, the event-time frontier, `lookup.probe`, and the salted/replicated
  binary join `saltedReplicatedJoin`).  Nothing keeps only the base inputs' state for a
  key chain, and nothing avoids join state entirely.

`-- GAP:` the multi-way / delta *state model* described by the topic is not implemented,
so this file emits **no** `Evidence` entry for it.

What is real, and what this test pins down, is the exact semantics such an operator must
reproduce:

1. the key-chain join `((A ⋈ B) ⋈ C)` on `k(a) = k(b) ∧ k(a) = k(c)`, evaluated through
   the production executor `Execution.runNode → Stream.Maintenance.offer` at the
   committed snapshot, checked against an **independently written** expected table with
   repeated keys, duplicate bag rows, NULL keys and an unmatched row;
2. the production incremental `JoinView` / `Delta.joinDelta` bilinear law, whose cross
   terms are exactly the per-change "look up matching rows of the others" step of a
   delta join — so one change to `A` emits its whole change in one operator step;
3. the negative boundary inputs (NULL key, near-miss key, empty inputs, duplicate rows,
   a key present in only some inputs) that a multi-way join must not match.

-/

namespace SummonDB.Tests.Coverage.StreamMultiJoin
open DAG SummonDB.Stream Physical Verification

/-! ### Registration: the topic has no registered rule -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem noRegistration :
    (standardRegistry.rules.map (·.id)).contains "stream.multi-join" = false ∧
    (standardRules.map (·.id)).contains "stream.multi-join" = false ∧
    (streamFamily.map (·.id)).contains "stream.multi-join" = false := by decide +kernel

/-! ### The three-way key-chain join and its explicit expected table -/

private def keyAB : Pred := .eq (.col 0) (.col 2)
private def keyAC : Pred := .eq (.col 0) (.col 4)

/-- `((A ⋈ B) ⋈ C)` on the shared key chain; emitted rows concatenate `a ++ b ++ c`. -/
private def chain : Graph :=
  [.join .inner keyAC 0 3, .join .inner keyAB 0 1, .scan "orders", .scan "payments",
   .scan "shipments"]

private def orders : Table :=
  [[1, 10], [1, 10], [2, 20], [3, 30], [.null, 40], [4, 50]]
private def payments : Table :=
  [[1, 100], [2, 200], [3, 300], [.null, 900]]
private def shipments : Table :=
  [[1, 7], [2, 8], [4, 9], [.null, 5]]

private def sources : Schemas
  | "orders" => some [.number, .number]
  | "payments" => some [.number, .number]
  | "shipments" => some [.number, .number]
  | _ => none

private def data : DB
  | "orders" => orders
  | "payments" => payments
  | "shipments" => shipments
  | _ => []

/-- Independently stated expected output of the three-way join:
`key 1` (twice, because `orders` has a duplicate), `key 2`; `3` has no shipment,
`4` has no payment, and the `.null` keys never match. -/
private def expected : Table :=
  [[1, 10, 1, 100, 1, 7],
   [1, 10, 1, 100, 1, 7],
   [2, 20, 2, 200, 2, 8]]

private def input : MultiRoot := ⟨chain, [0, 0]⟩
private def outputSchema : Schema :=
  [.number, .number, .number, .number, .number, .number]

/-! ### The committed snapshot and the maintenance state of the executing operator -/

private def start : DBSnapshot := DBSnapshot.ofDB data

private def maintenance : Maintenance :=
  {commit := some {base := start "orders", batches := []}, source := "orders", schema := [.number, .number]}

private def opt : Optimizer := {stats := {rows := fun _ => 4, selectivity := fun _ => 1000}}

private def request : OptimizationRequest :=
  {plan := input, sources, physicalDepth := some 0}

/-- Run the real executor (`Execution.runNode`) at the plan root and compare it with the
explicit expected table, the schema list, and the plain `Node.exec` evaluation. -/
private def checkRun (db : DB) : Bool := Id.run do
  let some r := opt.optimize request | return false
  let tablesAt := Execution.materialize {} r.policy db r.plan.graph
  let atRoot := (tablesAt 0).head!
  return r.plan == input && atRoot == expected && atRoot == (r.plan.eval db).head! &&
    MultiRoot.validate sources r.plan == some [outputSchema, outputSchema] &&
    r.plan.eval db == [expected, expected] && DAG.eval db chain == expected

#guard checkRun data

/-- The trusted streaming executor agrees with the plain evaluator for this inner-join
chain at the committed snapshot: `Maintenance.offer` returns the same certified table. -/
private def checkOffer (db : DB) : Bool := Id.run do
  let some r := opt.optimize request | return false
  let tables := read (DAG.tables db r.plan.graph)
  let some n := r.plan.graph.head? | return false
  let get := fun i => tables (i + 1)
  let viaStream := maintenance.offer db get n
  return viaStream.isSome && viaStream.map (·.val) == some (Node.exec db get n) &&
    viaStream.map (·.val) == some expected

#guard checkOffer data

/-! ### Near misses and empty-data boundaries -/

/-- Key chain not satisfied: `1` matches on `k(b)` but no payment shares the key with the
third input, so the three-way join is empty. -/
private def nearMiss : DB
  | "payments" => [[4, 4]]
  | _ => [[1, 1], [2, 2], [3, 3]]

/-- Only one input is populated: the key chain produces no rows. -/
private def onlyOrders : DB := fun name => if name == "orders" then orders else []

/-- Every input empty. -/
private def nothing : DB := fun _ => []

private def nearMissChain : Graph :=
  [.join .inner keyAC 1 2, .join .inner keyAB 0 1, .scan "orders", .scan "payments",
   .scan "shipments"]

#guard DAG.eval nearMiss nearMissChain == []
#guard DAG.eval onlyOrders chain == []
#guard DAG.eval nothing chain == []
#guard DAG.eval nothing chain == DAG.eval onlyOrders nearMissChain

-- NULL keys must not join: restricting the inputs to their NULL-key rows yields nothing,
-- while the corresponding integer key `1` yields the explicit pair rows.
#guard DAG.eval (fun _ => [[.null, 1], [.null, 2]]) nearMissChain == []
#guard DAG.eval (fun _ => [[1, 1]]) [.join .inner keyAB 1 2, .scan "a", .scan "b", .scan "c"] == [[1, 1, 1, 1]]

/-! ### Incremental update: one changed input, one operator step -/

private def updOrders : Delta := Delta.upsert [2, 20] [2, 21]
private def updPayments : Delta := Delta.insert [2, 200]
private def updShipments : Delta := Delta.delete [2, 8]

private def state : JoinView := JoinView.init keyAB (Snapshot.ofTable orders) (Snapshot.ofTable payments)

/-- The production bilinear law `Δ(A ⋈ B) = ΔA ⋈ B + A ⋈ ΔB + ΔA ⋈ ΔB` is exactly the
per-change "probe the other inputs" step of a delta join; all three terms are needed. -/
private def checkDelta (dOrders dPayments : Delta) : Bool := Id.run do
  let (_, out) := state.step dOrders dPayments
  let direct := Delta.compact (Delta.joinDelta keyAB state.left state.right dOrders dPayments)
  return Delta.sameWeights out direct &&
    Delta.sameWeights out (Delta.compact (Delta.join keyAB dOrders state.right.entries ++
      Delta.join keyAB state.left.entries dPayments ++
      Delta.join keyAB dOrders dPayments))

#guard checkDelta updOrders []
#guard checkDelta [] updPayments
#guard checkDelta updOrders updPayments
#guard checkDelta updOrders updShipments
#guard -- cross term only: both sides change together and must still emit the match
  Delta.sameWeights (Delta.compact (Delta.join keyAB (Delta.insert [2, 20]) (Delta.insert [2, 200])))
    (Delta.join keyAB (Delta.insert [2, 20]) (Delta.insert [2, 200])) &&
  Delta.join keyAB (Delta.insert [2, 20]) (Delta.insert [1, 100]) == [] &&
  Delta.join keyAB (Delta.insert [.null, 20]) (Delta.insert [.null, 200]) == []

/-- One committed upsert to `orders` is reflected by the streamed scan offer on the same
operator state, and the new committed snapshot yields the updated three-way table. -/
private def moved : Commit := {base := start "orders", batches := [⟨1, Delta.upsert [2, 20] [2, 21]⟩]}

private def checkCommit : Bool := Id.run do
  let db' := fun name => if name == "orders" then moved.current.toTable else data name
  let expected' : Table :=
    [[1, 10, 1, 100, 1, 7], [1, 10, 1, 100, 1, 7], [2, 21, 2, 200, 2, 8]]
  let some r := opt.optimize request | return false
  let tables := read (DAG.tables db' r.plan.graph)
  let some n := r.plan.graph.head? | return false
  let viaStream := ({maintenance with commit := some moved}).offer db' (fun i => tables (i + 1)) n
  let got := DAG.eval db' chain
  return moved.mode [.col 0] == .retract && Delta.sameWeights moved.changes (Delta.upsert [2, 20] [2, 21]) &&
    db' "orders" != data "orders" && got.length == expected'.length &&
    expected'.all (fun row => got.count row == expected'.count row) &&
    got != expected && viaStream.map (·.val) == some got &&
    r.plan.eval db' == [got, got]

#guard checkCommit

/-! ### Soundness of the production primitives this chain is built from -/

theorem sound :
    (standardRegistry.rules.map (·.id)).contains "stream.multi-join" = false ∧
    (∀ (db : DB), DAG.eval db chain = (MultiRoot.eval db input).head!) ∧
    (∀ (p : Pred) (sL sR : Snapshot) (dL dR : Delta),
      ((JoinView.init p sL sR).step dL dR).2 =
        Delta.compact (Delta.joinDelta p sL sR dL dR)) ∧
    ∀ (sL sR : Snapshot) (p : Pred), sL.Valid → sR.Valid →
      ∀ r : Row, (Snapshot.join p sL sR).weight r =
        Delta.weight (Delta.join p sL.entries sR.entries) r := by
  refine ⟨noRegistration.1, ?_, ?_, ?_⟩
  · intro db
    rfl
  · intro p sL sR dL dR
    rfl
  · intro sL sR p _ _ r
    exact Snapshot.weight_join p sL sR r

end SummonDB.Tests.Coverage.StreamMultiJoin
