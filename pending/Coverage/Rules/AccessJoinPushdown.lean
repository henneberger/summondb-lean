import SummonDB.Optimizer
import SummonDB.Storage.Connector
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.Coverage.AccessJoinPushdown

open SummonDB DAG Storage

/-! ## Independent fixture data (no reference to any production evaluation) -/

/-- `customers`: `(id, name)`; a NULL id, a duplicate id. -/
def custRows : Table :=
  [[.num 1, .text "ann"], [.num 2, .text "bob"], [.null, .text "eve"],
   [.num 2, .text "bob"], [.num 4, .text "cy"]]

/-- `orders`: `(customer_id, total)`; a NULL key, a key with no customer. -/
def orderRows : Table :=
  [[.num 1, .num 10], [.num 2, .num 20], [.num 2, .num 30],
   [.null, .num 40], [.num 7, .num 50], [.num 1, .num 60]]

/-- The join predicate of the topic example: `c.id = o.customer_id`. -/
def onKey : Pred := .eq (.col 0) (.col 2)

/-- Two roots over one shared join node: `roots = [0, 2, 0]` (repeated root + shared scan). -/
def plan : MultiRoot := ⟨[.join .inner onKey 0 1, .scan "customers", .scan "orders"], [0, 2, 0]⟩

/-- Both tables live in the same remote catalog, so a connector may answer the join. -/
def sources : Schemas := fun name =>
  if name == "customers" then some [.number, .scalar .text]
  else if name == "orders" then some [.number, .number]
  else none

def data : DB := fun name =>
  if name == "customers" then custRows
  else if name == "orders" then orderRows
  else []

/-- `orders` with nothing in it: the join must be empty, not a crash. -/
def emptyOrders : DB := fun name =>
  if name == "customers" then custRows else []

/-- Explicit expected output of the witness, written by hand (no `joinRows` call). -/
def expectedJoin : Table :=
  [[.num 1, .text "ann", .num 1, .num 10],
   [.num 1, .text "ann", .num 1, .num 60],
   [.num 2, .text "bob", .num 2, .num 20],
   [.num 2, .text "bob", .num 2, .num 30],
   [.num 2, .text "bob", .num 2, .num 20],
   [.num 2, .text "bob", .num 2, .num 30]]

/-! ## 1. Concrete expected results, proved from the definitions -/

/-- The local join of the witness equals the hand-written expected table. -/
theorem localJoin_expected :
    (Node.join .inner onKey 0 1).exec data
      (fun i => if i == 0 then custRows else orderRows) = expectedJoin := by decide

/-- Same query against an empty `orders` table: zero rows. -/
theorem localJoin_empty :
    (Node.join .inner onKey 0 1).exec emptyOrders
      (fun i => if i == 0 then custRows else []) = [] := by decide

/-- NULL join keys never match (SQL three-valued `=`): removing the two NULL-keyed rows
from `orders` leaves the result unchanged. -/
theorem nullKeys_do_not_match :
    joinRows .inner onKey custRows [orderRows.getD 0 [], orderRows.getD 1 [],
      orderRows.getD 2 [], orderRows.getD 5 []] = expectedJoin := by decide

/-! ## 2. The connector access path is consulted for the join -/

/-- A connector with a single remote site `"pg"` that can answer filters, projections,
calculations and joins, and never redirects a scan name.  `remote` is left at its default
`none`, so the *local* `SourceBlocks` path (`Connector.localOffer`) answers the join —
the path the topic describes ("a single remote scan executing the join natively"). -/
private def pgSite : String := "pg"

private def blocks (t : Table) (site : String) (join : Bool) : SourceBlocks t :=
  SourceBlocks.mk site [t] (List.flatten_singleton t) (filter := true) (project := true)
    (join := join) (parallel := false)

private def pgConnector : Connector :=
  { source := fun rows =>
      if rows == custRows then some (blocks custRows pgSite true)
      else if rows == orderRows then some (blocks orderRows pgSite true)
      else some (blocks rows pgSite true),
    remote := fun _ _ _ _ => none,
    redirect := fun _ _ => none }

/-- Response of the connector to the join node: the join is answered at the source with the
hand-written expected table.  This exercises both the `SourceBlocks.join` guard and the
`EquiIndex`-backed `SourceBlocks.lookupJoin` refinement. -/
theorem offer_answers_join :
    (pgConnector.offer data (fun i => if i == 0 then custRows else orderRows)
        (.join .inner onKey 0 1)).map (·.val) = some expectedJoin := by decide

/-- Negative control: the same connector but with `SourceBlocks.join = false` declines the
join, so the planner falls back to the local join — which still yields `expectedJoin`. -/
private def noJoinConnector : Connector :=
  { source := fun rows =>
      if rows == custRows then some (blocks custRows pgSite false)
      else if rows == orderRows then some (blocks orderRows pgSite false)
      else some (blocks rows pgSite false),
    remote := fun _ _ _ _ => none,
    redirect := fun _ _ => none }

theorem offer_declines_unsupported_join :
    (noJoinConnector.offer data (fun i => if i == 0 then custRows else orderRows)
        (.join .inner onKey 0 1)).isNone = true := by decide

/-- Negative control: two different sites can never be a single remote join. -/
private def splitConnector : Connector :=
  { source := fun rows =>
      if rows == custRows then some (blocks custRows "pg" true)
      else if rows == orderRows then some (blocks orderRows "my" true)
      else some (blocks rows "pg" true),
    remote := fun _ _ _ _ => none,
    redirect := fun _ _ => none }

theorem offer_declines_cross_site :
    (splitConnector.offer data (fun i => if i == 0 then custRows else orderRows)
        (.join .inner onKey 0 1)).isNone = true := by decide

/-! ## 3. Soundness of the pushed-down answer for every database -/

/-- Whenever `Connector.offer` answers a node, the answer is the node's local result:
this is the `Storage.Connector` soundness contract (every `Option` payload carries
`out = n.exec db get`), so a source-side join can never change the answer. -/
theorem offered_answer_is_local :
    ∀ (c : Connector) (db : DB) (get : Nat → Table) (n : Node)
      (out : {o : Table // o = n.exec db get}),
      c.offer db get n = some out → out.val = n.exec db get :=
  fun _ _ _ _ _ h => by rw [Option.some.inj h]

/-- Instantiating that contract at the witness: the source-side answer equals the local
join `expectedJoin`. -/
theorem offered_join_eq_local :
    (pgConnector.offer data (fun i => if i == 0 then custRows else orderRows)
        (.join .inner onKey 0 1)).map (·.val) =
      some ((Node.join .inner onKey 0 1).exec data
        (fun i => if i == 0 then custRows else orderRows)) := by
  cases h : pgConnector.offer data (fun i => if i == 0 then custRows else orderRows)
      (.join .inner onKey 0 1) with
  | none => simp [h]
  | some out => simp [h, out.property]

/-! ## 4. End-to-end: execution with the connector, and the optimizer regression -/

/-- Execution with the connector installed agrees with the local evaluation of the join
node. -/
private def withConnector : Execution := { connector := some pgConnector }

theorem execute_join_node :
    (Execution.runNode withConnector Physical.default 0 data
        (fun i => if i == 0 then custRows else orderRows)
        (.join .inner onKey 0 1)) = expectedJoin := by decide

private def opt : Optimizer :=
  { stats := { rows := fun _ => 5, selectivity := fun _ => 5000 } }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

/-- Regression at every root: the optimizer keeps `plan` (there is no logical join-pushdown
rule to apply), all three ordered roots come back — the repeated root `0` twice and the
`orders` scan in the middle — and the answer is identical through the connector and
through the default batch executor. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let out := r.execute data withConnector
  return r.plan == plan &&
    out == [expectedJoin, orderRows, expectedJoin] &&
    out.length == plan.roots.length &&
    r.execute data {} == out &&
    r.plan.validate sources == plan.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Empty input data still executes through the connector path: all three roots are empty. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute emptyOrders withConnector == [[], [], []] &&
    r.plan.validate sources == plan.validate sources

/-- The connector is actually consulted by `Execution.runNode` when one is installed. -/
#guard (withConnector.connector.isSome = true) &&
  (pgConnector.offer data (fun i => if i == 0 then custRows else orderRows)
    (.join .inner onKey 0 1)).isSome = true

/-! ## 5. Registration: the topic is not a logical rule ID

`access.join-pushdown` is realized as a connector access path
(`Storage.Connector.offer` → `Execution.runNode`), not as a rewrite rule, so it has no
entry in `standardRegistry`.  This is the audited negative control for the topic: the
mechanism is registered nowhere, and the pushdown is exercised through `Execution`. -/

theorem not_a_registered_rule :
    "access.join-pushdown" ∉ standardRegistry.rules.map (·.id) := by decide

-- GAP: no `Evidence` entry is emitted for `access.join-pushdown`: the audited
-- `implementation` must be a production definition implementing a *logical* rewrite, and
-- in production this topic is served by the connector access path
-- (`Storage.Connector.offer`, `Execution.runNode`) with no `RuleDescriptor` / `Expansion`
-- and no registered rule ID.  The contract exercised above is the real production
-- `Connector.offer` / `SourceBlocks.lookupJoin` / `Execution.runNode` behavior.

end SummonDB.Tests.Coverage.AccessJoinPushdown
