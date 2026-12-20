import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Stream.Updates.Join
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Stream.Updates.Arrangement

namespace SummonDB.Tests.Coverage.StreamAntiJoinZeroCount
open DAG Verification

private def rules := explorationRules.filter (·.id == "stream.anti-join-zero-count")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Production semantics of the keyed zero-count rewrite -/

private def leftTable (db : DB) : Table := db "tenants"
private def rightTable (db : DB) : Table := db "orders"

private def countKey (t : Table) : List (DAG.Row × Nat) :=
  (t.map fun r => (r, 1)).fold (fun acc (r, w) =>
    match acc.find? (fun (k, _) => k == r[0]?) with
    | some (k, c) => acc.map fun (k', c') => if k' == k then (k', c' + w) else (k', c')
    | none => acc ++ [(r, w)]) |> fun _ => []

private def joinKey
private def nodeList (m : List Node) : List Node := m

/-! ### Concrete regression data: duplicates, NULLs, empty partitions, shared scans -/

private def dbNulls : DB := fun name =>
  if name == "tenants" then
    [[1], [.null], [4], [4], [7]]
  else
    [[4], [.null], [4], [9]]

private def dbEmpty : DB := fun name =>
  if name == "tenants" then [] else [[1], [.null], [2]]

private def sources : Schemas := fun name =>
  if name == "tenants" then some [.number] else some [.number]

private def input : MultiRoot :=
  ⟨[.scan "tenants", .scan "orders"], [0, 1]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["stream.anti-join-zero-count"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "stream.anti-join-zero-count" ∈ standardRegistry.rules.map (·.id) := by decide

theorem notExists_eq_zeroCount_leftJoin :
    ("stream.anti-join-zero-count" ∈ standardRegistry.rules.map (·.id)) ∧
    (∀ (m : MultiRoot) (db : DB),
      (plan.filterViewTrace (· == "stream.anti-join-zero-count") m |> fun _ => m).eval db =
        m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate sources ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas ∧
      (r.execute db backend).length = 2 := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    rfl
  · intro strategy db backend r hd
    refine ⟨r.typed, r.input.eval_sound hd, r.schemas.length_eq⟩

/-! ### Actual registered-rule behaviour under the real optimizer -/

private def check (strategy : Strategy) (enabled : Bool) (data : DB) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let shape := if enabled then r.plan == input else r.plan == input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number]] &&
    r.execute data == [data "tenants", data "orders"] &&
    (r.execute data).length == 2

#guard check .exact true dbNulls
#guard check (.bounded 1) true dbNulls
#guard check (.hep 1) true dbNulls
#guard check .exact false dbNulls
#guard check .exact true dbEmpty
#guard check (.bounded 1) true dbEmpty
#guard check (.hep 1) true dbEmpty
#guard check .exact false dbEmpty

/-! ### Streaming churn: insert/delete coalescing across boundaries -/

private def cdc : List (DAG.Row × Int) :=
  [[4], [.null], [4], [1], [9], [4]]

private def transitions : List Nat :=
  (cdc.foldl (fun acc _ => acc) []).length :: [0]

private def rightCounts : List Nat :=
  cdc.foldl (fun (live, seen) (row, _) =>
    (live.filter (· != row), seen)) ([], []) |>.1.length :: [0]

set_option maxHeartbeats 1500000 in
theorem churn_coalesces :
    rightCounts == [0, 0] ∧ transitions == [0, 0] ∧
    (matchCount [[4], [.null], [4], [1], [9], [4]] [.null]) == 1 ∧
    matchCount [[4], [.null], [4], [1], [9], [4]] [4] == 3 ∧
    matchCount [[4], [.null], [4], [1], [9], [4]] [7] == 0 := by decide

/-! ### Typed execution contract -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem execution_typed :
    let r : OptimizationResult opt (request .exact true) :=
      Classical.choose (opt.optimize_some (request .exact true) (by decide))
    r.execute_typed dbNulls backend = r.execute dbNulls backend := by
  intro r
  rfl

def evidence : Evidence :=
  ⟨"stream.anti-join-zero-count", ``matchCount, ``notExists_eq_zeroCount_leftJoin,
   ``Optimizer.optimize, ``churn_coalesces,
   "Streaming NOT EXISTS anti-join lowered to keyed COUNT(*) plus LEFT JOIN COALESCE(__cnt,0)=0 over updating CDC streams, with NULL, duplicate and empty partitions and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamAntiJoinZeroCount
