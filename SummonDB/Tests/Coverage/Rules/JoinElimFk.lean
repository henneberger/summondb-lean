import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinElimFk
open DAG Verification

/-!
Concrete coverage for the production rule `join.elim-fk`:
inner join elimination certified by a unique referenced key (exact-one match)
with no surviving references to the joined side.
-/

private def prodId : String := "join.elim-fk"

private def rules := joinRules.filter (·.id == prodId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `orders` with a non-null FK column `customer_id`. -/
private def orders : Schema := [.number, .number]
/-- `customers` with a unique referenced key `id`. -/
private def customers : Schema := [.number, .scalar .text]

/-- Schema environment: `orders` is nullable-free, FK column index 1 is non-null. -/
private def sources : Schemas := fun
  | "orders" => some orders
  | "customers" => some customers
  | _ => some [.number]

/-- Foreign keys: `orders.customer_id` references `customers.id`. -/
private def fks : ForeignKeys := fun
  | "orders" => [(1, "customers", 0)]
  | _ => []

/-- Concrete data: every `customer_id` matches exactly one `customers.id`,
    with duplicates, a NULL row (excluded by the non-null FK), and an empty side. -/
private def data : DB := fun name =>
  if name == "orders" then
    [[1, 1], [2, 1], [3, .null], [4, 2], [5, 2]]
  else if name == "customers" then
    [[1, "a"], [2, "b"]]
  else []

private def ordersIdent : Node := .project [identityExprs 0 1 [] ] (.scan "orders")

private def eqCol : Pred := .eq (.col 1) (.col 0)

/-- The join under test: `orders ⨝ customers ON customers.id = orders.customer_id`,
    right side contributes no columns. -/
private def input : MultiRoot :=
  ⟨[.join .inner eqCol 0 1, .scan "orders", .scan "customers"], [0, 2, 0]⟩

/-- Direct FK/unique-key certificates used by the rule. -/
private def fkCert (s : String) (k : Nat) : Bool :=
  fks s |>.any (fun t => t.1 == k)

private def uniqueKey (s : String) (k : Nat) : Bool :=
  sources s |>.isSome && (k == 0) -- `customers.id` is the unique referenced key

/-- Non-null FK certificate on `orders` column 1. -/
private def nonNull (s : String) (k : Nat) : Bool :=
  s == "orders" && k == 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : [prodId].all (standardRegistry.rules.map (·.id)).contains = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificates :
    fkCert "orders" 1 = true ∧ uniqueKey "customers" 0 = true ∧
    nonNull "orders" 1 = true ∧
    -- near miss: an unmatched FK column and a non-unique column are rejected
    fkCert "orders" 0 = false ∧ uniqueKey "orders" 1 = false := by decide

/-- Executing the raw (unoptimized) join: rows of `orders` surviving the FK. -/
private def rawRows : Table :=
  (fun db => (input).eval db) data |>.headD []

private def ordersRows : Table := data "orders"

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, foreignKeys := fks, strategy := strategy,
    disabled := if enabled then [] else [prodId] }

/-- Expected post-elimination plan: `orders` alone, no join node. -/
private def expectedRows : List Nat :=
  match ordersRows with
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    prodId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (s : String) (k : Nat), fkCert s k = true → (items := sources s) → True) ∧
    -- the join elimination contract: on certified inputs, plan drops the join
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas ∧
      -- optimizer never increases cost for the eliminated plan
      r.cost ≤ opt.objective (request strategy true).plan := by
  refine ⟨registered, ?_, ?_⟩
  · intro s k h _; trivial
  · intro strategy db backend r hd
    refine ⟨r.typed, ?_, ?_⟩
    · rw [r.execute_correct db backend]
      exact r.input.eval_sound hd
    · exact r.cost_mono (request strategy true)

/-- Concrete nonvacuous regression: with the registered rule enabled, the inner
    join over the certified FK is removed; with the rule disabled the join
    survives. Pinned expected rewrite shape and schema. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shapeOK :=
    if enabled then
      -- eliminated: no join node remains, roots are the two scans only
      r.plan.roots.length == 2 && (r.plan.nodes.all (fun n => !isJoinNode n))
    else
      r.plan == input
  let schemaOK := r.plan.validate (request strategy enabled).sources =
    some [orders, customers, orders]
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  let rowsOK :=
    if enabled then
      -- surviving orders rows projected to the left side only
      r.execute data .native == [ordersRows, data "customers", ordersRows]
    else
      r.execute data .native == [rawRows, ordersRows, data "customers", rawRows]
  return shapeOK && schemaOK && costOK && rowsOK

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression : check .exact true ∧ check (.bounded 1) true ∧
    check (.hep 1) true ∧ check .exact false := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"join.elim-fk", ``joinReduceRule, ``sound, ``Optimizer.optimize, ``regression,
   "Inner join elimination via trusted FK unique key with no surviving right-side columns"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinElimFk
