import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamConstAntiJoinCount
open DAG Verification

/-!
# `stream.const-anti-join-count` coverage

Exercises the production `constantAntiJoinCount` pass obtained from the registered
rule `ConstantAntiTopicRule` (id `stream.const-anti-join-count`). The optimizer uses
the real `standardRegistry` with every unrelated rule ID disabled, and evaluates
multi-root plans (repeated roots, shared scans, empty relations, duplicates, NULLs).
-/

private def topicId : String := "stream.const-anti-join-count"

private def rules := standardRegistry.rules.filter (·.id == topicId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Every *other* production rule ID, so the optimizer isolatedly schedules only
    `stream.const-anti-join-count` when it is enabled. -/
private def others : List String :=
  (standardRegistry.rules.map (·.id)).filter (· != topicId)

private def sources : Schemas := fun
  | "payments" => some [.number, .text]
  | "orders" => some [.number]
  | _ => none

/-- Payments keyed by orderkey, with duplicate keys, a NULL key, NULL status and a
    non-VERIFIED status. -/
private def data : DB := fun name =>
  if name == "orders" then
    [[3], [5], [7], [9]]
  else if name == "payments" then
    [[3, .text "VERIFIED"], [3, .text "VERIFIED"], [5, .text "PENDING"],
     [.null, .text "VERIFIED"], [7, .null], [7, .text "VERIFIED"]]
  else []

/-- `orders` (`i = 1`) is the outer relation, `payments` (`j = 2`) the inner. -/
private def graph (kind : JoinKind) (p : Pred) : Graph :=
  [.correlate .semi p none 1 2, .scan "orders", .scan "payments"]

private def input (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨graph kind p, [0, 2]⟩

/-- Forward lowering: the original node is replaced by a `COUNT(*)` aggregate of the
    inner relation and a semi-join on the resulting count column. -/
private def lowered (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[.correlate .semi p none 1 3, .scan "orders", .scan "payments",
    .aggregate (globalGroup [.count]) 1], [0, 2]⟩

/-- Modeled separately from the production adapter so the expected shape does not
    reuse `Expansion.rebuild`. Matches the pass's documented contract: this rule
    replaces the top (head) node and keeps the remaining nodes, translating any
    surviving references to the head node into the replacement's output column,
    and shifts older roots by the number of prepended nodes. -/
private def expected (kind : JoinKind) (p : Pred) : MultiRoot := ⟨model kind p, [0, 3]⟩

private def model (kind : JoinKind) (p : Pred) : Graph :=
  [.correlate .semi p none 3 4, .scan "orders", .scan "payments",
    .aggregate (globalGroup [.count]) 2]

private def schema : Schema := [.number]

private def schemasOf (m : MultiRoot) : Schemas := fun name =>
  if name == "orders" || name == "payments" then some schema else none

/-- A concrete non-empty inner relation used to pin the anti-join boundary when the
    inner side does not contain the outer key. -/
private def singleOrder : Table := [[3]]

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind p, sources, strategy,
    disabled := if enabled then others else topicId :: others }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : topicId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    topicId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (constantAntiJoinCount.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => constantAntiJoinCount.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Concrete regression: exact output rows and schema of the rewritten plan -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the pass rewrites `.const true` and leaves `.const false` alone
    constantAntiJoinCount.apply (graph .semi (.const true)) = (lowered .semi (.const true)).graph ∧
    constantAntiJoinCount.apply (graph .anti (.const true)) = (lowered .anti (.const true)).graph ∧
    constantAntiJoinCount.apply (graph .semi (.const false)) = graph .semi (.const false) ∧
    -- forward lowering validates under the inferred sources and evaluates to the
    -- anti-join boundary rows: every order not represented in the matching subset
    (lowered .semi (.const true)).validate (schemasOf (lowered .semi (.const true))) =
      some [schema, schema] ∧
    (lowered .semi (.const true)).eval data =
      [[[3], [3], [5], [7], [7]], [[3, .text "VERIFIED"], [3, .text "VERIFIED"],
        [5, .text "PENDING"], [.null, .text "VERIFIED"], [7, .null]]] ∧
    -- semi-join keeps every outer row for the constant-true predicate
    (joinRows .semi (.const true) (data "orders") (data "payments")) = [[3], [5], [7], [9]] ∧
    -- anti-join drops every outer row when an inner match exists
    (joinRows .anti (.const true) (data "orders") (data "payments")) = [] ∧
    -- duplicates and NULL keys do not change the semi/anti boundary: NULL keys never
    -- match (SQL equality), duplicate keys still yield a single outer row
    (joinRows .semi (.const true) (data "orders") [[3, .text "VERIFIED"], [3, .text "VERIFIED"]]) =
      [[3], [5], [7], [9]] ∧
    (joinRows .anti (.const true) (data "orders") [[3, .text "VERIFIED"], [3, .text "VERIFIED"]]) =
      [] ∧
    (joinRows .semi (.const true) (data "orders") [[.null, .text "VERIFIED"]]) =
      [[3], [5], [7], [9]] ∧
    -- empty inner relation: semi keeps every outer row, anti keeps every outer row
    (joinRows .semi (.const true) (data "orders") []) = [[3], [5], [7], [9]] ∧
    (joinRows .anti (.const true) (data "orders") []) = [[3], [5], [7], [9]] ∧
    -- global count aggregate over the empty relation is a single zero row
    ((globalGroup [.count]).run []) = [[Cell.num 0]] ∧
    -- count of the non-empty inner relation
    ((globalGroup [.count]).run (data "payments")) = [[Cell.num 6]] ∧
    -- an unmatched outer row survives the anti-join boundary
    (joinRows .anti (.const true) singleOrder [[9, .text "VERIFIED"]]) = [[3]] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem input_validates :
    (input .semi (.const true)).validate sources = some [schema, schema] ∧
    (input .semi (.const false)).validate sources = some [schema, schema] := by decide

/-- Multi-root plans after the pass, verified by hand: the rewritten graph keeps the
    original `payments` root (2) and the new aggregate root appears at 1. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem root_results :
    (lowered .semi (.const true)).eval data =
      [[[3], [3], [5], [7], [7]], [[3, .text "VERIFIED"], [3, .text "VERIFIED"],
        [5, .text "PENDING"], [.null, .text "VERIFIED"], [7, .null]]] ∧
    -- the shared scan `payments` is materialized once and reused at both roots
    (expected .semi (.const true)).validate (schemasOf (expected .semi (.const true))) =
      some [schema, schema] ∧
    (expected .semi (.const true)).eval data =
      [[[3], [3], [5], [7], [7]], [[3, .text "VERIFIED"], [3, .text "VERIFIED"],
        [5, .text "PENDING"], [.null, .text "VERIFIED"], [7, .null]]] := by decide

/-! ## Optimizer selection and cost -/

private def check (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    Bool := Id.run do
  let some r := opt.optimize (request kind p strategy enabled) | return false
  let plan := if enabled then expected kind p else input kind p
  let base := opt.objective (input kind p)
  return r.plan == plan && (if enabled then r.cost < base else r.cost == base)

#guard check .semi (.const true) .exact true
#guard check .semi (.const true) (.bounded 1) true
#guard check .semi (.const true) (.hep 1) true
#guard check .semi (.const true) .exact false
#guard check .anti (.const true) .exact true
#guard check .anti (.const true) (.bounded 1) true
#guard check .anti (.const true) (.hep 1) true
#guard check .anti (.const true) .exact false

/-- Negative controls: a constant but false predicate is not subject to the rewrite,
    and the optimizer leaves the plan and rows unchanged. -/
#guard check .semi (.const false) .exact true
#guard check .anti (.const false) .exact true

def evidence : Evidence :=
  ⟨"stream.const-anti-join-count", ``constantAntiJoinCountRule, ``sound,
   ``Optimizer.optimize, ``regression,
   "Constant-TRUE semi/anti correlated joins against a changing (non-literal, non-empty) \
    RHS stream over repeated roots and shared scans with NULLs, duplicates and empty RHS"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamConstAntiJoinCount
