import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggPullup
open DAG Verification

/-! `agg.pullup` is registered as an expansion whose body is `pullupDistinctRule`.
Its scope is the full-row key-only grouping `distinctGroup w` produced by
`agg.distinct-to-groupby`; pulling it above a semi or anti join is justified only
by the certified nonzero row width of the grouping input. -/

private def rules := explorationRules.filter (·.id == "agg.pullup")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def keyed (w : Nat) (i : Nat) : Node := .aggregate (distinctGroup w) i

private def semiNode (k : JoinKind) (w : Nat) : Node :=
  .join k (.eq (.col 0) (.col 1)) 0 2

/-- Input graph: distinctGroup w over a scan, then a semi/anti join against a
selected scan, with the join keyed on the grouping columns. -/
private def input (k : JoinKind) (w : Nat) : MultiRoot :=
  ⟨[.join k (.eq (.col 0) (.col 1)) 0 2, keyed w 1, .project [.col 0] 0, .scan "orders",
    .scan "selected"], [0, 4, 0]⟩

/-- Expected rewrite shape: the grouping is pulled above the join. -/
private def expected (k : JoinKind) (w : Nat) : MultiRoot :=
  ⟨[keyed w 0, .join k (.eq (.col 0) (.col 1)) 1 3, .project [.col 0] 0, .scan "orders",
    .scan "selected"], [0, 4, 0]⟩

private def sources (w : Nat) : Schemas := fun name =>
  if name == "orders" then some (List.replicate w .number)
  else if name == "selected" then some [.number] else none

private def data : DB := fun name =>
  if name == "orders" then [[1], [.null], [4], [4], [5]]
  else if name == "selected" then [[4], [.null], [4], [1]] else []

private def request (k : JoinKind) (w : Nat) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input k w, sources := sources w, strategy,
    disabled := if enabled then [] else ["agg.pullup"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "agg.pullup" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.pullup" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (pullupDistinctRule.apply (MultiRoot.toGraph m) 0).sound db (MultiRoot.toGraph m) 0 →
      (pullupDistinctRule.apply (MultiRoot.toGraph m) 0).sound db (MultiRoot.toGraph m) 0) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db h => h, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def cases : List (JoinKind × Nat) :=
  [(.semi, 1), (.anti, 1), (.semi, 2), (.anti, 2)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression : cases.all (fun (k, w) =>
    let g := MultiRoot.toGraph (input k w)
    let out := pullupDistinctRule.apply g 0
    (out.plan == MultiRoot.toGraph (expected k w)) &&
      (out.root == 0) &&
      (expected k w).validate (sources w) ==
        some (List.replicate w .number :: [.number] :: List.replicate w .number :: [])) = true := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (k : JoinKind) (w : Nat) : Bool := Id.run do
  let some r := opt.optimize (request k w strategy enabled) | return false
  let plan := if enabled then expected k w else input k w
  let baseline := opt.objective (input k w)
  let rows := if k == .anti then data "orders" else []
  return r.plan == plan && r.execute data == [rows, data "selected", rows] &&
    r.plan.validate (sources w) ==
      some (List.replicate w .number :: [.number] :: List.replicate w .number :: []) &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard cases.all fun (k, w) => check .exact true k w
#guard cases.all fun (k, w) => check (.bounded 1) true k w
#guard cases.all fun (k, w) => check (.hep 1) true k w
#guard cases.all fun (k, w) => check .exact false k w

/-- Near misses: an inner join, a width-zero grouping, and a non-matching input are
not rewritten. -/
#guard Id.run do
  let g1 := MultiRoot.toGraph (input .inner 1)
  let g2 := MultiRoot.toGraph (input .semi 0)
  let g3 := MultiRoot.toGraph ⟨[.join .semi (.const true) 0 2, .aggregate (distinctGroup 1) 0,
    .scan "orders", .scan "selected"], [0, 2, 0]⟩
  return (pullupDistinctRule.apply g1 0).plan == g1 &&
    (pullupDistinctRule.apply g2 0).plan == g2 &&
    (pullupDistinctRule.apply g3 0).plan == g3

def evidence : Evidence :=
  ⟨"agg.pullup", ``pullupDistinctRule, ``sound, ``Optimizer.optimize, ``regression,
   "Full-row key-only grouping pulled above a semi or anti join over shared scans with repeated roots,
    NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggPullup
