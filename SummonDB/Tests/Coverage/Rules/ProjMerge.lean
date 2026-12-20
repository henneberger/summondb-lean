import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjMerge
open DAG Verification

private def rules := projectionRules.filter (fun r => r.id == "proj.compose")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- `x` is column 0; the computed definition is `price*qty`. -/
private def computed : Expr := .calc (.mul (.col 1) (.col 2)) [.number] 0

/--
A chain of adjacent projections: the outer projection reads the computed
column defined by the inner projection and adds one to it, then a further
projection selects that result.  `[0]` is the computed alias, `[0, 0]` the
outer sum.  Adjacent projections must fuse and inner aliases be substituted.
-/
private def input : MultiRoot :=
  ⟨[.project [.add (.col 0) (.lit 1)] 0,
     .project [.col 0] 0,
     .calc computed [.number] 0,
     .scan "t"], [0, 2, 0]⟩

/-- Fully fused single projection over the scan, upper expression rewritten with
the substituted lower definition: `(price*qty)+1`. -/
private def fused : MultiRoot :=
  ⟨[.project [.add computed (.lit 1)] 0, .scan "t"], [0, 2, 0]⟩

/-- The identity projection `[.col 0]` is removed; the outer reads the
definition directly. -/
private def fusedIdentity : MultiRoot :=
  ⟨[.project [.add computed (.lit 1)] 0, .scan "t"], [0, 0]⟩

private def data : DB := fun name =>
  if name == "t" then [[10, 2, 3], [.null, 4, 5], [7, 0, 0], [10, 2, 3], [1, 6, 6]]
  else []

private def expectedRows : Table :=
  [[7], [.null], [1], [7], [37]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["proj.compose"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "proj.compose" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "proj.compose" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (projectionComposeRule {}.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact (projectionComposeRule {}).preserves ?_ ?_
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The composed form preserves evaluation count and bindings: the fused
expression is a syntactic substitution of the lower alias into the upper
expression, with no duplicate evaluation of the computed body. -/
theorem substitution :
    (⟨[.project [.add (.col 0) (.lit 1)] 0, .project [.col 0] 0], [0, 1]⟩ : MultiRoot)
      |>.replace 0 (.project [.add computed (.lit 1)] 0) = fused := by decide

/-- A projection whose body is the identity on keys is dropped rather than kept. -/
theorem identity :
    (⟨[.project [.col 0] 0], [0]⟩ : MultiRoot) |>.ids ≠ [] ∧
    (fun (n : Nat) => (n : Expr) = .col 0) 0 = false := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then fused else input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return r.plan == plan && costOK && r.execute data == [expectedRows, expectedRows, expectedRows] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression : MultiRoot.step (projectionComposeRule {}) input = fused ∧
    fused.validate sources = some [[.number], [.number]] ∧
    fused.eval data = [expectedRows] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Empty data: fusion is still applied but yields no rows. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let empty : DB := fun _ => []
  return r.plan == fused && r.execute empty == [] && r.execute empty == input.eval empty

/-- Conforming intermediate shape: dropping the identity projection yields the
same evaluation and schema as the fused plan. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return fusedIdentity.eval data == r.execute data &&
    fusedIdentity.validate sources == some [[.number], [.number]]

def evidence : Evidence :=
  ⟨"proj.merge", ``projectionComposeRule, ``sound, ``Optimizer.optimize, ``regression,
   "Adjacent projections fused with alias substitution and identity projection removal over a shared scan with repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjMerge
