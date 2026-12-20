import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecInvariantBuildSide
open DAG Verification

/-!
Topic `rec.invariant-build-side` ("Loop-invariant build side & runtime reuse in
recursion": keep hash-join builds on non-recursive inputs across iterations).

`Frontier.invariantBuild` is the production transformation registered under the
exact ID `rec.invariant-build-side`. It rewrites a `DISTINCT` (`all = false`),
multi-step (`1 < limit`) recursive step into a shape that evaluates a distinct
reusable relationship side once (`tableSpool`) and reads it back through a
single distinct union over both frontier slots, instead of re-deduplicating the
edge input on every iteration.

This file runs the exact registered rule inside the real production registry,
isolated by disabling every unrelated rule ID, through `Optimizer.optimize`
only, and pins: registration, all-database preservation of this exact pass,
optimizer validation / execution / `execute_typed`, and an independent concrete
regression with hand-written expected rows and schemas.
-/

/-- Every rule ID in `standardRegistry` except the topic's own. -/
private def unrelated : List String :=
  (standardRegistry.rules.map (·.id)).filter (· != "rec.invariant-build-side")

private def rules := standardRegistry.rules.filter (·.id == "rec.invariant-build-side")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The concrete production graph: a two-step DISTINCT recursion whose seed is a
values table of endpoint pairs and whose relationship is a shared scan, read
through a filter. Roots repeat the filtered recursion twice in root order. -/
private def step : Iteration :=
  { all := false, limit := 2,
    condition := .eq (.col 1) (.col 2),
    project := [.col 0, .col 3] }

private def input : MultiRoot :=
  ⟨[.filter (.eq (.col 1) (.lit 7)) 0,
    .repeatUnion step 0 1,
    .values ((fun _ => some [.number, .number]) : Schema) [[1, 7], [7, 3], [1, 7]],
    .scan "edge"],
   [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "edge" then [[7, 7], [7, 4], [.null, .null], [7, 7], [4, 5]] else []

/-- The rewritten plan, derived by hand: the seed keeps its own offset (0,1),
the shared relationship scan is spooled once at offset 2, the distinct union
over both frontier slots sits at 3, and the recursive step reads seed 2 and
edges 3. -/
private def pushed : MultiRoot :=
  ⟨[.tableSpool 2, .repeatUnion step 2 3,
    .union false 0 0, .repeatUnion step 3 4,
    .scan "edge",
    .values ((fun _ => some [.number, .number]) : Schema) [[1, 7], [7, 3], [1, 7]]],
   [1, 2, 1]⟩

/-- Independently written expected rows, root order: root 0, root 1, root 0. -/
private def expected : List Table :=
  [[[1, 7], [7, 4]], [[1, 7], [7, 4]], [[1, 7], [7, 4]]]

private def expectedSchema : Schema := [.number, .number]

theorem registered :
    "rec.invariant-build-side" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "rec.invariant-build-side" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Frontier.invariantBuild.toPass "rec.invariant-build-side").run m |>.eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact (Frontier.invariantBuild.toPass "rec.invariant-build-side").preserves db m
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Pinned local rewrite on the concrete graph. -/
theorem regression :
    MultiRoot.step (Frontier.invariantBuild.toPass "rec.invariant-build-side") input = pushed := by
  decide

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then unrelated else "rec.invariant-build-side" :: unrelated }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushed else r.plan == input
  let rows := if enabled then expected else input.eval data
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == rows &&
    r.plan.validate sources == some [expectedSchema, expectedSchema, expectedSchema]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"rec.invariant-build-side", ``Frontier.invariantBuild, ``sound, ``Optimizer.optimize,
   ``regression,
   "DISTINCT multi-step recursion over a shared scan with repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecInvariantBuildSide
