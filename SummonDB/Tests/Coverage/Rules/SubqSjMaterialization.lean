import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `subq.sj-materialization` — semijoin materialization

Production behaviour (see `SummonDB.Rules.Decorrelation.Strategies.semiMaterialize`):
a `join .semi p i j` whose right input `j` is *not* already a `tableSpool` is rewritten to

    [.join .semi p (i+2) 0, .tableSpool 0, .union false j j]

i.e. the inner side is materialized with deduplication (`union false j j`) into a spool and the
semijoin probes the materialized copy. If the right input is already a spool the node is left
alone (`keep n`), and non-semi nodes are never touched.
-/

namespace SummonDB.Tests.Coverage.SubqSjMaterialization
open DAG Verification SummonDB.Rules.Decorrelation

/-- Isolate the single registered rule under test from the standard registry. -/
private def rules := decorrelationRules.filter (·.id == "subq.sj-materialization")

set_option maxRecDepth 4096 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def eq01 : Pred := .eq (.col 0) (.col 1)

private def sources : Schemas := fun _ => some [.number]

/-- Left rows: NULL plus duplicates. Right rows: duplicate matches plus a NULL. -/
private def data : DB := fun name =>
  if name == "t1" then [[1], [.null], [2], [2], [4], [5]]
  else [[2], [2], [.null], [4], [4], [7]]

/-- The input graph: semijoin over two shared scans with a repeated root (0, 2, 0). -/
private def input : MultiRoot :=
  ⟨[.join .semi eq01 0 1, .scan "t1", .scan "t2"], [0, 2, 0]⟩

/-- State after `MultiRoot.rebuild semiMaterialize none`:
    `[.join .semi eq01 2 0, .tableSpool 0, .union false 1 1, .scan "t1", .scan "t2"]`
    with roots translated by `+2` (the 3 replacement nodes minus the kept offset).

    Note the `apply` node sees `prior g j` with the *original* offset 1 (the unscaled
    `scan "t2"` in `.union false j j`), which is why the replacement keeps `1 1`. -/
private def materialized : MultiRoot :=
  ⟨[.join .semi eq01 2 0, .tableSpool 0, .union false 1 1, .scan "t1", .scan "t2"],
   [0, 4, 0]⟩

/-- Materialization of a shared inner scan drives both the original root and the join. -/
private def sharedInput : MultiRoot :=
  ⟨[.join .semi eq01 0 1, .scan "t1", .scan "t1"], [0, 2, 0]⟩

private def sharedMaterialized : MultiRoot :=
  ⟨[.join .semi eq01 2 0, .tableSpool 0, .union false 1 1, .scan "t1", .scan "t1"],
   [0, 4, 0]⟩

/-- Right input already a spool: the rule must decline (`keep`). -/
private def spoolInput : MultiRoot :=
  ⟨[.join .semi eq01 0 1, .scan "t1", .tableSpool 1], [0, 2, 0]⟩

/-- Boundary: an inner join must not be materialized by this rule. -/
private def innerInput : MultiRoot :=
  ⟨[.join .inner eq01 0 1, .scan "t1", .scan "t2"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.sj-materialization"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.sj-materialization" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Registration plus production soundness of the expansion and of any optimized result:
validation is unchanged, execution agrees with the input plan, and outputs are typed. -/
theorem sound :
    "subq.sj-materialization" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (semiMaterialize.apply g n).result db g = n.exec db (read (tables db g))) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.rebuild semiMaterialize none m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro db g n
    exact semiMaterialize.sound db g n
  · intro m db
    exact MultiRoot.rebuild_correct semiMaterialize none db m
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Independent, explicitly tabulated expected outputs for the semijoin plan:
root 0 = join output, root 1 = `t2`, root 2 = the repeated root 0. -/
private def expectedRoots : List Table :=
  [[[2], [2], [4]], data "t2", [[2], [2], [4]]]

/-- Explicit expected schema list for the three roots, from the `[.number]` sources. -/
private def expectedSchemas : List Schema := [[.number], [.number], [.number]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (semiMaterialize.toPass "subq.sj-materialization") input = materialized ∧
    (MultiRoot.step (semiMaterialize.toPass "subq.sj-materialization") input).validate sources =
      some expectedSchemas ∧
    (MultiRoot.step (semiMaterialize.toPass "subq.sj-materialization") sharedInput =
      sharedMaterialized) ∧
    (MultiRoot.step (semiMaterialize.toPass "subq.sj-materialization") spoolInput = spoolInput) ∧
    (MultiRoot.step (semiMaterialize.toPass "subq.sj-materialization") innerInput = innerInput) ∧
    (semiMaterialize.apply [.scan "t1", .scan "t2"] (.join .semi eq01 0 1)).nodes =
      [.join .semi eq01 2 0, .tableSpool 0, .union false 1 1] ∧
    (semiMaterialize.apply [.scan "t1", .tableSpool 1] (.join .semi eq01 0 1)).nodes =
      [.join .semi eq01 0 1] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rootCountOK := r.plan.roots.length == 3 && r.plan.roots == input.roots
  return r.plan == input && rootCountOK &&
    r.execute data == expectedRoots &&
    r.plan.validate sources == some expectedSchemas &&
    r.cost > 0

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Guard: the disabled rule really is off the schedule for the disabled request.
#guard (opt.registry.schedule ["subq.sj-materialization"]).all (·.id != "subq.sj-materialization")

-- Guard: the shared inner scan case preserves semantics and schemas under optimization.
#guard Id.run do
  let some r := opt.optimize { plan := sharedInput, sources, strategy := .hep 1, disabled := [] }
    | return false
  return r.plan == sharedInput && r.execute data ==
      [[[1], [2], [2], [4], [5]], data "t1", [[1], [2], [2], [4], [5]]] &&
    r.plan.validate sources == some expectedSchemas

-- Guard: empty inner relation — semijoin output is empty but root count is preserved.
#guard Id.run do
  let emptyData : DB := fun name => if name == "t1" then [] else []
  let some r := opt.optimize { plan := input, sources, strategy := .exact, disabled := [] }
    | return false
  return r.execute emptyData == [[], [], []] &&
    r.plan.roots.length == 3

def evidence : Evidence :=
  ⟨"subq.sj-materialization", ``semiMaterialize, ``sound, ``Optimizer.optimize, ``regression,
   "Deduplicated inner spool before semijoin probes, with repeated roots, a shared scan, \
    NULL and duplicate rows, plus spool/inner-join near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqSjMaterialization
