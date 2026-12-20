import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjLiteralLifting
open DAG Verification

/-! ### Production registry, isolated to this rule only -/

private def rules := standardRules.filter (·.id == "proj.literal-lifting")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Shared scan, four root positions, NULL and duplicate rows -/

private def itemsRows : Table := [[1], [.null], [4], [4], [5]]
private def data : DB := fun _ => itemsRows
private def sources : Schemas := fun _ => some [.number]

/-- Graph: node 0 is the spool, node 1 the wide projection over the scan, node 2 the
    shared scan. Root `0` reads the spool; roots `1`/`2` read the projection and scan. -/
private def input : MultiRoot :=
  ⟨[ .tableSpool 0, .project [.lit 7, .col 0, .lit 8, .col 0] 1, .scan "items" ],
    [0, 1, 2, 0]⟩

/-- After rewriting node `0` into `[restore, spool, narrow]` (offsets relative to the next
    node): `splitConstSlots [lit 7, col 0, lit 8, col 0]` gives narrow `[col 0, col 0]` and
    restore `[lit 7, col 0, lit 8, col 1]`, so the restore picks the two surviving columns
    from the narrowed row and reinserts the constants in their original positions. -/
private def expected : MultiRoot :=
  ⟨[ .project [.lit 7, .col 0, .lit 8, .col 1] 0,
      .tableSpool 0,
      .project [.col 0, .col 0] 1,
      .scan "items" ],
    [0, 3, 2, 0]⟩

private def expectedSchema : Schema := [.number, .number, .number, .number]

/-- Independently specified rows: the spool and the restored projection both carry the
    constant columns; the scan root carries only the source column. -/
private def spoolTable : Table :=
  [[7, 1, 8, 1], [7, .null, 8, .null], [7, 4, 8, 4], [7, 4, 8, 4], [7, 5, 8, 5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["proj.literal-lifting"] }

/-! ### Registered -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "proj.literal-lifting" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered_isolated :
    (rules.map (·.id)).contains "proj.literal-lifting" = true ∧ rules.length = 1 := by decide

/-- The production expansion on the single spool node pointed at the wide projection
    yields the restore/spool/narrow triple with output offset 0. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem offered :
    (literalLiftingExpansion.apply [.project [.lit 7, .col 0, .lit 8, .col 0] 0, .scan "items"]
        (.tableSpool 0)).nodes =
      [ .project [.lit 7, .col 0, .lit 8, .col 1] 0,
        .tableSpool 0,
        .project [.col 0, .col 0] 0 ] ∧
    (literalLiftingExpansion.apply [.project [.lit 7, .col 0, .lit 8, .col 0] 0, .scan "items"]
        (.tableSpool 0)).output = 0 ∧
    -- narrowing is measurable: the spooled width drops from 4 to 2 while the restore
    -- list keeps the full 4-slot output in its original positions
    (match ProjectionLiterals.narrowConstSlots? [.lit 7, .col 0, .lit 8, .col 0] with
     | some (narrow, restore) =>
         narrow.length == 2 && restore.length == 4 && narrow.length < 4
     | none => false) = true := by decide

/-- `Optimizer.optimize` only runs registered rules; assert the rule is actually present
    in the isolated production registry used by the optimizer above. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem optimizer_registry :
    (opt.registry.rules.map (·.id)) = ["proj.literal-lifting"] := by decide

/-- Empty root list: the pass rewrites the graph but yields no outputs. -/
private def rootlessInput : MultiRoot :=
  ⟨[ .tableSpool 0, .project [.lit 7, .col 0] 1, .scan "items" ], []⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression_rootless :
    (literalLiftingExpansion.toPass "proj.literal-lifting").run rootlessInput =
      ⟨[ .project [.lit 7, .col 0] 0, .tableSpool 0, .project [.col 0] 1, .scan "items" ], []⟩ ∧
    rootlessInput.eval data = [] := by decide

/-! ### Sound: all-database preservation of this exact pass + optimizer contract -/

theorem sound :
    (∀ (m : MultiRoot) (db : DB),
      ((literalLiftingExpansion.toPass "proj.literal-lifting").run m).eval db = m.eval db) ∧
    (∀ (g : Graph) (n : Node) (db : DB),
      (literalLiftingExpansion.apply g n).result db g =
        n.exec db (read (tables db g))) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun m db => (Expansion.toPass _ _).preserves db m,
    fun g n db => literalLiftingExpansion.sound db g n, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  exact r.execute_typed hd backend

/-! ### Independent regression on the exact rewrite (hand-derived indices, schemas, rows) -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    -- the production expansion turns the offered spool node into the narrowed/restore form
    (literalLiftingExpansion.toPass "proj.literal-lifting").run input = expected ∧
    -- the rewritten plan validates against the declared schemas, one per root
    expected.validate sources =
      some [expectedSchema, expectedSchema, expectedSchema, expectedSchema] ∧
    -- both sides produce the same hand-specified rows at every root, in root order
    input.eval data = [spoolTable, spoolTable, itemsRows, spoolTable] ∧
    expected.eval data = [spoolTable, spoolTable, itemsRows, spoolTable] ∧
    -- root 0 sees the lifted constants; the untouched scan root does not
    spoolTable ≠ itemsRows ∧
    -- every root that survives the rewrite keeps its width and its constant columns
    expected.roots = [0, 3, 2, 0] ∧
    input.roots = [0, 1, 2, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Valid near misses (the rule must not fire) and width-0 boundary -/

/-- No constant slot at all: nothing to lift. -/
private def plainInput : MultiRoot :=
  ⟨[ .tableSpool 0, .project [.col 0, .col 0] 1, .scan "items" ], [0, 1, 2]⟩

/-- Constants only: measurable narrowing still happens (width `3 → 0`). Node 0 is the
    spool, node 1 the constants-only projection, node 2 the shared scan. After the
    rewrite the scan is at 3, the empty projection at 2, the spool at 1, restore at 0. -/
private def constOnlyInput : MultiRoot :=
  ⟨[ .tableSpool 0, .project [.lit 9, .lit 9, .lit 9] 1, .scan "items" ], [0, 1, 2]⟩

private def constOnlyExpected : MultiRoot :=
  ⟨[ .project [.lit 9, .lit 9, .lit 9] 0,
      .tableSpool 0,
      .project [] 1,
      .scan "items" ], [0, 2, 3]⟩

/-- The spool's direct child is not a projection, so the pass must not fire. -/
private def nonProjectionChild : MultiRoot :=
  ⟨[ .tableSpool 0, .filter (.gt (.col 0) (.lit 0)) 1, .scan "items" ], [0, 1]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression_nearMiss :
    -- non-constant projection: the pass is a no-op and the shape is unchanged
    (literalLiftingExpansion.toPass "proj.literal-lifting").run plainInput = plainInput ∧
    plainInput.eval data = [[1, 1], [.null, .null], [4, 4], [4, 4], [5, 5]] ∧
    (ProjectionLiterals.narrowConstSlots? [.col 0, .col 0]).isNone ∧
    -- constants-only narrows to the empty row and restores the constants above
    (literalLiftingExpansion.toPass "proj.literal-lifting").run constOnlyInput =
      constOnlyExpected ∧
    constOnlyExpected.eval data =
      [[9, 9, 9], [9, 9, 9], [9, 9, 9], [9, 9, 9], [9, 9, 9]] ∧
    -- a non-projection child leaves the spool untouched
    (literalLiftingExpansion.toPass "proj.literal-lifting").run nonProjectionChild =
      nonProjectionChild ∧
    nonProjectionChild.eval data = [[1], [.null], [4], [4], [5]] ∧
    itemsRows.length = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Boundary: NULL literal slot and an empty input table. `nullInput` has nodes
    `[spool 0, project .. 1, values [.number] [[1],[.null]]]`; the rewrite puts the restore
    at 0, the spool at 1, the narrowed projection at 2 and keeps the values node at 3,
    so the spool root becomes 1 and the values root becomes 3. -/
private def nullInput : MultiRoot :=
  ⟨[ .tableSpool 0, .project [.lit .null, .col 0] 1, .values [.number] [[1], [.null]] ],
    [0, 1]⟩

private def nullExpected : MultiRoot :=
  ⟨[ .project [.lit .null, .col 0] 0, .tableSpool 0, .project [.col 0] 1,
      .values [.number] [[1], [.null]] ], [0, 3]⟩

private def emptyInput : MultiRoot :=
  ⟨[ .tableSpool 0, .project [.lit 0, .col 0] 1, .values [.number] [] ], [0, 1]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression_boundaries :
    (literalLiftingExpansion.toPass "proj.literal-lifting").run nullInput = nullExpected ∧
    nullExpected.eval data = [[.null, 1], [.null, .null]] ∧
    nullInput.eval data = [[.null, 1], [.null, .null]] ∧
    (literalLiftingExpansion.toPass "proj.literal-lifting").run emptyInput =
      ⟨[ .project [.lit 0, .col 0] 0, .tableSpool 0, .project [.col 0] 1,
          .values [.number] [] ], [0, 2]⟩ ∧
    emptyInput.eval data = [[], []] ∧
    itemsRows.length = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Executable regression: selection, cost, rows, schemas, negative control -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let rows := [spoolTable, spoolTable, itemsRows, spoolTable]
  let baseline := opt.objective input
  let okShape := r.plan == plan
  let okRows := r.execute data == rows
  let okSchema := r.plan.validate sources ==
    some [expectedSchema, expectedSchema, expectedSchema, expectedSchema]
  let okCost := if enabled then r.cost < baseline else r.cost == baseline
  return okShape && okRows && okSchema && okCost

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Selection is genuine, not merely a cheaper offer: with the rule disabled the same
    optimizer returns the un-rewritten plan, identical rows, and no cost improvement. -/
#guard Id.run do
  let some on := opt.optimize (request .exact true) | return false
  let some off := opt.optimize (request .exact false) | return false
  return on.plan != off.plan && on.plan == expected && off.plan == input &&
    on.cost < off.cost &&
    off.execute data == [spoolTable, spoolTable, itemsRows, spoolTable] &&
    on.execute data == off.execute data

/-- The offered alternative exists for the exact input plan and produces the expected
    shape, so the selected winner is the offered rewrite and not an incidental one. -/
#guard Id.run do
  let some checked := CertifiedPlan.check sources input | return false
  let rule := rules.head!
  let offers := rule.offer checked.val
  return offers.length == 1 &&
    offers.head?.map (fun a => a.output.dag) == some expected

def evidence : Evidence :=
  ⟨"proj.literal-lifting", ``literalLiftingExpansion, ``sound, ``Optimizer.optimize,
   ``regression,
   "Constant projection slots lifted above tableSpool with order- and type-preserving restore; shared scan, repeated roots, NULL and duplicate rows, near misses and empty/width-0 boundaries"⟩


run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjLiteralLifting
