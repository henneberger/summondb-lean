import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatScanReuseUnion
open DAG Verification

/-!
# Coverage: `mat.scan-reuse-union`

A `UNION ALL` over two different projections of the *same* wide table scan is rewritten
to read the union of the demanded columns once through a materialized (`tableSpool`)
narrow projection, with each branch's projection remapped onto that spool.

The production rule is `UnionReuseTopicRule` (`SummonDB/Rules/Materialization/UnionReuse.lean`).
It is isolated by filtering `standardRegistry.rules` by ID.

## Index conventions (derived by hand)

`Expansion.rebuild` walks a graph bottom-up.  `Node.shift = Node.mapRefs Nat.succ` shifts
**only operand references**, not column indices inside projection expressions.  For a
node at offset `i` in the rebuilt tail `g`, `prior g i` is that node with references
shifted to absolute offsets into `g`'s table cache.  A branch `.project es s` at
`prior g i` therefore reads the table at offset `s`, and `prior g s` is the node that
produced it.

For the fixture `input`, `apply` runs with head `n = .union true 0 1` and tail
`g = [proj1, proj2, scan]` (indices 0,1,2):

| node | definition | `prior g _` |
|------|-----------|-------------|
| 0 | `proj1 = .project [col 0, col 1] 1` | `.project [col 0, col 1] 2` |
| 1 | `proj2 = .project [col 0, col 2] 0` | `.project [col 0, col 2] 2` |
| 2 | `scan  = .scan "t"`               | `.scan "t"` |

so `es₁ = [col 0, col 1]`, `es₂ = [col 0, col 2]`, `s₁ = s₂ = 2`, and both `prior g 2`
are `.scan "t"`.  `unionCols = [0, 1, 2]` (length 3), strictly narrower than the
4-column schema.  The rule fires, prepends five nodes, and the narrow projection sits at
offset 4 with operand `s₁ = 2`, which reads the same offset in the prepended block's tail
(the unchanged original tail `[proj1, proj2, scan]`).
-/

/-! ## The rule really is the only enabled rule, and it is registered. -/

private def rules := standardRegistry.rules.filter (·.id == "mat.scan-reuse-union")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def wide : Schema := [.number, .number, .number, .number]

private def sources : Schemas := fun name =>
  if name == "t" || name == "u" then some wide else none

/-- Rows include a NULL, duplicates, and a repeated row. -/
private def data : DB := fun _ => [[1, 2, 3, 4], [.null, 5, 6, 7], [1, 2, 3, 4]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "mat.scan-reuse-union" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The registry-filtered schedule contains exactly this pass. -/
theorem rule_schedule :
    ((Registry.create rules).get (by decide)).schedule [] = [UnionReuseTopicRule] := by
  decide

/-- The pass accepts `union all` and rejects `UNION DISTINCT` and non-union shapes. -/
theorem accepts_shape :
    UnionReuseTopicRule.accepts (.union true 0 1) = true ∧
    UnionReuseTopicRule.accepts (.union false 0 1) = false ∧
    UnionReuseTopicRule.accepts (.scan "t") = false := by decide

/-- The expansion is sound on every database. -/
theorem sound_expansion (db : DB) (g : Graph) (n : Node) :
    (unionReuseExpansion sources).apply g n |>.result db g =
      n.exec db (read (tables db g)) :=
  (unionReuseExpansion sources).sound db g n

/-- The pass preserves every root for every database. -/
theorem sound_pass (db : DB) (m : MultiRoot) :
    (unionReusePass sources).run m |>.eval db = m.eval db :=
  (unionReusePass sources).preserves db m

/-- All-database preservation for this exact pass, plus optimizer validation, execution and
    typed execution for conforming inputs. -/
theorem sound :
    "mat.scan-reuse-union" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (unionReusePass sources).run m |>.eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => sound_pass db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Concrete regression: pinned expected shape, schemas and rows. -/

private def input : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [.col 0, .col 1] 1,
     .project [.col 0, .col 2] 0,
     .scan "t" ],
   [0]⟩

/-- The expected `MultiRoot.step` result (after `prune`).  `es₁ = [col 0, col 1]` and
    `es₂ = [col 0, col 2]`, so `unionCols = [0, 1, 2]`, the narrow projection is
    `[col 0, col 1, col 2]`, and both branches are remapped to `[col 0, col 1]` and
    `[col 0, col 2]`.  `rebuild` prepends the five new nodes above the original tail
    `[proj1, proj2, scan]`; the root `0` still points at the new union (offset 0).

    Offsets are relative to each node's own position:
    - `.union true 0 1` (offset 0) reads offsets 1 and 2 = the two remapped branches
    - `.project es₁' 1` (offset 1) reads offset `1+1+1 = 3` = `.tableSpool 0`
    - `.project es₂' 0` (offset 2) reads offset `2+1+0 = 3` = `.tableSpool 0`
    - `.tableSpool 0` (offset 3) reads offset `3+1+0 = 4` = the narrow projection
    - `.project narrow 2` (offset 4) reads offset `4+1+2 = 7` = the original scan, which
      sits at absolute offset 5 + 2 = 7 (`s₁ = 2` in the tail `[proj1, proj2, scan]`)

    `MultiRoot.step` then prunes unreachable nodes: the old `proj1`/`proj2` at offsets 5
    and 6 become `.values [] []` (their offsets are preserved). -/
private def rewrote : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [.col 0, .col 1] 1,
     .project [.col 0, .col 2] 0,
     .tableSpool 0,
     .project [.col 0, .col 1, .col 2] 2,
     .values [] [],
     .values [] [],
     .scan "t" ],
   [0]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (unionReusePass sources) input = rewrote ∧
    rewrote.validate sources = some [[.number, .number]] ∧
    input.validate sources = some [[.number, .number]] := by decide

/-- The pre-rewrite rows.  `input`'s branch projections read the scan at graph offset 3:
    `proj1` keeps columns `[0, 1]` and `proj2` keeps `[0, 2]`; `union all` concatenates. -/
private def inputRows : List Table :=
  [[ [1, 2], [.null, 5], [1, 2], [1, 3], [.null, 6], [1, 3] ]]

/-- Rows for the rewritten plan (identical, by preservation). -/
private def rewroteRows : List Table :=
  [[ [1, 2], [.null, 5], [1, 2], [1, 3], [.null, 6], [1, 3] ]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rows_match : input.eval data = rewrote.eval data := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rows_exact :
    rewrote.eval data = rewroteRows ∧ input.eval data = inputRows := by decide

/-- Empty input: the rewrite still fires and both plans agree on no rows. -/
private def emptyData : DB := fun _ => []

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rows_empty :
    rewrote.eval emptyData = [[]] ∧ input.eval emptyData = [[]] := by decide

/-- An all-NULL row set still agrees between the two plans. -/
private def nullData : DB := fun _ => [[.null, .null, .null, .null], [.null, .null, .null, .null]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rows_null : rewrote.eval nullData = input.eval nullData := by decide

/-! ## Optimizer-driven checks: exact, bounded 1, hep 1 and disabled. -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["mat.scan-reuse-union"] }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let expected := if enabled then rewrote else input
  return r.plan == expected &&
    r.execute data == rewroteRows &&
    r.plan.validate sources == some [[.number, .number]] &&
    r.cost == opt.objective expected &&
    (if enabled then r.cost <= baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The registry rule's own offer on the certified `input` plan, pinned exactly. -/
#guard Id.run do
  let some cp := (CertifiedPlan.check sources input) | return false
  match UnionReuseTopicRule.generate cp.val with
  | [a] =>
    return a.output.dag == rewrote &&
      a.output.dag.validate sources == some [[.number, .number]]
  | _ => return false

/-! ## Valid negative controls (must pass through `optimize` unchanged). -/

/-- `UNION DISTINCT` over the same projections: the pass must not fire. -/
private def distinctInput : MultiRoot :=
  ⟨[ .union false 0 1,
     .project [.col 0, .col 1] 1,
     .project [.col 0, .col 2] 0,
     .scan "t" ],
   [0]⟩

/-- Two different tables feeding the union: must not fire. -/
private def crossTable : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [.col 0, .col 1] 1,
     .project [.col 0, .col 2] 0,
     .scan "u" ],
   [0]⟩

/-- Identical projections: `es₁ == es₂`, must not fire. -/
private def sameProj : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [.col 0, .col 1] 1,
     .project [.col 0, .col 1] 0,
     .scan "t" ],
   [0]⟩

/-- The narrowness check fails: the union of demanded columns covers the whole schema. -/
private def fullWidth : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [.col 0, .col 1] 1,
     .project [.col 2, .col 3] 0,
     .scan "t" ],
   [0]⟩

/-- Unknown source table: `isNarrowScanFor` returns false, so the rule must not fire.  Under
    `unknownSource` the scan's schema is unknown, so validation cannot succeed and
    `optimize` rejects the plan outright — we assert that directly. -/
private def unknownSource : Schemas := fun _ => none

private def negRequest (m : MultiRoot) (src : Schemas) : OptimizationRequest :=
  { plan := m, sources := src, strategy := .exact }

private def unchanged (m : MultiRoot) (src : Schemas) : Bool := Id.run do
  let some r := opt.optimize (negRequest m src) | return false
  return r.plan == m && r.cost == opt.objective m

#guard unchanged distinctInput sources
#guard unchanged crossTable sources
#guard unchanged sameProj sources
#guard unchanged fullWidth sources
#guard (opt.optimize (negRequest input unknownSource)).isNone
#guard (opt.optimize (negRequest sameProj unknownSource)).isNone

/-! ## Multiple positive variants and boundaries. -/

/-- A literal projection on one branch: literals contribute no columns. -/
private def literalProj : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [.lit (.num 7), .col 1] 1,
     .project [.col 2] 0,
     .scan "t" ], [0]⟩

/-- Single-column projections: union `[1, 2]`. -/
private def tinyProj : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [.col 0] 1,
     .project [.col 1] 0,
     .scan "t" ], [0]⟩

/-- One branch empty, the other a single column: `es₁ != es₂` and `unionCols = [1]`, so the
    rewrite fires with a one-column narrow projection. -/
private def emptyOneSide : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [] 1,
     .project [.col 1] 0,
     .scan "t" ], [0]⟩

/-- Repeated roots: the same union root appears three times. -/
private def repeatedRoot : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [.col 0, .col 1] 1,
     .project [.col 0, .col 2] 0,
     .scan "t" ], [0, 0, 0]⟩
/-- Positive runs go through the optimizer and must produce the pinned shape. -/
private def positiveCheck (m : MultiRoot) (expected : MultiRoot) : Bool := Id.run do
  let some r := opt.optimize { plan := m, sources := sources, strategy := .exact } | return false
  return r.plan == expected && r.execute data == m.eval data &&
    r.plan.validate sources == some [[.number, .number]]

#guard positiveCheck input rewrote
#guard positiveCheck tinyProj
  ⟨[ .union true 0 1,
     .project [.col 0] 1,
     .project [.col 1] 0,
     .tableSpool 0,
     .project [.col 0, .col 1] 2,
     .values [],
     .values [],
     .scan "t" ], [0]⟩
#guard positiveCheck literalProj
  ⟨[ .union true 0 1,
     .project [.lit (.num 7), .col 0] 1,
     .project [.col 1] 0,
     .tableSpool 0,
     .project [.col 1, .col 2] 2,
     .values [],
     .values [],
     .scan "t" ], [0]⟩
#guard positiveCheck emptyOneSide
  ⟨[ .union true 0 1,
     .project [] 1,
     .project [.col 0] 0,
     .tableSpool 0,
     .project [.col 1] 2,
     .values [],
     .values [],
     .scan "t" ], [0]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem repeated_root_shape :
    MultiRoot.step (unionReusePass sources) repeatedRoot =
      ⟨[ .union true 0 1,
         .project [.col 0, .col 1] 1,
         .project [.col 0, .col 2] 0,
         .tableSpool 0,
         .project [.col 0, .col 1, .col 2] 2,
         .values [],
         .values [],
         .scan "t" ],
       [0, 0, 0]⟩ := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem repeated_root_rows :
    repeatedRoot.eval data = [rewroteRows.head!, rewroteRows.head!, rewroteRows.head!] := by
  decide

/-- Both branches project the empty list: `es₁ == es₂`, so the rewrite must not fire. -/
private def bothEmpty : MultiRoot :=
  ⟨[ .union true 0 1,
     .project [] 1,
     .project [] 0,
     .scan "t" ], [0]⟩

#guard unchanged bothEmpty sources

def evidence : Evidence :=
  ⟨"mat.scan-reuse-union", ``unionReuseExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "union all over two distinct projections of one wide scan with NULL, duplicates, " ++
   "repeated roots, literal and empty projections, rewritten onto a shared materialized " ++
   "narrow projection of the union of demanded columns"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatScanReuseUnion
