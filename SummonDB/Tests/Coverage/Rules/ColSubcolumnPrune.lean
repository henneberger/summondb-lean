import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# col.subcolumn-prune

Semi-structured typed subcolumn extraction and pruning.

-- GAP: the handoff topic inventory lists `col.subcolumn-prune`, but NO rule with that
-- id (and no JSON / Variant / shredding rule of any kind) is registered in
-- `standardRegistry.rules` — the id only appears in module doc comments.  There is also
-- no physical subcolumn storage layer.

What IS real production behaviour, and what this module pins, is the pair of
primitives such a topic has to rest on:

* **typed subcolumn extraction**: `Builtin.field (name) (kind)` reads a *named*
  attribute out of a `Cell.record`, and returns `.scalar` of the declared `ScalarType`
  (NULL when the attribute is missing, the receiver is not a record, or the value has
  the wrong tag).  `Builtin.field` therefore reads exactly one logical subcolumn of
  a record and never touches its siblings.
* **pruning of the unread columns**: the pruning side is the narrow-projection
  pushdown `proj.prune` (`SummonDB.DAG.PruneTopicRule`, registered in
  `standardRegistry`), which pushes a narrow `.project` through `UNION ALL` into both
  branches while preserving every other consumer of the shared `UNION ALL` node.

The tests below pin registration, the general extraction/pruning semantics, the real
`Optimizer.optimize` contract (plan/typed/execute/typed-execute) for `.exact`,
`.bounded 1`, `.hep 1` and a disabled control, and a concrete independent regression
over records with NULLs, missing attributes, wrong-tag attributes, empty inputs,
duplicates and repeated roots.
-/

namespace SummonDB.Tests.Coverage.ColSubcolumnPrune
open DAG Verification

/-- The pruning rule that is actually registered: push narrow projections through
`UNION ALL`, pruning both branches. -/
private def ruleId : String := "proj.prune"

private def rules := explorationRules ++ projectionFamily

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## The document schema -/

/-- The document column: a flat record with named scalar sub-attributes.
`$.status` is text, `$.latency_ms` is a number, `$.user_id` is a number. -/
private def docType : DataType :=
  .record [("status", .text), ("latency_ms", .number), ("user_id", .number)]

/-- Source schema has width 3: the record document plus two sibling columns, so a
2-column projection is strictly narrow (`2 < 3`). -/
private def sources : Schemas := fun _ => some [docType, .number, .scalar .text]

/-- Typed extraction of `$.status` (TEXT). -/
private def statusExpr : Expr := .call (.field "status" .text) (.col 0) (.lit .null)

/-- Typed extraction of `$.latency_ms` (number), reading only that subcolumn. -/
private def latencyExpr : Expr := .call (.field "latency_ms" .number) (.col 0) (.lit .null)

/-- Typed extraction of `$.user_id` (number). -/
private def userIdExpr : Expr := .call (.field "user_id" .number) (.col 0) (.lit .null)

/-- Concrete documents: a full one, one with a NULL document, one with the
`latency_ms` attribute missing, one with `latency_ms` carrying the wrong tag, one with
a duplicated document, and one whose `user_id` is absent. -/
private def docs : Table :=
  [ [.record [("status", .text "200"), ("latency_ms", .num 12), ("user_id", .num 7)],
     .num 1, .text "a"],
    [.null, .num 2, .text "b"],
    [.record [("status", .text "500"), ("user_id", .num 3)], .num 3, .text "c"],
    [.record [("status", .text "200"), ("latency_ms", .text "12"), ("user_id", .num 4)],
     .num 4, .text "d"],
    [.record [("status", .text "200"), ("latency_ms", .num 12), ("user_id", .num 7)],
     .num 1, .text "a"],
    [.record [("status", .text "404")], .num 6, .text "f"] ]

private def data : DB := fun name => if name == "api_logs" then docs else []

/-! ## Extraction semantics -/

private def extractStatus (r : Row) : Cell := statusExpr.eval r
private def extractLatency (r : Row) : Cell := latencyExpr.eval r
private def extractUserId (r : Row) : Cell := userIdExpr.eval r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem extraction :
    -- full document: each subcolumn read directly
    extractStatus (docs[0]!) = .text "200" ∧
    extractLatency (docs[0]!) = .num 12 ∧
    extractUserId (docs[0]!) = .num 7 ∧
    -- NULL document: every extraction is NULL
    extractStatus (docs[1]!) = .null ∧
    extractLatency (docs[1]!) = .null ∧
    extractUserId (docs[1]!) = .null ∧
    -- missing attribute: NULL, sibling subcolumn still readable
    extractLatency (docs[2]!) = .null ∧
    extractStatus (docs[2]!) = .text "500" ∧
    -- wrong tag: `latency_ms` is text, the typed read coerces to NULL
    extractLatency (docs[3]!) = .null ∧
    -- duplicate document reads identically
    extractLatency (docs[4]!) = .num 12 ∧
    -- absent `user_id`
    extractUserId (docs[5]!) = .null := by decide

/-- Narrow projection reading only the two typed subcolumns, leaving `user_id` and
both sibling columns unread. -/
private def narrow : List Expr := [statusExpr, latencyExpr]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem narrow_projection :
    docs.map (project narrow) =
      [ [.text "200", .num 12], [.null, .null], [.text "500", .null],
        [.text "200", .null], [.text "200", .num 12], [.text "404", .null] ] ∧
    docs.map (project [latencyExpr]) =
      [[.num 12], [.null], [.null], [.null], [.num 12], [.null]] ∧
    (docs.map (project narrow)).length = docs.length := by decide

/-! ## The registered pruning rule -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- A `UNION ALL` of two document shards, narrow-projected to the two typed
subcolumns.  Root `1` is a second consumer of the shared `UNION ALL` node (wide),
which must survive the pruning rewrite unchanged. -/
private def unionInput : MultiRoot :=
  ⟨[.project narrow 0, .union true 0 1, .scan "api_logs", .scan "api_logs"], [0, 1, 0]⟩

/-- The pushed form produced by `pruneUnionExpansion`: the narrow projection is
applied to both branches while the original `UNION ALL` node stays in place for
root `1`. -/
private def unionPushed : MultiRoot :=
  ⟨[.union true 0 1, .project narrow 2, .project narrow 2,
    .union true 0 1, .scan "api_logs", .scan "api_logs"], [0, 3, 0]⟩

private def wideProj : List Expr := [statusExpr, latencyExpr, userIdExpr]

private def wideInput : MultiRoot :=
  ⟨[.project wideProj 0, .union true 0 1, .scan "api_logs", .scan "api_logs"], [0, 1, 0]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- narrow projection fires and pushes through UNION ALL
    ((pruneUnionExpansion sources).toPass ruleId).run unionInput = unionPushed ∧
    unionInput.validate sources =
      some [[.scalar .text, .number], [docType, .number, .scalar .text],
            [.scalar .text, .number]] ∧
    unionPushed.validate sources = unionInput.validate sources ∧
    -- negative control: wide projection (width 3, not < 3) must NOT fire
    ((pruneUnionExpansion sources).toPass ruleId).run wideInput = wideInput := by decide

/-! ## The optimizer contract over the real `Optimizer.optimize` -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := unionInput, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (s : Schemas) (m : MultiRoot) (db : DB),
      (((pruneUnionExpansion s).toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        unionInput.validate (request strategy true).sources ∧
      r.execute db backend = unionInput.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun s m db => ((pruneUnionExpansion s).toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent expected tables -/

private def wideShard : Table := docs ++ docs

private def expectedNarrow : Table :=
  docs.map (project narrow) ++ docs.map (project narrow)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem expected_tables :
    unionInput.eval data = [ expectedNarrow, wideShard, expectedNarrow ] ∧
    expectedNarrow =
      [ [.text "200", .num 12], [.null, .null], [.text "500", .null],
        [.text "200", .null], [.text "200", .num 12], [.text "404", .null],
        [.text "200", .num 12], [.null, .null], [.text "500", .null],
        [.text "200", .null], [.text "200", .num 12], [.text "404", .null] ] ∧
    expectedNarrow.length = 12 ∧ wideShard.length = 12 := by decide

/-! ## Regression: exact, bounded 1, hep 1 and the disabled control -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective unionInput
  let shape := if enabled then r.plan == unionPushed || r.plan == unionInput else r.plan == unionInput
  let costOK := r.cost ≤ baseline
  return shape && costOK &&
    r.execute data {} == [expectedNarrow, wideShard, expectedNarrow] &&
    r.plan.validate sources == unionInput.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- The disabled control leaves the plan and the modelled cost untouched.
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == unionInput && r.cost == opt.objective unionInput

/-- Empty shards are handled without fabricating rows. -/
private def emptyData : DB := fun _ => []
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute emptyData {} == [[], [], []]

/-! ## Near misses of the extraction primitive -/

-- an absent attribute is NULL, never an error
#guard (Builtin.field "not_there" .text).eval (.record [("status", .text "200")]) .null = .null
-- a non-record receiver is NULL
#guard (Builtin.field "status" .text).eval (.scalar (.text "200")) .null = .null
-- a NULL receiver is NULL
#guard (Builtin.field "status" .text).eval .null .null = .null
-- an empty record is NULL
#guard (Builtin.field "status" .text).eval (.record []) .null = .null
-- a value with the wrong tag coerces to NULL
#guard (Builtin.field "status" .number).eval (docs[0]![0]!) .null = .null

def evidence : Evidence :=
  ⟨"col.subcolumn-prune", ``pruneUnionExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "Typed subcolumn extraction from records with NULL, missing and wrong-tag attributes, plus narrow-projection pruning through UNION ALL over shared scans with repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColSubcolumnPrune
