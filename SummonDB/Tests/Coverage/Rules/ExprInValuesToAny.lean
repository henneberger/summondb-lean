import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprInValuesToAny
open DAG Verification

/-!
# Coverage: `expr.in-values-to-any`

`col IN (VALUES v1, v2, ...)` is parsed as a semi-join against a one-column constant
`VALUES` scan. `sealValuesRule` collapses it into `col = ANY(ARRAY[...])` on the base
scan. This file exercises the production registry with only unrelated IDs disabled,
asserts independently derived rows/schemas, and pins the actual cost winner of the
optimizer's search.
-/

private def rules := standardRegistry.rules.filter (·.id == "expr.in-values-to-any")

/-- Every unrelated production rule ID, so the shared registry contributes exactly the rule
    under test in the optimizer fixtures. -/
private def disabledIds : List String :=
  (standardRegistry.rules.map (·.id)).filter (· != "expr.in-values-to-any")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  match name with
  | "orders" => some [.scalar .text, .number]
  | "empty" => some [.number]
  | _ => none

/-! ## Independently specified fixtures -/

/-- Column 0 (`status`) is text, column 1 (`total`) is a numeric payload. -/
private def dbOrders : DB := fun name =>
  match name with
  | "orders" => [[.text "new", .num 1], [.text "paid", .num 2], [.null, .num 3],
                 [.text "paid", .num 4], [.text "x", .num 5], [.text "shipped", .num 6]]
  | "empty" => [[.num 9]]
  | _ => []

/-- Case 1: exact — one filter over the base scan `orders`, payloads `paid`/`shipped`.
    References are relative to the next node; the root is absolute. -/
private def gOrders : Graph :=
  [.join .semi (.eq (.col 0) (.col 2)) 1 0,
   .scan "orders",
   .values [.scalar .text] [[.text "paid"], [.text "shipped"]]]

private def gOrdersOut : Graph :=
  [.filter (sealedIn 0 [.text "paid", .text "shipped"]) 1,
   .scan "orders",
   .values [.scalar .text] [[.text "paid"], [.text "shipped"]]]

/-- The expansion's rebuild swaps the head node for a filter; nodes behind it keep their
    offsets, so the single root `[0]` of this fixture still addresses the filter. -/
private def mOrders : MultiRoot := ⟨gOrders, [0]⟩
private def mOrdersOut : MultiRoot := ⟨gOrdersOut, [0]⟩

private def rowsOrders : Table :=
  [[.text "paid", .num 2], [.text "paid", .num 4], [.text "shipped", .num 6]]

private def schemaOrders : List Schema := [[.scalar .text, .number]]

/-- The expansion's rebuild swaps the head node for a filter; nodes behind it keep their
    offsets, so the single root `[0]` of this fixture still addresses the filter. -/
private def mOrdersRebuilt : MultiRoot := mOrdersOut

/-- Case 2: duplicate payload entries and a NULL element. -/
private def gDup : Graph :=
  [.join .semi (.eq (.col 0) (.col 2)) 1 0,
   .scan "orders",
   .values [.scalar .text]
     [[.text "paid"], [.text "paid"], [.null], [.text "x"], [.text "x"]]]

private def gDupOut : Graph :=
  [.filter (sealedIn 0 [.text "paid", .text "paid", .null, .text "x", .text "x"]) 1,
   .scan "orders",
   .values [.scalar .text]
     [[.text "paid"], [.text "paid"], [.null], [.text "x"], [.text "x"]]]

private def mDup : MultiRoot := ⟨gDup, [0]⟩
private def mDupOut : MultiRoot := ⟨gDupOut, [0]⟩

private def rowsDup : Table :=
  [[.text "paid", .num 2], [.text "paid", .num 4], [.text "x", .num 5]]

/-- Case 3: NULL-only payload — every row is UNKNOWN, never TRUE. -/
private def gNull : Graph :=
  [.join .semi (.eq (.col 0) (.col 2)) 1 0,
   .scan "orders",
   .values [.scalar .text] [[.null]]]

private def gNullOut : Graph :=
  [.filter (sealedIn 0 [.null]) 1,
   .scan "orders",
   .values [.scalar .text] [[.null]]]

private def mNull : MultiRoot := ⟨gNull, [0]⟩
private def mNullOut : MultiRoot := ⟨gNullOut, [0]⟩

/-- Case 4: empty payload — the rewrite fires and yields FALSE for every row. -/
private def gEmpty : Graph :=
  [.join .semi (.eq (.col 0) (.col 2)) 1 0,
   .scan "orders",
   .values [.scalar .text] []]

private def gEmptyOut : Graph :=
  [.filter (sealedIn 0 []) 1,
   .scan "orders",
   .values [.scalar .text] []]

private def mEmpty : MultiRoot := ⟨gEmpty, [0]⟩
private def mEmptyOut : MultiRoot := ⟨gEmptyOut, [0]⟩

/-! ### Valid near misses: each guard branch must leave the plan untouched -/

/-- Payload is multi-column, so `scalarEntries (atoms rs) ≠ rs`. -/
private def gMultiPayload : Graph :=
  [.join .semi (.eq (.col 0) (.col 2)) 1 0,
   .scan "orders",
   .values [.scalar .text, .number] [[.text "paid", .num 1]]]

/-- Predicate equates a column with a literal instead of a second column. -/
private def gNonColumnPred : Graph :=
  [.join .semi (.eq (.col 0) (.lit (.text "paid"))) 1 0,
   .scan "orders",
   .values [.scalar .text] [[.text "paid"]]]

/-- The projected left input has width 1, but `c = 3`: the `c < w` guard rejects it. -/
private def gOutOfRangeCol : Graph :=
  [.join .semi (.eq (.col 0) (.col 3)) 1 0,
   .project [.col 0] 2,
   .scan "orders",
   .values [.scalar .text] [[.text "paid"]]]

/-- Join kind is not semi. -/
private def gInnerJoin : Graph :=
  [.join .inner (.eq (.col 0) (.col 2)) 1 0,
   .scan "orders",
   .values [.scalar .text] [[.text "paid"]]]

/-- Right input is not a `VALUES` node. -/
private def gRightScan : Graph :=
  [.join .semi (.eq (.col 0) (.col 2)) 1 0,
   .scan "orders",
   .scan "orders"]

private def mMultiPayload : MultiRoot := ⟨gMultiPayload, [0]⟩
private def mNonColumnPred : MultiRoot := ⟨gNonColumnPred, [0]⟩
private def mOutOfRangeCol : MultiRoot := ⟨gOutOfRangeCol, [0]⟩
private def mInnerJoin : MultiRoot := ⟨gInnerJoin, [0]⟩
private def mRightScan : MultiRoot := ⟨gRightScan, [0]⟩

private def missRows : Table :=
  [[.text "new", .num 1], [.text "paid", .num 2], [.null, .num 3],
   [.text "paid", .num 4], [.text "x", .num 5], [.text "shipped", .num 6]]

/-- Each near-miss plan, the independently derived rows it produces, and its schema. -/
private def nearMisses : List (MultiRoot × List Table × List Schema) :=
  [(mMultiPayload, [missRows], schemaOrders),
   (mNonColumnPred, [missRows], schemaOrders),
   -- projected rows are `[text]`; `col 3` is NULL; `NULL = payload` is UNKNOWN.
   (mOutOfRangeCol, [[]], [[.scalar .text]]),
   -- inner join over a width-2 left and a width-1 payload: `col 2` is out of bounds, so
   -- every comparison is UNKNOWN and no row is produced.
   (mInnerJoin, [[]], [[.scalar .text, .number], [.scalar .text]]),
   -- semi-join of `orders` against itself: `col 2` is out of bounds, so nothing matches.
   (mRightScan, [[]], schemaOrders)]

/-! ### Roots: repeated roots and a shared consumer scan, in root order -/

/-- Root 0 is the rewritten filtered output, root 2 is the shared `VALUES` payload, and
root 0 repeats the rewritten root in root order. -/
private def mRoots : MultiRoot := ⟨gOrders, [0, 2, 0]⟩
private def mRootsOut : MultiRoot := ⟨gOrdersOut, [0, 2, 0]⟩

private def rowsValues : Table := [[.text "paid"], [.text "shipped"]]

private def allRootRows : List Table := [rowsOrders, rowsValues, rowsOrders]

private def schemaRoots : List Schema :=
  [[.scalar .text, .number], [.scalar .text], [.scalar .text, .number]]

/-! ## Registry membership and semantic soundness -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "expr.in-values-to-any" ∈ standardRegistry.rules.map (·.id) := by decide

/-- `sealValues` is sound for every database: each rewritten node evaluates identically. -/
theorem preserves : ∀ (db : DB) (m : MultiRoot),
    (m.rebuild sealValues none).eval db = m.eval db := by
  intro db m
  exact MultiRoot.rebuild_correct sealValues none db m

theorem rule_sound : sealValuesRule.id = "expr.in-values-to-any" ∧
    (∀ (db : DB) (m : MultiRoot), (m.rebuild sealValues none).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (db : DB) (backend : Execution)
      (r : OptimizationResult opt q),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨rfl, preserves, ?_⟩
  intro q db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent concrete regressions (pure `MultiRoot.step`, no optimizer) -/

/-- The pass alone rewrites every positive case, leaves every near miss untouched, and
preserves outputs and validation. -/
private def step (m : MultiRoot) : MultiRoot :=
  MultiRoot.step (sealValues.toPass "expr.in-values-to-any") m

/-- Optimizer validation, execution and typed execution for a conforming concrete case. -/
private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then disabledIds else "expr.in-values-to-any" :: disabledIds }

private def check (m : MultiRoot) (expectedPlan : MultiRoot) (expectedRows : List Table)
    (expectedSchemas : List Schema) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request m strategy enabled) | return false
  let baseline := opt.objective m
  return r.plan == expectedPlan &&
    r.cost == opt.objective expectedPlan &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.plan.validate sources == some expectedSchemas &&
    r.execute dbOrders == expectedRows &&
    r.execute dbOrders == m.eval dbOrders

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- The expanded pass keeps a single root; the rewrite replaces the head node in place,
    so the root stays `0` and the payload node keeps its offset. -/
theorem regression :
    step mOrders = mOrdersOut ∧
    step mDup = mDupOut ∧
    step mNull = mNullOut ∧
    step mEmpty = mEmptyOut ∧
    step mMultiPayload = mMultiPayload ∧
    step mNonColumnPred = mNonColumnPred ∧
    step mOutOfRangeCol = mOutOfRangeCol ∧
    step mInnerJoin = mInnerJoin ∧
    step mRightScan = mRightScan ∧
    step mRoots = mRootsOut ∧
    step mOrders = mOrdersRebuilt ∧
    (step mOrders).validate sources = some [[.scalar .text, .number]] ∧
    (step mDup).validate sources = some [[.scalar .text, .number]] ∧
    (step mNull).validate sources = some [[.scalar .text, .number]] ∧
    (step mEmpty).validate sources = some [[.scalar .text, .number]] ∧
    (step mRoots).validate sources = some schemaRoots ∧
    (step mOrders).eval dbOrders = [rowsOrders] ∧
    (step mDup).eval dbOrders = [rowsDup] ∧
    (step mNull).eval dbOrders = [[]] ∧
    (step mEmpty).eval dbOrders = [[]] ∧
    (step mRoots).eval dbOrders = allRootRows ∧
    (step mOrders).eval dbOrders = mOrders.eval dbOrders ∧
    (step mDup).eval dbOrders = mDup.eval dbOrders ∧
    (step mNull).eval dbOrders = mNull.eval dbOrders ∧
    (step mEmpty).eval dbOrders = mEmpty.eval dbOrders ∧
    (step mRoots).eval dbOrders = mRoots.eval dbOrders ∧
    (step mMultiPayload).eval dbOrders = mMultiPayload.eval dbOrders ∧
    (step mNonColumnPred).eval dbOrders = mNonColumnPred.eval dbOrders ∧
    (step mOutOfRangeCol).eval dbOrders = mOutOfRangeCol.eval dbOrders ∧
    (step mInnerJoin).eval dbOrders = mInnerJoin.eval dbOrders ∧
    (step mRightScan).eval dbOrders = mRightScan.eval dbOrders ∧
    nearMisses.all (fun (given, rows, schemas) =>
      step given == given && given.eval dbOrders == rows &&
        given.validate sources == some schemas) = true := by
  repeat' (first
    | exact ⟨by decide, by decide⟩
    | apply And.intro
    | exact (sealValues.toPass "expr.in-values-to-any").preserves dbOrders _
    | decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem optimizer_orders_exact :
    check mOrders mOrdersOut [rowsOrders] schemaOrders .exact true = true ∧
    check mOrders mOrders [rowsOrders] schemaOrders .exact false = true := by
  decide

#guard check mOrders mOrdersOut [rowsOrders] schemaOrders .exact true
#guard check mOrders mOrdersOut [rowsOrders] schemaOrders (.bounded 1) true
#guard check mOrders mOrdersOut [rowsOrders] schemaOrders (.hep 1) true
#guard check mOrders mOrders [rowsOrders] schemaOrders .exact false
#guard check mRoots mRootsOut [rowsOrders, rowsValues, rowsOrders] schemaRoots .exact true
#guard check mRoots mRoots [rowsOrders, rowsValues, rowsOrders] schemaRoots .exact false
#guard check mDup mDupOut [rowsDup] schemaOrders .exact true
#guard check mNull mNullOut [[]] schemaOrders .exact true
#guard check mEmpty mEmptyOut [[]] schemaOrders .exact true

/-- Every near miss runs through the optimizer unchanged, with cost equal to baseline. -/
#guard nearMisses.all fun (m, rows, schemas) => check m m rows schemas .exact true

/-- Selection actually fires: the rewritten plan beats the identity baseline. -/
#guard Id.run do
  let some r := opt.optimize (request mOrders .exact true) | return false
  return r.plan == mOrdersOut && r.cost < opt.objective mOrders

/-- Negative control: with the rewrite disabled the semi-join plan is retained verbatim. -/
#guard Id.run do
  let some r := opt.optimize (request mOrders .exact false) | return false
  return r.plan == mOrders && r.cost == opt.objective mOrders &&
    r.execute dbOrders == [rowsOrders] &&
    r.plan.validate sources == some [[.scalar .text, .number]]

def evidence : Evidence :=
  ⟨"expr.in-values-to-any", ``sealValuesRule, ``rule_sound, ``Optimizer.optimize, ``regression,
   "Semi-join col IN (VALUES ...) rewritten to col = ANY(ARRAY[...]) over one-column constant payloads: exact, bounded, hep, disabled, NULL, duplicates, empty payload, near misses, shared scan and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprInValuesToAny
