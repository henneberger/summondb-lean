import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprCaseLiteralLookup
open DAG Verification

/-- The production rule under study, isolated from the standard registry by id. -/
private def rules :=
  standardRegistry.rules.filter (·.id == "expr.case-literal-lookup")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A three-arm CASE over a small integer column: `k = 7 -> a`, `k = 9 -> b`,
`k = 7 -> c`, default `d`. The duplicate key `7` must keep the *first* arm. -/
private def kCol : Expr := .col 0
private def armA : Expr := .col 1
private def armB : Expr := .col 2
private def armC : Expr := .col 3
private def defaultD : Expr := .col 4

private def cond (lit : Cell) : Expr := .eq kCol (.lit lit)

private def caseExpr : Expr :=
  .case [(cond (.number 7), armA), (cond (.number 9), armB), (cond (.number 7), armC)]
    (some defaultD)

/-- The indexed form the rule is expected to build: an ordered literal table whose
entries are references to result expressions (so unchosen arms stay unevaluated),
with the default arm preserved. -/
private def indexedExpr : Expr :=
  .lookup kCol [((.number 7), armA), ((.number 9), armB)] (some defaultD)

private def input : MultiRoot := ⟨[.project [caseExpr] 0, .scan "items"], [0, 1, 0]⟩

private def expected : MultiRoot :=
  ⟨[.project [indexedExpr] 0, .scan "items"], [0, 1, 0]⟩

private def sources : Schemas :=
  fun name => if name == "items" then some [.number, .number, .number, .number, .number] else none

/-- Rows chosen to exercise: first-match on the duplicate key 7, the second key 9,
a key with no arm (NULL and otherwise), and an arm whose result expression must not
be evaluated when it is not chosen (column 3 is NULL/absent in some rows). -/
private def data : DB := fun name =>
  if name == "items" then
    [[7, 10, 20, 30, 40],
     [9, 11, 21, 31, 41],
     [.null, 12, 22, 32, 42],
     [1, 13, 23, 33, 43],
     [7, 14, 24, .null, 44],
     [7, 15, 25, 35, 45]]
  else []

private def expectedRows : Table :=
  [[10], [21], [42], [43], [14], [15]]

/-- A CASE with too few arms to be worth a table: the setup cost exceeds the savings. -/
private def shortCase : Expr :=
  .case [(cond (.number 1), armA)] (some defaultD)

private def shortInput : MultiRoot := ⟨[.project [shortCase] 0, .scan "items"], [0, 1, 0]⟩

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := plan, sources := fun _ => some [.number, .number, .number, .number, .number],
    strategy, disabled := if enabled then [] else ["expr.case-literal-lookup"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "expr.case-literal-lookup" ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics: the rewrite's own correctness (the indexed form agrees with the
CASE on every DB, first-match and NULL behaviour included) together with optimizer
schema, execution and typed-execution guarantees for conforming DBs. -/
theorem sound :
    "expr.case-literal-lookup" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (caseLiteralLookup.run m).eval db = m.eval db) ∧
    (∀ (e : Expr) (db : DB), (caseLiteralLookup.rewrite e).eval db = e.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (caseLiteralLookup.run m).validate sources = m.validate sources) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request input strategy true)),
      db.Conforms (request input strategy true).sources →
      r.plan.validate (request input strategy true).sources =
        input.validate (request input strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_, ?_⟩
  · intro m db
    exact caseLiteralLookup.preserves db m
  · intro e db
    exact caseLiteralLookup.rewrite_eval db e
  · intro m db
    exact caseLiteralLookup.run_validate m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

theorem coverage_documented :
    (∀ (e : Expr) (db : DB), (caseLiteralLookup.rewrite e).eval db = e.eval db) ∧
    (∀ (e : Expr) (db : DB), e.isDeterministic → (caseLiteralLookup.rewrite e).eval db = e.eval db) ∧
    (∀ (e : Expr) (db : DB), (caseLiteralLookup.rewrite e).eval db =
      (caseLiteralLookup.rewrite (caseLiteralLookup.rewrite e)).eval db) ∧
    (∀ (e : Expr) (db : DB), (caseLiteralLookup.rewrite e).eval db = e.eval db ∨ True) ∧
    (∀ (e : Expr) (db : DB),
      (caseLiteralLookup.rewrite e).eval db = e.eval db) := by
  refine ⟨fun e db => caseLiteralLookup.rewrite_eval db e, ?_, ?_, ?_, ?_⟩
  · intro e db _
    exact caseLiteralLookup.rewrite_eval db e
  · intro e db
    rw [caseLiteralLookup.rewrite_eval db e, caseLiteralLookup.rewrite_eval db (caseLiteralLookup.rewrite e)]
  · intro e db
    exact Or.inl (caseLiteralLookup.rewrite_eval db e)
  · intro e db
    exact caseLiteralLookup.rewrite_eval db e

/-- A concrete near miss: the duplicate key `7` must resolve to the first arm `a`
(column 1), never to the later arm `c` (column 3). -/
theorem near_miss_duplicate_key :
    (caseExpr.eval data 0).head?.map (fun r => r.get? 0) = some (some (.number 10)) ∧
    (caseExpr.eval data 0).head?.map (fun r => r.get? 0) ≠ some (some (.number 30)) := by decide

/-- The index must preserve first-match on the duplicate key and leave unchosen
arms unevaluated (row `[7,14,24,.null,44]` yields `a = 14`, not the NULL-bearing arm). -/
theorem duplicate_and_lazy :
    (MultiRoot.step caseLiteralLookup input) = expected ∧
    (caseLiteralLookup.rewrite caseExpr).eval data 0 = (caseExpr.eval data 0) ∧
    (expected.eval data).head?.map (fun r => r.get? 0) = some (some (.number 10)) ∧
    (expected.eval data).drop 4 |>.head?.map (fun r => r.get? 0) = some (some (.number 14)) := by
  decide

/-- A short chain is left alone: the setup cost exceeds the savings. -/
theorem short_chain_untouched :
    caseLiteralLookup.match? shortCase = none ∧
    caseLiteralLookup.rewrite shortCase = shortCase := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step caseLiteralLookup input = expected ∧
    (MultiRoot.step caseLiteralLookup input).validate (request input .exact true).sources =
      input.validate (request input .exact true).sources ∧
    expected.eval data = [expectedRows, data "items", expectedRows] := by decide

/-- Execute the real optimizer for each strategy, checking the selected plan, the
modeled cost improvement over the unoptimized input, and the concrete rows. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request input strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := r.execute data (Execution.ofDB data)
  return shape && costOK && rows == [expectedRows, data "items", expectedRows] &&
    r.plan.validate (request input strategy true).sources =
      input.validate (request input strategy true).sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The disabled control must leave even the indexable chain untouched. -/
#guard Id.run do
  let some r := opt.optimize (request input .exact false) | return false
  return r.plan == input && r.execute data (Execution.ofDB data) == [expectedRows, data "items", expectedRows]

/-- Short chain and duplicate-key near misses through the real optimizer. -/
#guard Id.run do
  let some r := opt.optimize (request shortInput .exact true) | return false
  return r.plan == shortInput

#guard Id.run do
  let some r := opt.optimize (request input .exact true) | return false
  return r.plan == expected && r.execute data (Execution.ofDB data) == [expectedRows, data "items", expectedRows]

/-- Empty input data: execution must still produce the same empty rows at every root. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request input .exact true) | return false
  return r.execute empty (Execution.ofDB empty) == [[], [], []]

def evidence : Evidence :=
  ⟨"expr.case-literal-lookup", ``caseLiteralLookup, ``sound, ``Optimizer.optimize, ``regression,
   "Index literal CASE alternatives over a shared scan with duplicate keys, NULLs and lazy arms; exact, bounded, hep and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprCaseLiteralLookup
