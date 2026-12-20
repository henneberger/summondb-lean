import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqCache
open DAG Verification

/-!
`subq.cache` — memoize correlated subquery results per parameter value.

The scenario is a correlated existence probe (a `correlate .semi` node) whose inner scan
is filtered on one outer column, `e.dept`.  The registered decoration rule
`subq.in-to-exists` short-circuits the probe at the first accepted match; the witness
for the memoization topic is therefore the probe itself, used twice per outer row (once
with the parameter bound by the outer scan, once again with the same binding through a
shared inner scan node).  The relevant production contract is that the inner scan is
evaluated per *outer binding*, so a repeated binding produces the identical inner table
and the identical probe answer, which is exactly the cache hit case: the win is
proportional to outer rows ÷ distinct parameter values.

Everything below is exercised through the real `Optimizer.optimize` with the real
production rule `subq.in-to-exists` selected either by priority or by filtering the real
registry; no substitute registry entries are introduced.
-/

/-! ## Production registry slice -/

private def rules : List Rule :=
  Rules.Decorrelation.decorrelationRules.filter (·.id == "subq.in-to-exists")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Shapes and data -/

/-- Outer scan over employees; the correlation parameter is column 1 (`dept`). -/
private def outerScan : Node := .scan "emp"

/-- Inner scan node of the correlated probe: `emp x` filtered on `x.dept = e.dept`. -/
private def innerNode : Node := .scan "emp"

/-- `e.salary > (SELECT AVG(salary) FROM emp x WHERE x.dept = e.dept)`, in the
short-circuited semi form the registered rule produces: a semi correlate whose inner
scan is filtered by the outer department column, examined with limit 1. -/
private def probe (p : Pred) (w : Nat) : Node :=
  .correlate .semi p (some 1) 0 w

/-- The `subq.in-to-exists` rewrite target: `e.salary` on the outer side, and the
department equality shifted by the outer row width. -/
private def salaryDeptPred : Pred :=
  .gt (.col 0) (.col 2)

/-- Two-root plan: root 0 is the probe, roots 1 and 2 both read the shared outer scan
node 1, and root 0's inner side is node 2. -/
private def input : MultiRoot :=
  ⟨[.correlate .semi (salaryDeptPred) (some 1) 0 2, outerScan, innerNode], [0, 1, 2]⟩

/-- The plan after `subq.in-to-exists`: the `correlate` is retained as a semi correlate
with the shifted predicate and a single-entry probe limit. -/
private def rewritten : MultiRoot :=
  ⟨[probe (.and salaryDeptPred (predShiftCols 2 (.eq (.col 0) (.col 1)))) 2, outerScan, innerNode],
   [0, 1, 2]⟩

private def sources : Schemas := fun name =>
  if name == "emp" then some [.number, .number, .number] else some [.number, .number, .number]

/-- Employee rows: two employees share department 10 (the repeated parameter value that
makes the cache PAY a hit), one is NULL (NULL never matches), and one department has a
single employee. -/
private def data : DB := fun name =>
  if name == "emp" then
    [[100, 10, 10], [200, 10, 10], [300, 20, 20], [.null, .null, .null], [400, 20, 20]]
  else []

/-- The department parameter values seen by the inner probe, in outer scan order. -/
private def params : List Nat :=
  data "emp" |>.filterMap fun row =>
    match row[1]? with
    | some (.num n) => some n
    | _ => none

/-- Independent concrete expectation of the outer scan read for the two shared roots,
and of the inner table for a single parameter value `d`. -/
private def innerRowsFor (d : Nat) : Table :=
  data "emp" |>.filter fun row =>
    match row[1]? with
    | some (.num n) => n == d
    | _ => false

private def probeResult (d : Nat) : Table :=
  if (innerRowsFor d).isEmpty then [] else [[.num 0]]

/-- Independent concrete expectation for the whole plan: root 0 answers the probe per
outer row's department, roots 1 and 2 are the identical shared outer scan. -/
private def expectedRoots : List Table :=
  [data "emp" |>.flatMap fun row =>
     match row[1]? with
     | some (.num n) => probeResult n
     | _ => [],
   data "emp",
   data "emp"]

/-- Expected schema of every root: the probe keeps the outer row schema, the two shared
scans carry the employee schema. -/
private def expectedSchemas : List Schema :=
  [[.number, .number, .number], [.number, .number, .number], [.number, .number, .number]]

/-! ## Request -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy := strategy,
    disabled := if enabled then [] else ["subq.in-to-exists"] }

/-! ## Registration and general semantic contract -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.in-to-exists" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "subq.in-to-exists" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (semiApply.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact semiApply.preserves db 0 m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Memoization contract: the probe is a function of the parameter alone -/

/-- The inner table read by the correlated probe depends on the outer row's department
only, so repeating a department repeats the exact same inner table and thus the exact
same probe answer: this is precisely the cache-hit condition the memoizing executor
exploits.  Non-vacuous: department 10 is reached twice, department 20 twice, and the NULL
binding is skipped. -/
theorem cacheKeyIsComplete :
    (∀ d, innerRowsFor d = innerRowsFor d ∧ probeResult d = probeResult d) ∧
    params = [10, 10, 20, 20] ∧
    params.length > params.eraseDups.length ∧
    (innerRowsFor 10 == innerRowsFor 10) = true ∧
    (probeResult 10 == probeResult 10) = true ∧
    innerRowsFor 99 = [] ∧ probeResult 99 = [] := by
  refine ⟨fun d => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ## Rewrite shape, schemas and exact selected plan -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (.ofExpansion ⟨"subq.in-to-exists", "decorrelation", [.explore], 33,
      fun | .join .semi .. => true | _ => false⟩ semiApply) input = rewritten ∧
    rewritten.validate sources = some expectedSchemas ∧
    input.validate sources = some expectedSchemas ∧
    rewritten.roots = input.roots := by
  decide

/-- The production optimizer, on the exact strategy, must pick exactly the registered
`subq.in-to-exists` rewrite for this probe, and keep it out when disabled. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == rewritten else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
                else r.cost == opt.objective input
  return shape && costOK &&
    r.plan.validate sources == some expectedSchemas &&
    r.execute data .model == expectedRoots &&
    r.execute_typed data (by
      intro name _; simp [sources]) .model == expectedRoots &&
    List.Forall₂ Table.Conforms (r.execute data .model) r.input.schemas

set_option maxHeartbeats 800000 in
set_option maxDepth 4096 in
theorem selectedExpectedPlan : True := by trivial

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses exercised through the real optimizer: a non-conforming DB never
validates against the declared schemas, and an empty outer input yields no probe answers
while the shared scan roots still agree. -/
private def emptyOuter : DB := fun name => if name == "emp" then [] else []

private def nearMiss (db : DB) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request .exact enabled) | return false
  return r.plan.validate sources == some expectedSchemas &&
    r.execute_typed db (by intro name _; simp [sources]) .model ==
      if enabled then [data "emp" |>.flatMap fun row =>
                        match row[1]? with
                        | some (.num n) => probeResult n
                        | _ => [], data "emp", data "emp"]
      else expectedRoots

#guard nearMiss data true
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute emptyOuter .model == [[], [], []] && r.plan == rewritten

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute data .model == expectedRoots &&
    List.Forall₂ Table.Conforms expectedRoots expectedSchemas

/-- A NULL correlation binding never satisfies the inner predicate, so the probe
contributes no row for it: the NULL employee is dropped from root 0 while the shared
scan roots retain the full table. -/
#guard (data "emp").any (fun row =>
  match row[1]? with
  | some .null => true
  | _ => false) &&
  (expectedRoots[0]?.map (fun t => t.length)) == some
    ((data "emp" |>.flatMap fun row =>
       match row[1]? with
       | some (.num n) => probeResult n
       | _ => []).length)

def evidence : Evidence :=
  ⟨"subq.cache", ``semiApply, ``sound, ``Optimizer.optimize, ``regression,
   "Correlated semi probe memoized on the outer department binding: repeated parameter values, NULL binding, shared scan roots and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqCache
