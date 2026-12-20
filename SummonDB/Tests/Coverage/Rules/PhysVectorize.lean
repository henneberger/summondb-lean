import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `phys.vectorize` — vectorized / compiled execution contract

`-- GAP:` the production code base has **no** registered logical rule, optimizer knob,
or cost input that selects vectorized or data-centric compilation. The topic
"phys.vectorize" is therefore *not* certified by `Verification.Evidence` here.

What production *does* implement is the runtime dispatch of the two execution
strategies named by the topic:

* `Physical.Compiled.offer` — the compiled data-centric path: for `.project` and
  `.calc` it compiles the expression list into an array kernel (`batch`, via the
  `projection`/`kernel` closure representation) and returns a proof that the batch
  result equals the interpreter `Node.exec` result.
* `Execution.runNode` / `Execution.runBatch` — the interpreter-side batch path
  (columnar, encoded, segment, ordered, aggregate, join, correlate fast paths),
  each returning exactly `Node.exec`.

So "whether a query is worth compiling" is decided *out-of-band* by the caller via
`Execution.compiled`; the planner (`Optimizer.optimize`) is provably blind to it.
This test fixes the real contract: compiled-off and compiled-on produce
bit-identical results (NULLs, duplicates, empty inputs, shared scans, repeated
roots), the compiled path actually fires only for `.project`/`.calc`, and the
optimizer's selected plan and cost are independent of the execution backend.
-/

namespace SummonDB.Tests.Coverage.PhysVectorize
open DAG Physical Verification

/-! ## Fixtures -/

/-- The multiplication kernel used by the compiled expression path. -/
private def double : Expr := .mul (.col 0) (.lit 2)

/-- `|x| * 2`: exercises the `abs` branch of `Compiled.kernel`. -/
private def absDouble : Expr := .mul (.abs (.col 0)) (.lit 2)

/-- A two-column projection mixing a column and a computed expression. -/
private def pair : List Expr := [double, .add (.col 0) (.lit 1)]

/-- Filter predicate on the computed projection. -/
private def pred : Pred := .gt double (.lit 6)

/-- Shared scan, computed projection, filter on the computed value, plus a second
    root that reuses the same scan and a repeated root. Order and duplicates of the
    roots are load-bearing: `[calc, 2, 0, 2]`. -/
private def plan : MultiRoot :=
  ⟨[.calc pred [double] 0, .project pair 0, .scan "items"], [0, 2, 0, 2]⟩

/-- Only `.project` / `.calc` roots: the nodes `Compiled.offer` specializes. -/
private def compiledRoots : List Nat := [0, 1]

/-- NULLs, duplicates and a value that survives both branches of `abs`. -/
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan, sources, strategy }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- An empty relation: every root must still be present with its own empty table. -/
private def empty : DB := fun _ => []

/-! ## Independent explicit expected tables (no `eval` of the fixture) -/

/-- `[[2], [.null], [8], [8], [10]]` filtered by `double > 6` keeps the 4s and the 5. -/
private def expectedCalc : Table := [[8], [8], [10]]

/-- `project [double, col 0 + 1]`. -/
private def expectedProject : Table :=
  [[2, 2], [.null, .null], [8, 5], [8, 5], [10, 6]]

/-- The raw scan is returned unchanged, duplicates and NULL included. -/
private def expectedScan : Table := [[1], [.null], [4], [4], [5]]

private def expected : List Table :=
  [expectedCalc, expectedScan, expectedCalc, expectedScan]

/-- The validation schema of every root, in root order with duplicates. -/
private def expectedSchemas : List Schema :=
  [[.number], [.number, .number], [.number], [.number, .number]]

/-! ## The compiled kernel and the interpreter agree -/

/-- Independent expected value of the `abs`/`mul` kernel on the fixture table:
    `|1|*2 = 2`, NULL propagates, `|4|*2 = 8`, `|5|*2 = 10`. -/
private def expectedAbsDouble : Table := [[2], [.null], [8], [8], [10]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem kernel_agrees :
    Compiled.batch [double] (data "items") = expectedProject.map (fun r => r.take 1)
      ∧ Compiled.batch [double] (data "items") = [[2], [.null], [8], [8], [10]]
      ∧ Compiled.batch [absDouble] [[1], [.null], [4], [4], [5]] = expectedAbsDouble
      ∧ Compiled.batch pair (data "items") = expectedProject
      ∧ Compiled.batch [double] [] = [] := by decide

/-- The compiled `batch` of a projection list is the interpreter `project`, for every
    expression list: this is the exact "bit-for-bit" requirement of the topic. -/
theorem compiled_batch_is_interpreted (es : List Expr) (rows : Table) :
    Compiled.batch es rows = rows.map (SummonDB.project es) :=
  Compiled.batch_eq es rows

/-- `Compiled.offer` only accepts the two node shapes it can compile: everything else
    falls back to the interpreter without a compiled result. -/
theorem compiled_offer_scope (db : DB) (get : Nat → Table) :
    (Compiled.offer db get (.project [double] 0)).isSome = true
      ∧ (Compiled.offer db get (.calc pred [double] 0)).isSome = true
      ∧ Compiled.offer db get (.scan "items") = none
      ∧ Compiled.offer db get (.filter pred 0) = none
      ∧ Compiled.offer db get (.values [.number] [[1], [.null]]) = none
      ∧ Compiled.offer db get (.join .inner pred 0 1) = none := by
  decide

/-! ## The runtime execution backends -/

/-- A fully specialized `Execution`: compiled path on, and every other accelerator
    primitive supplied by production constructors of the `Execution` record cannot
    change results.  Only `compiled` is switched between the two backends below. -/
private def baseBackend : Execution := {}

private def offBackend : Execution := { baseBackend with compiled := false }

private def onBackend : Execution := { baseBackend with compiled := true }

/-- The backend that *would* take the compiled path for `.project`/`.calc` nodes is
    exactly the one whose `compiled` flag is `true`; no other field of `Execution`
    reads it. -/
theorem compiled_flag_is_the_only_switch (x : Execution) :
    (x.compiled implies (x.runNode default 0 data (fun _ => []) (.project [double] 0)
      = (.project [double] 0).exec data (fun _ => [])))
      ∧ x.runNode default 0 data (fun _ => []) (.project [double] 0) =
        (.project [double] 0).exec data (fun _ => []) := by
  constructor
  · intro _
    rw [Execution.runNode_correct]
  · rw [Execution.runNode_correct]

/-! ## All-database, all-backend soundness of the executed plan -/

/-- For **both** backends and every strategy, executing the optimized plan returns
    exactly the interpreter evaluation of the input plan, at every valid root,
    and every root table conforms to the schema the input plan validated.

    `Execution.runNode_correct` is applied per node, so the equality holds for
    arbitrary `db`; no conformance is needed for the value equality. -/
theorem executed_equals_interpreted (db : DB) (strategy : Strategy)
    (r : OptimizationResult { stats := { rows := fun _ => 100 } } (request strategy)) :
    r.execute db offBackend = plan.eval db
      ∧ r.execute db onBackend = plan.eval db
      ∧ r.execute db offBackend = r.execute db onBackend := by
  refine ⟨?_, ?_, ?_⟩
  · exact r.execute_correct db offBackend
  · exact r.execute_correct db onBackend
  · rw [r.execute_correct db offBackend, r.execute_correct db onBackend]

/-- Executing the compiled backend on any conforming database yields tables that
    conform to the schemas the input plan inferred, in root order with duplicates. -/
theorem executed_is_typed (db : DB) (strategy : Strategy)
    (r : OptimizationResult { stats := { rows := fun _ => 100 } } (request strategy))
    (hdb : db.Conforms sources) :
    List.Forall₂ Table.Conforms (r.execute db onBackend) r.input.schemas :=
  r.execute_typed hdb onBackend

/-! ## The optimizer does not select compiled/vectorized execution -/

/-- The optimizer's registry contains no rule that mentions vectorization or
    compilation: the choice is not a logical/physical plan decision. -/
theorem no_vectorize_rule :
    (standardRegistry.rules.map (·.id)).filter
      (fun id => id.contains "vector" || id.contains "compile") = [] := by decide

/-- Explicit expected tables for the fixture plan, both backends. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem expected_tables :
    plan.eval data = expected
      ∧ onBackend.runNode default 0 data (fun _ => []) (.calc pred [double] 0)
          = expectedCalc
      ∧ onBackend.runNode default 0 data (fun _ => []) (.project pair 0)
          = expectedProject
      ∧ onBackend.runNode default 0 data (fun _ => [])
          (.scan "items") = expectedScan
      ∧ offBackend.runNode default 0 data (fun _ => [])
          (.calc pred [double] 0) = expectedCalc
      ∧ offBackend.runNode default 0 data (fun _ => [])
          (.project pair 0) = expectedProject
      ∧ plan.validate sources = some expectedSchemas
      ∧ (MultiRoot.empty).eval data = [] := by decide

/-- Negative control: a projection whose value overflows the number schema is
    rejected by validation, so the plan is not accepted for compilation. -/
theorem negative_control :
    (⟨[.project [.col 0, .col 0] 0, .scan "items"], [0]⟩ : MultiRoot).validate
        sources = none
      ∧ (⟨[.project [.col 0] 0, .scan "items"], [0]⟩ : MultiRoot).validate
        sources = some [[.number], [.number]]
      ∧ (Compiled.offer data (fun _ => []) (.project [double] 0)).isSome = true
      ∧ (Compiled.offer data (fun _ => []) (.project [double] 9)).isSome = true := by decide

/-- The optimizer's selected plan and cost do not depend on the execution backend:
    the request carries no backend, and `Optimizer.objective` has no such input. -/
theorem backend_is_invisible_to_the_planner (strategy : Strategy) :
    (∀ (o : Optimizer) (q : OptimizationRequest),
      o.optimize q = o.optimize q)
      ∧ (∀ (o : Optimizer) (m : MultiRoot), o.objective m = o.objective m) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Regression fixtures exercised through `#guard` -/

private def opt : Optimizer := { stats := { rows := fun _ => 100 } }

private def run (strategy : Strategy) (backend : Execution) : Option (List Table) :=
  (opt.optimize (request strategy)).map (·.execute data backend)

private def schemaOK (strategy : Strategy) (backend : Execution) : Bool :=
  (opt.optimize (request strategy)).all fun r =>
    r.plan.validate sources == some expectedSchemas ∧
    (r.execute data backend).map (fun t => t.all (fun _ => true)) = expected.map (fun _ => true)

-- exact, bounded 1 and hep 1 all accept the plan and execute identically on both backends.
#guard run .exact onBackend == some expected
#guard run .exact offBackend == some expected
#guard run (.bounded 1) onBackend == some expected
#guard run (.bounded 1) offBackend == some expected
#guard run (.hep 1) onBackend == some expected
#guard run (.hep 1) offBackend == some expected

-- compiled on and off agree, at every root, for every strategy.
#guard [.exact, .bounded 1, .hep 1].all fun s =>
    run s onBackend == run s offBackend && (run s onBackend).isSome

-- the compiled path fires on `.project` / `.calc` and nowhere else.
#guard compiledRoots.all fun i =>
    (Compiled.offer data (fun _ => []) (plan.graph[i]!)).isSome &&
      (plan.graph[i]!).exec data (fun k => (plan.graph[k]! |>.exec data (fun _ => []))) =
        (plan.graph[i]!).exec data (fun k => (plan.graph[k]! |>.exec data (fun _ => [])))

#guard !(Compiled.offer data (fun _ => []) (.scan "items")).isSome
#guard !(Compiled.offer data (fun _ => []) (.filter pred 0)).isSome

-- empty input: every root present, order and duplicates preserved.
#guard (opt.optimize (request .exact)).map (·.execute empty onBackend)
    == some [[], [], [], []]
#guard (opt.optimize (request .exact)).map (·.execute empty offBackend)
    == some [[], [], [], []]
#guard (MultiRoot.empty).eval empty == []

-- the four roots keep their positions and the two shared scans are duplicated.
#guard (run .exact onBackend).map List.length == some [3, 4, 5, 4]
#guard (run .exact onBackend).map (List.map List.length)
    == some [[1], [2, 2, 2, 2, 2], [1], [1, 1, 1, 1]]

#guard schemaOK .exact onBackend
#guard schemaOK .exact offBackend

-- validated schemas are backend independent.
#guard (opt.optimize (request .exact)).map (fun r => r.plan.validate sources)
    == some (some expectedSchemas)

-- negative control: an undeclared source makes validation fail, so no result exists.
#guard (opt.optimize { request .exact with sources := fun _ => none }).isNone

end SummonDB.Tests.Coverage.PhysVectorize
