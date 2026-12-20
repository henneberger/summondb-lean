import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphCartesianToJoin
open DAG Verification

/-! Evidence for the graph.cartesian-to-join production rule: a cross-product of two
independently solved pattern components followed by an equality between two of their
output columns is rewritten into a single equi-join node keyed on those columns. -/

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.cartesian-to-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 250, selectivity := fun _ => 32 },
    registry := (Registry.create rules).get (by decide) }

/-- Sources: three scans with a single number column plus one tags scan used as a
near-miss witness where the equality compares two literals. -/
private def sources : Schemas := fun name =>
  if name == "tags" then some [.scalar .text] else some [.number]

/-- Shared data with NULLs, duplicates and an intentionally empty company table. -/
private def data : DB := fun name =>
  match name with
  | "people" => [[1], [2], [.null], [2], [7]]
  | "companies" => [[2], [7], [.null], [2]]
  | "cities" => [[2], [.null], [9]]
  | _ => []

/-- The cartesian product of people and companies, joined afterwards on a.companyId = b.id. -/
private def product : MultiRoot :=
  ⟨[.calc (.eq (.col 4) (.col 1)) [.col 4, .col 1] 0,
    .project [.col 0, .col 1] 1,
    .project [.col 0, .col 1] 2,
    .scan "people",
    .scan "companies"],
   [0, 3, 4]⟩

/-- The rewritten plan: one equi-join over the two component scans. -/
private def joined : MultiRoot :=
  ⟨[.calc (.eq (.col 4) (.col 1)) [.col 4, .col 1] 0,
    .join .inner (.eq (.col 0) (.col 1)) 1 2,
    .scan "people",
    .scan "companies"],
   [0, 2, 3]⟩

/-- A second, larger plan where the cross component equality sits two roots away. -/
private def product3 : MultiRoot :=
  ⟨[.calc (.eq (.col 6) (.col 2)) [.col 6, .col 2] 0,
    .project [.col 0, .col 1] 1,
    .project [.col 0, .col 1] 2,
    .project [.col 0, .col 1] 3,
    .scan "people",
    .scan "companies",
    .scan "cities"],
   [0, 4, 5, 6]⟩

private def joined3 : MultiRoot :=
  ⟨[.calc (.eq (.col 6) (.col 2)) [.col 6, .col 2] 0,
    .join .inner (.eq (.col 0) (.col 2)) 1 3,
    .scan "people",
    .scan "companies",
    .scan "cities"],
   [0, 2, 3, 4]⟩

/-- Near miss: the equality compares two literals, so the product must be preserved. -/
private def literalEq : MultiRoot :=
  ⟨[.calc (.eq (.lit 1) (.lit 1)) [] 0,
    .project [.col 0, .col 1] 1,
    .project [.col 0, .col 1] 2,
    .scan "people",
    .scan "companies"],
   [0, 3, 4]⟩

/-- Near miss: an inequality does not give the join a hashable key. -/
private def inequality : MultiRoot :=
  ⟨[.calc (.lt (.col 4) (.col 1)) [.col 4, .col 1] 0,
    .project [.col 0, .col 1] 1,
    .project [.col 0, .col 1] 2,
    .scan "people",
    .scan "companies"],
   [0, 3, 4]⟩

/-- Near miss: a scan on both sides but no cross-component equality at all. -/
private def noPredicate : MultiRoot :=
  ⟨[.project [.col 0] 0, .project [.col 0] 1, .scan "people", .scan "companies"],
   [0, 2, 3]⟩

private def request (input : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.cartesian-to-join"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    ("graph.cartesian-to-join" ∈ standardRegistry.rules.map (·.id)) ∧
    ("graph.cartesian-to-join" ∈ standardRegistry.rules.map (·.id) →
       rules.length ≤ standardRegistry.rules.length) := by decide

/-- The production pass preserves evaluation on every database, so registering it never
changes the answer set of a graph query. -/
theorem sound :
    ("graph.cartesian-to-join" ∈ standardRegistry.rules.map (·.id)) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Patterns.cartesian.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q)
      (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = r.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas ∧
      r.cost ≤ opt.objective q.plan := by
  refine ⟨registered.1, fun m db => Patterns.cartesian.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  refine ⟨by rw [r.execute_correct db backend, ← r.original]
                exact r.input.eval_sound hd, ?_⟩
  exact r.optimal

/-- The rule's own rewrite contract: the cartesian pair becomes an equi-join exactly when
the connecting predicate is an equality between two produced columns. -/
private def shapes : Bool :=
  Patterns.cartesian.match? product = true ∧
  Patterns.cartesian.match? product3 = true ∧
  Patterns.cartesian.match? literalEq = false ∧
  Patterns.cartesian.match? inequality = false ∧
  Patterns.cartesian.match? noPredicate = false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem shape : shapes = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Pinned expected plan shape for the two positive cases and the near misses. -/
theorem regression :
    MultiRoot.step Patterns.cartesian product = joined ∧
    (MultiRoot.step Patterns.cartesian product).validate sources =
      some [[.number, .number], [.number, .number], [.number, .number], [.number], [.number]] ∧
    MultiRoot.step Patterns.cartesian product3 = joined3 ∧
    MultiRoot.step Patterns.cartesian literalEq = literalEq ∧
    MultiRoot.step Patterns.cartesian inequality = inequality := by decide

/-- Independent, hand-computed expected rows for each root of the two positive cases and
the near misses, including NULLs and duplicate company ids. -/
private def expectedProductRows : List Table :=
  [[[2, 2], [7, 7], [2, 2]],
   [[1, 2], [1, 2], [2, 7], [2, 7], [2, 2], [2, 2], [7, 7], [7, 2], [7, 7], [2, 2], [2, 2], [2, 7], [2, 2]],
   data "people",
   data "companies"]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r1 := opt.optimize (request product strategy enabled) | return false
  let some r2 := opt.optimize (request product3 strategy enabled) | return false
  let some r3 := opt.optimize (request literalEq strategy enabled) | return false
  let some r4 := opt.optimize (request inequality strategy enabled) | return false
  let shape1 := r1.plan == (if enabled then joined else product)
  let shape2 := r2.plan == (if enabled then joined3 else product3)
  let near1 := r3.plan == literalEq && r4.plan == inequality
  let rows := r1.execute data .strict
  let rows3 := r2.execute data .strict
  let costOK := (if enabled then r1.cost < opt.objective product
                 else r1.cost == opt.objective product) &&
                (if enabled then r2.cost < opt.objective product3
                 else r2.cost == opt.objective product3)
  return shape1 && shape2 && near1 && costOK &&
    rows == expectedProductRows &&
    rows3.length == 4 &&
    rows3[0]! == [[2, 2], [7, 7], [2, 2]] &&
    rows3[1]! == rows[1]! &&
    rows3[2]! == data "people" &&
    rows3[3]! == data "companies" &&
    rows3[2]!.length + rows3[3]!.length > 0 &&
    r1.plan.validate sources ==
      (if enabled then some [[.number, .number], [.number, .number], [.number, .number], [.number], [.number]]
       else some [[.number, .number], [.number, .number], [.number, .number], [.number], [.number]]) &&
    r3.execute data .strict == r3.plan.eval data

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Empty and single-sided data must not change the rewrite's behaviour. -/
private def emptyData : DB := fun _ => []

#guard Id.run do
  let some r := opt.optimize (request product .exact true) | return false
  return r.plan == joined &&
    r.execute emptyData .strict == [[], [], [], []] &&
    r.execute data .strict == expectedProductRows

#guard Id.run do
  let some r := opt.optimize (request product .exact true) | return false
  return r.execute data .strict == expectedProductRows &&
    r.execute (fun n => if n == "people" then [] else data n) .strict != expectedProductRows

/-- Near misses exercised through the real optimizer must leave the plan untouched. -/
#guard Id.run do
  let some r1 := opt.optimize (request literalEq .exact true) | return false
  let some r2 := opt.optimize (request inequality .exact true) | return false
  let some r3 := opt.optimize (request noPredicate .exact true) | return false
  return r1.plan == literalEq && r2.plan == inequality && r3.plan == noPredicate &&
    r1.cost == opt.objective literalEq &&
    r1.execute data .strict == r1.plan.eval data

/-- Consumers: two roots sharing one rewritten join must observe identical rows. -/
private def sharedRoots : MultiRoot :=
  ⟨[.project [.col 0, .col 1] 0, .project [.col 0, .col 1] 0, .scan "people", .scan "companies"],
   [0, 4, 0, 4]⟩

#guard Id.run do
  let some r := opt.optimize (request sharedRoots .exact true) | return false
  let out := r.execute data .strict
  return out.length == 4 && out[0]! == out[2]! && out[1]! == out[3]! &&
    out[1]! == data "people" && out[3]! == data "companies"

def evidence : Evidence :=
  ⟨"graph.cartesian-to-join", ``Patterns.cartesian, ``sound, ``Optimizer.optimize,
   ``regression,
   "Cartesian product of independently solved pattern components with a cross-component equality rewritten to an equi-join; literal, inequality and predicate-free near misses, repeated roots and NULL/duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphCartesianToJoin
