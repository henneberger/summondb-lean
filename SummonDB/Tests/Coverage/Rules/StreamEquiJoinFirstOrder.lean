import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Inner join reassociation for a stream query

The registry has no dedicated equi-join-first heuristic. This fixture covers the
available `order.bushy` expansion. It joins the second product with the smaller
pfp input first and applies both predicates at the outer join.
-/

namespace SummonDB.Tests.Coverage.StreamEquiJoinFirstOrder
open DAG Verification

/-- Production rule used by this contract: certified inner-join associativity. -/
private def rules := joinOrderCandidateRules.filter (·.id == "order.bushy")

private def opt : Optimizer :=
  { stats := { rows := fun name => if name == "pfp" then 2 else 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The projection certifies width one for both uses of the product scan. -/
private def keyEq : Pred := .eq (.col 0) (.col 2)

private def input : MultiRoot :=
  ⟨[.join .inner keyEq 0 3,
    .join .inner (.neg (.eq (.col 0) (.col 1))) 0 0,
    .project [.col 0] 0, .scan "product", .scan "pfp"], [0, 3, 4, 0]⟩

private def expectedReplacement : Replacement :=
  ⟨[.join .inner (.and (.neg (.eq (.col 0) (.col 1))) keyEq) 2 0,
    .join .inner (.const true) 1 3], 0⟩

/-- Data with duplicate, NULL and non-matching rows on both sides. -/
private def data : DB := fun name =>
  if name == "product" then [[1], [2], [2], [.null], [4]]
  else [[1], [5], [.null], [4], [4]]

/-- Independent expected output for both plans: row layout `(product, product, pfp)`. -/
private def expectedInner : Table :=
  [[1, 2, 1], [1, 2, 1], [1, 4, 1],
   [4, 1, 4], [4, 1, 4], [4, 2, 4], [4, 2, 4], [4, 2, 4], [4, 2, 4]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["order.bushy"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The rule is really registered in the production registry. -/
theorem registered : "order.bushy" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Production soundness of certified inner-join associativity for every database. -/
theorem association_sound (db : DB) :
    (innerAssocPass.run input).eval db = input.eval db :=
  innerAssocPass.preserves db input

/-- End-to-end contract: the registered rule keeps schemas, exact results, and output
    conformance through `Optimizer.optimize` and `execute_typed`. -/
theorem sound :
    "order.bushy" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (innerAssocPass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => innerAssocPass.preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-- Independent explicit regression: the production expansion on the nested join produces
    exactly the reassociated replacement, with the `<>` conjunct pushed out and the
    `B ⋈ C` subtree isolated. Asserted against the independently computed expected table. -/
theorem regression :
    let r := innerAssocExpansion.apply input.graph.tail (.join .inner keyEq 0 3)
    r.nodes = expectedReplacement.nodes ∧
    input.validate sources = some [[.number, .number, .number],
        [.number], [.number], [.number, .number, .number]] ∧
    (innerAssocPass.run input).validate sources = some [[.number, .number, .number],
        [.number], [.number], [.number, .number, .number]] ∧
    (innerAssocPass.run input).eval data = [expectedInner, data "product",
      data "pfp", expectedInner] ∧
    (innerAssocPass.run input).graph ≠ input.graph := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

private def check (strategy : Strategy) (enabled reassociated : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective input
  let rows := r.execute data
  let target := if reassociated then MultiRoot.step innerAssocPass input else input
  return r.plan == target && r.cost < base &&
    rows == [expectedInner, data "product", data "pfp", expectedInner] &&
    r.plan.eval data == input.eval data &&
    r.plan.validate sources == some [[.number, .number, .number],
        [.number], [.number], [.number, .number, .number]] &&
    rows.length == r.input.schemas.length &&
    (rows.zip r.input.schemas).all fun (table, schema) => table.all schema.accepts

-- Physical planning can improve the input even when the logical rule is
-- disabled. Width one drops the reassociation before physical planning.
#guard check .exact true true
#guard check (.bounded 1) true false
#guard check (.bounded 2) true true
#guard check (.hep 1) true true
#guard check .exact false false

-- Named near misses exercised directly against the production expansion.

/-- A near miss: the inner side of the join is a `semi` join, so no inner-join
    associativity applies and the node is kept verbatim (no reordering). -/
private def semiInner : MultiRoot :=
  ⟨[.join .inner keyEq 0 2,
    .join .semi (.neg (.eq (.col 0) (.col 1))) 0 0,
    .scan "product",
    .scan "pfp"], [0, 2, 3, 0]⟩

/-- A near miss: the left input of the nested join is not a join at all. -/
private def noNested : MultiRoot :=
  ⟨[.join .inner keyEq 0 1, .scan "product", .scan "pfp"], [0, 1, 2, 0]⟩

/-- A direct guard witness: reaches `col 3`, still within the certified concatenated
    width `4` but past the `2` columns certified for the inner subtree. -/
private def widePred : Pred := .and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 3))

-- Only exactly the inner-join-over-inner-join shape is rewritten; both near misses keep
-- their node unchanged, and a non-inner / non-join node is never rewritten.
#guard (innerAssocExpansion.apply semiInner.graph.tail (.join .inner keyEq 0 2)).nodes ==
    [.join .inner keyEq 0 2]
#guard (innerAssocExpansion.apply noNested.graph.tail (.join .inner keyEq 0 1)).nodes ==
    [.join .inner keyEq 0 1]
#guard (innerAssocExpansion.apply input.graph.tail (.join .semi keyEq 0 2)).nodes ==
    [.join .semi keyEq 0 2]
#guard (innerAssocExpansion.apply input.graph.tail (.filter keyEq 0)).nodes ==
    [.filter keyEq 0]

-- The `predColsBelow (wl + wm)` guard is a genuine boundary: satisfied at the certified
-- concatenated width `4`, violated two columns in (`2`).
#guard predColsBelow 4 widePred = true
#guard predColsBelow 2 widePred = false

-- Empty data and NULL-only data: associativity must stay exact in degenerate cases.
#guard (innerAssocPass.run input).eval (fun _ => []) = input.eval (fun _ => [])
#guard (innerAssocPass.run input).eval (fun _ => [[.null]]) = input.eval (fun _ => [[.null]])
#guard input.eval (fun _ => [[.null]]) = [[], [[.null]], [[.null]], []]

-- The reordering is not a no-op: `innerAssocPass` actually rewrites the graph.
#guard (innerAssocPass.run input).graph != input.graph

def evidence : Evidence :=
  ⟨"stream.equi-join-first-order", ``innerAssocExpansion, ``sound, ``Optimizer.optimize,
   ``regression,
   "Certified inner-join associativity moves the smaller input into the first join over shared product/pfp scans with duplicate, NULL and non-matching rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamEquiJoinFirstOrder
