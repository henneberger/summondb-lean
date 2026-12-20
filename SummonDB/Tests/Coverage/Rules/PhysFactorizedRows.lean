import SummonDB.Storage.Factors
import SummonDB.Tests.Integration.Harness

/-!
## `phys.factorized-rows` — factorized join output, flattened on demand

No catalog rule carries the id `phys.factorized-rows`: nothing in `standardRegistry.rules`
is about factorized output, and no DAG operator materializes a grouped representation.
The production primitive covering this topic is the storage-side factorized inner join of
`SummonDB.Storage.Factors`:

* `BatchRollup.build` factors the *build* side of a join into a keyed map from the shared
  key columns to that key's child rows, so a shared binding keeps one child list instead of
  one row per (parent, child) pair;
* `BatchRollup.bind` attaches to a demand row only the child list of that row's key, i.e.
  a `Binding` is exactly "one shared binding holding a group";
* `Binding.expand` is the *flatten-on-demand* step, certified equal to probing the build
  side (`BatchRollup.expand_eq`), hence `BatchRollup.offer` reproduces `joinRows .inner`
  bit for bit; the semi-join path reuses the same groups through `Binding.existsRow`
  without expanding them.

The contract below pins that down on concrete data: exact child groups per key, the
flattened table equals the explicit nested-loop join, duplicate demand rows and duplicate
children keep their multiplicities, NULL keys never join, a missing key expands to the
empty group, and `offer` refuses non-equi, multi-arm and mismatched right inputs.
-/

namespace SummonDB.Tests.Coverage.PhysFactorizedRows

open DAG SummonDB.Storage SummonDB.Physical

-- GAP: `phys.factorized-rows` is not a registered rule id, so no planner rewrite and no
-- `Evidence` entry are claimed here; the audited scope is the real storage factorized
-- inner-join primitive (factor in `BatchRollup.build`, flatten in `Binding.expand`).

/-! ### Concrete factorized input -/

private def keyPred : Pred := .eq (.col 0) (.col 2)

/-- Demand rows for a shared parent binding: two distinct keys, a duplicate demand row,
and a key whose children are NULL-keyed only. -/
private def parents : Table := [[1, 10], [2, 20], [.null, 30], [3, 40], [2, 20]]

/-- Build side: duplicate children under key 1, NULL-keyed rows, and a key absent from
all demand rows. -/
private def children : Table :=
  [[5, 1], [6, 1], [5, 1], [5, 2], [.null, 1], [7, 9]]

private def spec : EquiJoinSpec := extractEquiSpec 2 keyPred

private def rollup : BatchRollup := BatchRollup.build [1] children

private def binding (row : Row) : Binding := rollup.bind spec row

private def flattened : Table := parents.flatMap (fun a => (binding a).expand spec.residual)

/-- Explicit expected output, written out by hand: one row per matching pair, order and
duplicates as produced by the nested-loop inner join. -/
private def expected : Table :=
  [[1, 10, 5, 1], [1, 10, 6, 1], [1, 10, 5, 1],
   [2, 20, 5, 2],
   [3, 40, 7, 9],
   [2, 20, 5, 2]]

/-! ### Certified production lemmas quoted by the contract -/

theorem flatten_is_index_probe (a : Row) :
    (binding a).expand spec.residual =
      (EquiIndex.build rollup.cols rollup.source).index.probeRow
        (extractKey? spec.leftCols) spec.residual a :=
  rollup.expand_eq spec a

theorem exists_is_index_probe (a : Row) :
    (binding a).existsRow spec.residual =
      (EquiIndex.build rollup.cols rollup.source).index.probeSemiRow
        (extractKey? spec.leftCols) spec.residual a :=
  rollup.exists_eq spec a

/-! ### The contract: groups, flattening, preservation of multiplicity and NULLs -/

theorem factorized_contract :
    -- one child list per key, kept in encounter order with duplicates retained
    (rollup.children.getD [Cell.num 1] #[]).toList = [[5, 1], [6, 1], [5, 1]] ∧
    (rollup.children.getD [Cell.num 2] #[]).toList = [[5, 2]] ∧
    (rollup.children.getD [Cell.num 9] #[]).toList = [[7, 9]] ∧
    -- a key with no matching child expands to the empty group
    (rollup.children.getD [Cell.num 77] #[]).toList = [] ∧
    -- no key group ever contains a NULL-keyed child
    (rollup.children.getD [Cell.num 1] #[]).toList = [[5, 1], [6, 1], [5, 1]] ∧
    -- binding attaches exactly the group of the demand row's key
    (binding [1, 10]).children.toList = [[5, 1], [6, 1], [5, 1]] ∧
    (binding [2, 20]).children.toList = [[5, 2]] ∧
    (binding [.null, 30]).children.toList = [] ∧
    -- flattening on demand is the nested-loop inner join, duplicates included
    flattened = expected ∧
    joinRows .inner keyPred parents children = expected ∧
    -- a NULL key never joins, a missing key yields no row
    (binding [.null, 30]).expand spec.residual = [] ∧
    (binding [4, 50]).expand spec.residual = [] ∧
    -- 5 demand rows do not become 5 x 4 joined pairs: only the matching pairs appear
    flattened.length = 6 ∧
    -- semi consumption uses the same groups without expanding them
    (binding [1, 10]).existsRow spec.residual = true ∧
    (binding [3, 40]).existsRow spec.residual = false := by
  decide

/-! ### `BatchRollup.offer` is the certified factorized execution, and it refuses the rest -/

theorem offer_contract :
    (rollup.offer .inner keyPred parents children).map (·.val) = some expected ∧
    -- the certified output is definitionally the factorized flattening
    (rollup.offer .inner keyPred parents children).map (·.val) = some flattened ∧
    -- semi join: groups probed for existence, demand order and duplicates kept
    (rollup.offer .semi keyPred parents children).map (·.val) = some [[1, 10], [2, 20], [2, 20]] ∧
    -- the witness matches the observed join for these tables
    (rollup.offer .inner keyPred parents children).isSome = true ∧
    -- the witness value is the plain nested-loop join of the same inputs
    (∀ (o : {out : Table // out = joinRows .inner keyPred parents children}),
      rollup.offer .inner keyPred parents children = some o →
        o.val = joinRows .inner keyPred parents children) := by
  refine ⟨by decide, rfl, by decide, by decide, ?_⟩
  intro o ho
  exact o.property

theorem offer_refuses :
    -- a non-equi predicate has no key columns to factor on
    (rollup.offer .inner (.gt (.col 0) (.lit 1)) parents children).isNone ∧
    -- a keyed join on the wrong build columns is refused
    ((BatchRollup.build [0] children).offer .inner keyPred parents children).isNone ∧
    -- the factorized build side must be the same table that is joined
    (rollup.offer .inner keyPred parents (children ++ [[8, 2]])).isNone ∧
    -- the outer width must be the width the equi spec was extracted at
    (rollup.offer .inner keyPred [[1]] children).isNone ∧
    -- outer joins are not served by the factorized inner path
    (rollup.offer (.left 2) keyPred parents children).isNone ∧
    (rollup.offer .anti keyPred parents children).isNone := by
  decide

/-! ### `#guard` exercises of the real optimizer and the storage primitive -/

private def plan : MultiRoot := ⟨[.join .inner keyPred 0 1, .scan "l", .scan "r"], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name => if name == "l" then parents else children

private def opt : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}

/-- The optimized plan on the default nested-loop policy executes exactly the explicit
expected output, with `BatchRollup` flattening and the index probe agreeing. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let req : OptimizationRequest := {plan, sources, strategy}
  let some r := opt.optimize req | return false
  let rows := r.execute data
  return rows == [expected, children, expected] &&
    plan.eval data == [expected, children, expected] &&
    (rollup.offer .inner keyPred parents children).map (·.val) == some expected &&
    r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]]

#guard factorized_contract
#guard offer_refuses
#guard flattened == expected
#guard joinRows .inner keyPred parents children == expected
#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- Independent explicit join, not derived from the factorized path. -/
#guard parents.flatMap (fun a =>
    (children.filter fun b => test keyPred (a ++ b)).map (fun b => a ++ b)) == expected

/-- Factorized the other way round: the demand side is the CHILD table and the grouped
build side its parent, so the same groups serve a different join order. -/
#guard Id.run do
  let swapped : BatchRollup := BatchRollup.build [0] parents
  let s := extractEquiSpec 2 (.eq (.col 0) (.col 2))
  let out := children.flatMap fun a => (swapped.bind s a).expand s.residual
  return out == [[5, 1, 1, 10], [6, 1, 1, 10], [5, 1, 1, 10], [5, 2, 2, 20], [7, 9]] &&
    out == joinRows .inner (.eq (.col 0) (.col 2)) children parents

/-- Empty data on either side: no groups are built and nothing is flattened. -/
#guard Id.run do
  let empty : BatchRollup := BatchRollup.build [1] []
  let none1 := (empty.offer .inner keyPred parents []).map (·.val)
  let none2 := (BatchRollup.build [1] children).offer .inner keyPred [] children
  let flat := parents.flatMap fun a => (empty.bind spec a).expand spec.residual
  return none1 == some [] && flat == [] && none2.isSome &&
    none2.map (·.val) == some [] && joinRows .inner keyPred parents [] == []

/-- A rollup built from a different build side does not serve the join (no silent
empty result), while the certified one does. -/
#guard Id.run do
  let stale : BatchRollup := BatchRollup.build [1] [[5, 1]]
  return (stale.offer .inner keyPred parents children).isNone &&
    (rollup.offer .inner keyPred parents children).isSome

/-- A wrong key entirely: neither the group content nor the flattened table can match. -/
#guard Id.run do
  let wrongKey : BatchRollup := BatchRollup.build [0] children
  let wrongFlat := parents.flatMap fun a =>
    (wrongKey.bind (extractEquiSpec 2 (.eq (.col 0) (.col 2))) a).expand (.const true)
  return (wrongKey.offer .inner keyPred parents children).isNone &&
    wrongFlat != expected &&
    joinRows .inner (.const true) parents children != expected

end SummonDB.Tests.Coverage.PhysFactorizedRows
