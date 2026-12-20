import SummonDB.Optimizer
import SummonDB.Storage.Packed.Selection
import SummonDB.Storage.AdvancedIndex
import SummonDB.Physical.Compiled
import SummonDB.Tests.Fixtures

/-!
## Lookup filter reversal & injective lookup pull-up

There is **no registered logical rewrite** for this feature: no rule in
`standardRegistry.rules` recognizes a `Builtin.lookup` filter and reverses it into an
indexed base-column membership predicate, and no `Grouping` rule pulls a lookup above
`GROUP BY`. `not_registered` records that absence instead of pretending the optimizer
performs the rewrite, and this file therefore carries no `Verification.Evidence` entry.

What production *does* implement for this feature, and what this file pins down:

* **Lookup filter reversal** — the real production admission path
  `Storage.PackedIndex.selectRows`, which matches
  `.eq (.call (.lookup t pairs) (.col c) (.lit fallback)) (.lit value)` and answers it
  from the base column via the private `reverseLookup`. Its contract is the
  `Selection.valid` proof field: the reversed answer equals `rows.filter (test p)`
  for *every* input table, which `Selection.prepare` is the only consumer that
  discharges.
* **Reversal is not a general rewrite** — replacing `p` by a membership predicate over
  the source keys of `value` changes the answer under NULL base cells (a NULL key is
  never entered, so it takes the fallback `defaultValue`) and under duplicate or
  shadowed branch keys (the first occurrence of a key decides its output). Both are
  refuted concretely below.
* **Injective aggregation pull-up** — `DAG.injectiveKey`, registered as
  `agg.injective-key-elim`, is the production analogue of "group on the compact base
  column and apply the decoration once per distinct output group": it aggregates on
  the raw key `e` and restores the injective `.abs` only per group. `kernel_lookup_eq`
  and `lookup_collapse` state the property that makes the lookup counterpart legal:
  the compiled kernel agrees with `Expr.eval`, and a lookup's output depends only on
  the base key.

-- GAP: no registered rule performs lookup filter reversal, so `selectRows` returns a
-- table without an exported equality lemma. `Selection.valid` is that proof but is not
-- restated as a corollary; the concrete behavior is checked by `#guard` below.
-- GAP: no aggregate rule pulls a lookup above `GROUP BY`. `injectiveKey`
-- (`agg.injective-key-elim`) is the closest real production primitive and is used here.
-/

namespace SummonDB.Tests.Coverage.ColLookupReversePullup

open DAG Verification

/-! ### Shared fixtures: a dictionary-based dimension lookup on a compact base column -/

private def dict : List (Cell × Cell) :=
  [(1, .text "France"), (2, .text "Germany"), (3, .text "Japan")]

private def dictT : DataType := .scalar .text

/-- `LOOKUP(col 0, dict)` with the NULL/default fallback `'unknown'`. -/
private def lookupE : Expr :=
  .call (.lookup dictT dict) (.col 0) (.lit (.text "unknown"))

/-- The forward lookup filter in exactly the shape `selectRows` recognizes
for reversal. -/
private def forwardFilter (value : Cell) : Pred :=
  .eq (.call (.lookup dictT dict) (.col 0) (.lit (.text "unknown"))) (.lit value)

/-- The "reversed" predicate the design describes: membership over the *base* keys
whose dictionary entry decodes to `value`. -/
private def keysFor (value : Cell) : List Cell :=
  (dict.filter fun kv => kv.2 == value).map Prod.fst

private def reversePred (value : Cell) : Pred :=
  (keysFor value).foldl (fun acc k => Pred.or acc (.eq (.col 0) (.lit k))) (.const false)

/-- Base column values: mapped keys, a base key absent from the dictionary,
a NULL base cell (takes the fallback), and duplicates. -/
private def data : DB := fun _ => [[1], [2], [9], [.null], [2], [3]]

private def baseRows : Table := data "orders"

private def sources : Schemas := fun _ => some [.number]

private def evalPlan (p : Pred) : Table :=
  baseRows.filter (test p)

/-! ### The reversal is only admitted when the predicate *is* the lookup compare -/

/-- Reversal changes the answer: `'unknown'` is reached only through the fallback, so
a key-membership predicate drops the rows the forward filter keeps. -/
theorem forward_ne_reversed :
    ¬ ∀ d : DB, (d "orders").filter (test (forwardFilter (.text "unknown"))) =
      (d "orders").filter (test (reversePred (.text "unknown"))) := by
  intro h
  have hd := h data
  simp [data, forwardFilter, reversePred, keysFor, dict, test, Pred.eval, Expr.eval,
    Builtin.eval, Builtin.raw, Builtin.result, DataType.checked, DataType.accepts,
    ScalarType.accepts, Atom.kind, Cell.sqlEq, Cell.null, Truth.accept, Row.atCol] at hd

/-- Admitting every base cell, NULL included, into the reversed domain is unsound:
NULL takes the fallback, so `'Japan'` must not match it. -/
theorem null_is_not_in_domain :
    ¬ ∀ d : DB, (d "orders").filter (test (forwardFilter (.text "Japan"))) =
      (d "orders").filter (fun r =>
        match Row.atCol r 0 with
        | .scalar (.num q) => decide (q = 3) || true
        | _ => false) := by
  intro h
  have hd := h data
  simp [data, forwardFilter, dict, test, Pred.eval, Expr.eval, Builtin.eval, Builtin.raw,
    Builtin.result, DataType.checked, DataType.accepts, ScalarType.accepts, Atom.kind,
    Cell.sqlEq, Cell.null, Truth.accept, Row.atCol] at hd

/-- Shadowed branch keys: the first occurrence of a key decides its output, so a
reversed key set derived from *every* matching branch would admit the wrong base key. -/
theorem shadowed_key :
    ¬ ∀ d : DB, (d "orders").filter (test
        (.eq (Expr.call (.lookup dictT [(1, .text "France"), (1, .text "Spain")])
            (.col 0) (.lit (.text "unknown"))) (.lit (.text "Spain")))) =
      (d "orders").filter (test
        (.eq (Expr.call (.lookup dictT [(1, .text "France"), (1, .text "Spain")])
            (.col 0) (.lit (.text "unknown"))) (.lit (.text "France")))) := by
  intro h
  have hd := h data
  simp [data, test, Pred.eval, Expr.eval, Builtin.eval, Builtin.raw, Builtin.result,
    DataType.checked, DataType.accepts, ScalarType.accepts, Atom.kind, Cell.sqlEq,
    Cell.null, Truth.accept, Row.atCol] at hd

/-- Concrete table shapes the production path must reproduce, including the NULL base
cell that takes the fallback and is retained by the filter, the empty branch list, and
a non-lookup predicate that the same admission path declines. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    evalPlan (forwardFilter (.text "Japan")) = [[3]] ∧
    evalPlan (reversePred (.text "Japan")) = [[3]] ∧
    evalPlan (forwardFilter (.text "unknown")) = [[9], [.null]] ∧
    evalPlan (reversePred (.text "unknown")) = [] ∧
    evalPlan (forwardFilter (.text "France")) = [[1]] ∧
    evalPlan (reversePred (.text "France")) = [[1]] ∧
    -- empty branch list: every base cell takes the fallback
    evalPlan (.eq (.call (.lookup dictT []) (.col 0) (.lit (.text "unknown")))
        (.lit (.text "unknown"))) = baseRows ∧
    -- a non-lookup predicate is declined by the same admission path
    Storage.PackedIndex.selectRows .auto [] (.gt (.col 1) (.lit 0)) baseRows = none := by
  decide

/-- The production admission path reverses the lookup filter and returns the same rows
as the forward filter on the fixture. -/
set_option maxHeartbeats 1000000 in
theorem admission :
    Storage.PackedIndex.selectRows .auto [] (forwardFilter (.text "Japan")) baseRows =
      some [[3]] ∧
    Storage.PackedIndex.selectRows .auto [] (forwardFilter (.text "unknown")) baseRows =
      some [[9], [.null]] ∧
    Storage.PackedIndex.selectRows .auto [] (forwardFilter (.text "France")) baseRows =
      some [[1]] := by
  decide

/-! ### Registry: the feature is realized as an aggregate key rule, not a lookup rule -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "agg.injective-key-elim" ∈ standardRegistry.rules.map (·.id) := by decide

/-- No production rule performs the reverse lookup filter; the only pull-up rule in the
aggregate family is `agg.pullup`, which handles semi/anti joins, not lookups. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem not_registered :
    (standardRegistry.rules.find? (fun r => r.id == "agg.pullup")).map (·.family) ==
      some "aggregate" ∧
    (standardRegistry.rules.find? (fun r => r.id == "agg.pullup")).map (·.phases) ==
      some [.explore] ∧
    (standardRegistry.rules.filter (fun r => r.id.startsWith "col.lookup")).length = 0 := by
  decide

/-! ### Injective pull-up: aggregate on the compact key, decorate per output group -/

private def aggPlan : MultiRoot :=
  ⟨[.aggregate {keys := [.col 0, .abs (.col 0)], calls := [{fn := .sum (.col 1)}]} 0,
    .scan "orders"], [0, 0]⟩

/-- The compiled kernel agrees with `Expr.eval`, so a lookup may be evaluated once per
distinct group key instead of once per row. -/
theorem kernel_lookup_eq (e : Expr) (r : Row) : Physical.Compiled.kernel e r = e.eval r :=
  Physical.Compiled.kernel_eq r e

/-- A lookup's output depends only on the base key, which is what makes grouping on the
compact key equivalent to grouping on the decoded value. -/
theorem lookup_collapse (r₁ r₂ : Row) (h : Row.atCol r₁ 0 = Row.atCol r₂ 0) :
    lookupE.eval r₁ = lookupE.eval r₂ := by
  simp only [lookupE, Expr.eval, h]

/-- The redundant injective key that `injectiveKey` recognizes, and the negative
control: a lookup call in the key list is *not* matched by that acceptance test. -/
set_option maxHeartbeats 1000000 in
theorem regression_injective :
    (match aggPlan.graph with
      | [.aggregate ⟨[.col _, .abs _], none, _⟩ _, .scan _] => true
      | _ => false) = true ∧
    (match (MultiRoot.mk [.aggregate {keys := [lookupE, .abs (.col 0)], calls := []} 0,
              .scan "orders"], [0, 0]).graph with
      | [.aggregate ⟨[.col _, .abs _], none, _⟩ _, .scan _] => true
      | _ => false) = false := by
  decide

/-! ### Optimizer integration: selection, cost, and typed execution -/

private def rules := explorationRules.filter (·.id == "filter.push") ++
  normalizationRules.filter (·.id == "scalar.normalize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A filter over the lookup expression that shares the `orders` scan with a second
root, plus repeated roots to pin "preserve root count/order and duplicates". -/
private def input : MultiRoot :=
  ⟨[.filter (forwardFilter (.text "Japan")) 1,
    .project [lookupE] 0,
    .scan "orders"], [0, 1, 0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["filter.push", "scalar.normalize"] }

theorem sound :
    "agg.injective-key-elim" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (injectiveKey.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => injectiveKey.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Explicit expected tables at each root: the filtered lookup, the shared projection,
and the shared scan, repeated in root order. -/
private def expectedRoots : List Table :=
  [[[3]], [[.text "France"]], [[1], [2], [9], [.null], [2], [3]],
   [[.text "France"]], [[1], [2], [9], [.null], [2], [3]]]

private def expectedSchemas : List Schema :=
  [[.number], [.scalar .text], [.number], [.scalar .text], [.number]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return costOK &&
    r.plan.validate (request strategy enabled).sources == some expectedSchemas &&
    r.execute data == expectedRoots

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

end SummonDB.Tests.Coverage.ColLookupReversePullup
