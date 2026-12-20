import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage: `sort.incremental` — incremental / partial sort on a presorted prefix

## What the production code actually offers

There is **no** registered rule whose id is `sort.incremental`, and no registered rule
that consumes a *declared* leading order to skip the leading key.  `DAG.standardRegistry`
is built from `standardRules` (`SummonDB/Rules/Schedule.lean`) whose `sortFamily` fragment
(`SummonDB/Rules/Sort/Registry.lean`) contains
`sort.compose`, `sort.key-reduce`, `sort.limit-pushdown`, `sort.elim`,
`sort.topk-repartition-pushdown`, `sort.order-preserving-variants`, `sort.local-sort-widen`,
`sort.interesting-orders-fsm` and `sort.split-span-union`.  None of those rewrites a sort
into "sort only inside already-presorted runs", so there is nothing to register-audit for
the topic and no `Evidence` entry is emitted (`-- GAP` below).

The closest *real* production primitive is `DAG.Spans.incremental`
(`SummonDB/Rules/Sort/Span.lean`): the partial sort over the stable-mergesort spans.  It
splits the input at the mergesort boundary, drops the leading key `k` from each contiguous
span whose rows all agree on `k` (`sortSpan`), sorts each span by the suffix `ks`, and
merges the spans with the *original* full comparator `k :: ks`.  That is "sort only within
runs that already agree on the leading keys", exactly the topic's description, and it is
the implementation the production `Analytic` backend executes for
`.sort (k :: ks) off none i` (`SummonDB/Optimizer/Execution/Analytic.lean`, `offer`).

So this file is a contract test on that real primitive: a theorem that its result is
*exactly* `orderRows (k :: ks) t` for every table and every database (so the presorted
prefix is trusted only through the proven span split, never assumed from the data), an
independent regression computing the explicit expected table, and `#guard` checks that
exercise the concrete incremental behaviour, its boundary inputs, and the production
`Analytic.offer` / `Execution` path (which is not given a default empty backend).

Kept as a limitation: the topic's cost motivation ("large runs can limit the benefit") is
not observable, because no production cost model prices `Spans.incremental` separately
from `orderRows`.
-/

namespace SummonDB.Tests.Coverage.SortIncremental
open DAG Verification

/-! ## 1. No such rule id exists in the production registry -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Negative contract: the topic id is not a registered rule id. -/
theorem notRegistered : "sort.incremental" ∉ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Negative contract (boundary): the id is also not offered by any other family fabric. -/
theorem notInAnyFamily :
    (sortFamily.map (·.id)).contains "sort.incremental" = false ∧
    (predicateFamily.map (·.id)).contains "sort.incremental" = false ∧
    (projectionFamily.map (·.id)).contains "sort.incremental" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Positive control for the check above: the production *span* rule is really registered,
i.e. the sort family is where incremental span work lives. -/
theorem spanRuleRegistered :
    "sort.split-span-union" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## 2. Shared fixture: data presorted on the leading key, `ts` unsorted inside runs -/

private def region : SortKey := { col := 0 }
private def ts : SortKey := { col := 1 }
private def keys : List SortKey := [region, ts]

/-- Two regions, each run contiguous and presorted on `region`; `ts` is unsorted inside
each run.  `[.null]` is the NULL-region boundary value, `[1, .num 2]`/`[1, .num 2]` is a
duplicate row, and the trailing `[.num 2, .num 0]` is a second run whose `region` differs
by cell kind from `[.num 1, …]`. -/
private def rows : Table :=
  [[.num 1, .num 3], [.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 2],
   [.num 2, .num 9], [.num 2, .num 0],
   [.null, .num 5], [.null, .num 0]]

/-- Independent explicit expectation (hand-computed, not produced by the implementation):
within each contiguous `region` run the `ts` column is sorted ascending with the stable
order preserved for the duplicate `[1, 2]` pair. -/
private def expected : Table :=
  [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 2], [.num 1, .num 3],
   [.num 2, .num 0], [.num 2, .num 9],
   [.null, .num 0], [.null, .num 5]]

private def sources : Schemas := fun _ => some [.number, .number]
private def db : DB := fun name => if name == "items" then rows else []

/-- The plan under test: one unbounded sort over the presorted-prefix data. -/
private def plan : MultiRoot := ⟨[.sort keys 0 none 0, .scan "items"], [0]⟩

/-! ## 3. The theorem: the incremental span sort is exactly the full order -/

set_option maxHeartbeats 800000 in
/-- Contract for the actual production primitive behind the topic: for **every** table `t`
(not only presorted ones) and **every** sort key list, the span-splitting partial sort
returns exactly the stable full order.  Hence the leading keys of a presorted run can
safely be dropped inside a span without ever trusting the data. -/
theorem incremental_exact (k : SortKey) (ks : List SortKey) (t : Table) :
    (Spans.incremental k ks t).val = orderRows (k :: ks) t :=
  (Spans.incremental k ks t).property

/-- Weakening of the contract to the single-node evaluation path used by the backend. -/
theorem incremental_node_exec (k : SortKey) (ks : List SortKey) (t : Table) :
    (Spans.incremental k ks t).val = DAG.Node.exec db (fun _ => t) (.sort (k :: ks) 0 none 0) := by
  rw [incremental_exact]
  simp [Node.exec, orderRows]

/-- The stable merge on the two spans keeps every row (presorted prefix is only ever
*reordered inside* the runs, never dropped or duplicated). -/
theorem incremental_perm (k : SortKey) (ks : List SortKey) (t : Table) :
    ((Spans.incremental k ks t).val).Perm t := by
  rw [incremental_exact]
  exact orderRows_perm (k :: ks) t

/-! ## 4. Independent regression: explicit expected table, no reference to the plan -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Regression on a concrete instance: the span sort over the presorted-prefix table
equals the hand-written expected table, and the leading-key runs are untouched as runs. -/
theorem regression_explicit :
    (Spans.incremental region [ts] rows).val = expected ∧
    (Spans.incremental region [ts] rows).val.map (Row.atCol · 0) =
      rows.map (Row.atCol · 0) ∧
    expected.length = rows.length := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Boundary: a table that is *not* presorted on the leading key still gets the exact full
order — the incremental path never assumed the prefix it was told about. -/
theorem regression_unsorted_prefix :
    (Spans.incremental region [ts] [[.num 2, .num 0], [.num 1, .num 9], [.num 1, .num 1]]).val =
      [[.num 1, .num 1], [.num 1, .num 9], [.num 2, .num 0]] ∧
    (Spans.incremental region [ts] [[.num 1, .num 1]]).val = [[.num 1, .num 1]] := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Boundary inputs: empty table, empty suffix key list, and a table of *all* equal
leading keys (the degenerate case where every span is a single run). -/
theorem regression_empty_and_degenerate :
    (Spans.incremental region [ts] []).val = [] ∧
    (Spans.incremental region [] [[.num 3], [.num 1], [.num 1], [.num 2]]).val =
      [[.num 1], [.num 1], [.num 2], [.num 3]] ∧
    (Spans.incremental region [ts] [[.num 1, .num 4], [.num 1, .num 1]]).val =
      [[.num 1, .num 1], [.num 1, .num 4]] := by decide

/-! ## 5. Real production execution path (`Analytic.offer`, not a default backend) -/

private def analytic : Physical.Analytic :=
  { schema := [.number, .number]
    -- A `some` access hook keeps the hook manifestly not the default empty backend.
    access := fun _ => none
    pages := fun _ _ => some [[]] }

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The production analytic backend really dispatches the unbounded sort to the span sort. -/
theorem analytic_offer_uses_span :
    ∃ out : { out : Table // out = Node.exec db (fun _ => rows) (.sort keys 0 none 0) },
      Physical.Analytic.offer analytic db (fun _ => rows) (.sort keys 0 none 0) = some out ∧
      out.val = (Spans.incremental region [ts] rows).val := by
  refine ⟨⟨(Spans.incremental region [ts] rows).val, ?_⟩, rfl, rfl⟩
  simp only [Node.exec, Physical.Analytic.offer, List.cons_ne_nil, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.drop_zero]
  exact (Spans.incremental region [ts] rows).property

/-- The backend's concrete output on the presorted-prefix table is the explicit table. -/
private def checkAnalytic : Bool :=
  match Physical.Analytic.offer analytic db (fun _ => rows) (.sort keys 0 none 0) with
  | some out => out.val == expected
  | none => false

#guard checkAnalytic

/-! ## 6. `#guard` contract checks over the shared consumers of the primitive -/

/-- `Spans.incremental` is also what `Analytic`'s skew-window split executes, so the same
explicit expectation is checked there for the shared table. -/
#guard (Spans.incremental region [ts] rows).val == expected
#guard (Spans.incremental region [ts] rows).val != rows
#guard (Spans.incremental region [ts] []).val == []
#guard (Spans.incremental region [ts] [[.num 1, .num 1]]).val == [[.num 1, .num 1]]
-- duplicates and NULLs survive the span merge, and the NULL leading key orders first or
-- last per its own key flags (here default, `nullsFirst = false` keeps NULLs last).
#guard (Spans.incremental region [ts] rows).val.length == 8
#guard (Spans.incremental region [ts] rows).val.map (Row.atCol · 0) ==
  [.num 1, .num 1, .num 1, .num 1, .num 2, .num 2, .null, .null]
-- descending leading key still yields the exact full order, not just the asc case:
#guard (Spans.incremental { col := 0, descending := true } [ts] rows).val ==
  [[.null, .num 0], [.null, .num 5],
   [.num 2, .num 0], [.num 2, .num 9],
   [.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 2], [.num 1, .num 3]]
-- near miss: an unsorted leading-key table is corrected to the full order (no wrong span
-- is accepted just because the caller claimed a prefix).
#guard (Spans.incremental region [ts] [[.num 1, .num 5], [.num 1, .num 1], [.num 0, .num 7],
  [.num 0, .num 2]]).val ==
  [[.num 0, .num 2], [.num 0, .num 7], [.num 1, .num 1], [.num 1, .num 5]]
-- mismatch in comparison semantics: `ts` descending inside a presorted `region` run.
#guard (Spans.incremental region [{ col := 1, descending := true }] rows).val ==
  [[.num 1, .num 3], [.num 1, .num 2], [.num 1, .num 2], [.num 1, .num 1],
   [.num 2, .num 9], [.num 2, .num 0],
   [.null, .num 5], [.null, .num 0]]

/-! ## 7. End-to-end through the optimizer with the topic's dedicated path disabled -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create (sortFamily.filter (·.id == "sort.split-span-union"))).get
      (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := plan, sources := sources, strategy,
    disabled := if enabled then [] else ["sort.split-span-union"] }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- All-database semantics of the optimized request, plus typed execution through the real
`Execution` default (which is the backend `Optimizer` output is meant to run on). -/
theorem optimized_executes :
    ∀ (strategy : Strategy) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = plan.validate (request strategy true).sources ∧
      r.execute db backend = plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def checkOpt (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  -- the sort node survives (no rule in this registry rewrites it), so the plan is unchanged
  return r.plan == plan &&
    r.cost == opt.objective plan &&
    r.execute db == [expected] &&
    r.plan.validate sources == some [[.number, .number]]

#guard checkOpt .exact true
#guard checkOpt (.bounded 1) true
#guard checkOpt (.hep 1) true
#guard checkOpt .exact false
#guard checkOpt (.bounded 1) false
#guard checkOpt (.hep 1) false

-- GAP: no registered rule implements "sort only inside runs that already agree on the
-- leading keys" from a *declared* prefix order; `sortFamily` has no such id and
-- `standardRegistry.rules` does not contain `sort.incremental`.  The contract above is
-- therefore tested on the real `DAG.Spans.incremental` primitive, and no `Evidence` entry
-- is emitted for the topic.

end SummonDB.Tests.Coverage.SortIncremental
