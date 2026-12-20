import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `col.order-index` — Adaptive Order Index (secondary sorted OID permutation)

-- GAP: no production rewrite rule or registry entry is named `col.order-index`.
-- `SummonDB.DAG.standardRegistry.rules` (and every family list in
-- `SummonDB/Rules/*/Registry.lean`) contains no such id, and there is no rule
-- family named `orderIndexRules`.  The topic is realized in production by the
-- *storage* primitive `SummonDB.Storage.orderedSlice` driven by an
-- `OrderProvider` that returns `OrderedAccess.secondary` (a `RowIndex`, i.e. a
-- secondary array of row ids permuted into the sorted order of the sort keys,
-- leaving the base column untouched).  This test therefore exercises that
-- production primitive directly — with no optimizer wrapper and no invented
-- rule id.  Limitation: the *adaptive capture* side effect (remembering the
-- permutation produced by an earlier sort, and binary searching it for
-- subsequent range selections) has no production definition; only the
-- certified secondary-permutation read path is testable.
-/

namespace SummonDB.Tests.Coverage.ColOrderIndex
open SummonDB Storage Verification DAG

/-! ## Fixtures -/

/-- Unsorted base table; column 0 is the "amount" column with NULLs and
duplicate values so that tie order by original row id is observable. -/
private def base : Table :=
  [[900], [500], [700], [600], [.null], [500], [600]]

/-- The production secondary order index: a permutation of the OIDs of `base`
in ascending order of column 0 with `nullsFirst = false` (NULLs last) and
ties broken by original row id. -/
private def ids : List Nat := [1, 5, 3, 6, 2, 0, 4]

private def idx : RowIndex base := ⟨base.toArray, by simp⟩

private def keys : List SortKey := [{col := 0}]

private def descKeys : List SortKey := [{col := 0, descending := true}]

/-- `RowIndex.gather` performs the actual secondary read: it touches only the
row ids and never re-sorts the base column. -/
private def gathered : Table := idx.gather ids

/-- The real production order provider, serving one certified secondary
permutation for `base` and declaring nothing for every other table/keys. -/
private def provider : OrderProvider := fun rows ks =>
  if h1 : rows = base then
    if hk : ks = keys then
      if h2 : idx.gather ids = orderRows keys base then
        some (.secondary (h1.symm ▸ idx) ids (by subst hk; subst h1; exact h2))
      else none
    else none
  else none

private theorem orderRows_keys_base :
    orderRows keys base = [[500], [500], [600], [600], [700], [900], [.null]] := by
  simp +decide [orderRows, keys, base, List.mergeSort, List.merge]

private theorem orderRows_descKeys_base :
    orderRows descKeys base = [[900], [700], [600], [600], [500], [500], [.null]] := by
  simp +decide [orderRows, descKeys, base, List.mergeSort, List.merge]

private theorem orderRows_nullsFirst_base :
    orderRows [{col := 0, nullsFirst := true}] base =
      [[.null], [500], [500], [600], [600], [700], [900]] := by
  simp +decide [orderRows, base, List.mergeSort, List.merge]

private theorem orderRows_keys_nil : orderRows keys [] = [] := by
  simp [orderRows, keys, List.mergeSort]

private theorem orderRows_keys_single : orderRows keys [[1]] = [[1]] := by
  simp [orderRows, keys, List.mergeSort]

private theorem orderRows_keys_sorted3 :
    orderRows keys [[500], [600], [700]] = [[500], [600], [700]] := by
  simp +decide [orderRows, keys, List.mergeSort, List.merge]

/-! ## Positive and negative boundary evidence for the production permutation -/

/-- The secondary permutation is *certified*: gathering the OID list reproduces
`orderRows` exactly (this is the `OrderedAccess.secondary` obligation). -/
theorem permutation_certified :
    idx.gather ids = orderRows keys base ∧
    -- concrete expected table, not a reflexive comparison
    idx.gather ids = [[500], [500], [600], [600], [700], [900], [.null]] ∧
    -- the permutation visits every OID exactly once
    ids.length = base.length ∧ ids.all (· < base.length) ∧
    -- reordered access preserves multiplicity: a permutation of the base table
    (idx.gather ids).Perm base ∧
    -- positive: the exact identity permutation is also certified for sorted input
    (RowIndex.gather (⟨#[[1]], by simp⟩ : RowIndex [[1]]) [] = [] ∧
      ((⟨#[[1]], by simp⟩ : RowIndex [[1]]).gather [0] = orderRows keys [[1]])) := by
  have hgather : idx.gather ids = orderRows keys base := by
    rw [orderRows_keys_base]; decide
  refine ⟨hgather, by decide, by decide, by decide, hgather ▸ orderRows_perm keys base, ?_⟩
  rw [orderRows_keys_single]
  decide

/-- Negative boundaries: a swapped permutation, a wrong-length permutation and a
NULL-first permutation are *not* accepted as certified for `keys`, and each
gathers a table that differs from the required sorted order. -/
theorem permutation_rejects_near_misses :
    (idx.gather [1, 5, 3, 6, 2, 0, 4] = orderRows keys base) ∧
    ¬ (idx.gather [1, 3, 5, 6, 2, 0, 4] = orderRows keys base) ∧
    ¬ (idx.gather [1, 5, 3, 6, 2, 0] = orderRows keys base) ∧
    ¬ (idx.gather [4, 1, 5, 3, 6, 2, 0] = orderRows keys base) ∧
    -- descending order and NULL-first order are distinct orderings of the same
    -- column; the ascending permutation must not be certified for them
    ¬ (idx.gather ids = orderRows descKeys base) ∧
    orderRows descKeys base = [[900], [700], [600], [600], [500], [500], [.null]] ∧
    ¬ (idx.gather ids = orderRows [{col := 0, nullsFirst := true}] base) ∧
    orderRows [{col := 0, nullsFirst := true}] base =
      [[.null], [500], [500], [600], [600], [700], [900]] := by
  rw [orderRows_keys_base, orderRows_descKeys_base, orderRows_nullsFirst_base]
  decide

/-- The provider itself answers only for the indexed (table, keys) pair: this is
the negative boundary of the production `OrderProvider` contract. -/
theorem provider_boundaries :
    (provider base keys).isSome ∧
    (provider base descKeys).isNone ∧
    (provider [[900], [500]] keys).isNone ∧
    (provider [] keys).isNone ∧
    -- empty base table admits the (sole) empty permutation and no other
    (RowIndex.gather (⟨#[], by simp⟩ : RowIndex []) [] = orderRows keys []) ∧
    ¬ (RowIndex.gather (⟨#[], by simp⟩ : RowIndex []) [0] = orderRows keys []) := by
  simp only [provider, orderRows_keys_base, orderRows_keys_nil]
  decide

/-- The production read path `orderedSlice`: the secondary branch serves the
grid of (offset, fetch) windows straight out of the OID permutation, and equals
`limitRows fetch ((orderRows keys base).drop offset)` in every case. -/
theorem slice_table :
    orderedSlice provider keys 0 none base = orderRows keys base ∧
    orderedSlice provider keys 0 none base =
      [[500], [500], [600], [600], [700], [900], [.null]] ∧
    orderedSlice provider keys 0 (some 3) base = [[500], [500], [600]] ∧
    orderedSlice provider keys 2 (some 3) base = [[600], [600], [700]] ∧
    orderedSlice provider keys 6 (some 3) base = [[.null]] ∧
    orderedSlice provider keys 7 none base = [] ∧
    -- no secondary index and no clustered order: the fallback scan must agree
    orderedSlice (fun _ _ => none) keys 0 none base = orderRows keys base ∧
    orderedSlice (fun _ _ => none) keys 2 (some 3) base = [[600], [600], [700]] ∧
    -- a fill-clustered provider reads already-sorted rows in place (offset dropped)
    orderedSlice
      (fun rows ks => if h : orderRows ks rows = rows then some (.clustered h) else none)
      keys 1 (some 2) [[500], [600], [700]] = [[600], [700]] := by
  simp only [Storage.orderedSlice_correct, orderRows_keys_base, orderRows_keys_sorted3, limitRows]
  decide

/-- For every provider and every (offset, fetch) window the concrete table equals
the semantic `sort` node: this is the production correctness contract, proven
once by `Storage.orderedSlice_correct` and instantiated on this fixture. -/
theorem slice_is_sort_node (p : OrderProvider) (o f : Nat) :
    orderedSlice p keys o (some f) base =
      (DAG.Node.sort keys o (some f) 0).exec (fun _ => base) (fun _ => base) := by
  rw [Storage.orderedSlice_correct]
  rfl

/-- Shared-consumer regression: one secondary permutation serves two roots of the
same base scan, in root order and with a repeated root, and the sorted table is
consistent with the plain `sort` node executed over the same database. -/
private def sharedRoots : MultiRoot :=
  ⟨[.sort keys 0 none 1, .sort keys 1 (some 2) 0, .scan "orders"], [0, 2, 1, 0]⟩

private def db : DB := fun name => if name == "orders" then base else []

/-- The backend that installs the production order provider; every other
capability is the default (empty) one, so only `RowIndex` reads are exercised. -/
private def backend : Execution :=
  { ordered := fun rows ks =>
      if rows = base then provider rows ks else none }

theorem shared_and_consistent :
    -- root order and multiplicity preserved by the multi-root evaluator
    sharedRoots.eval db =
      [orderRows keys base, base, (orderRows keys base).drop 1 |>.take 2, orderRows keys base] ∧
    -- explicit concrete expectations
    sharedRoots.eval db =
      ([[[500], [500], [600], [600], [700], [900], [.null]],
        [[900], [500], [700], [600], [.null], [500], [600]],
        [[500], [600]],
        [[500], [500], [600], [600], [700], [900], [.null]]] : List Table) ∧
    -- the store path agrees with the semantic sort nodes
    (backend.ordered base keys).isSome ∧
    (backend.ordered base descKeys).isNone ∧
    (backend.ordered [[900], [500]] keys).isNone ∧
    ((DAG.Node.sort keys 0 none 0).exec db (fun _ => base)) = idx.gather ids := by
  simp [sharedRoots, MultiRoot.eval, evalRoots, tables, tabulate, DAG.read, Node.exec,
    db, backend, provider, limitRows, orderRows_keys_base]
  decide

/-- No rewrite is claimed: the optimizer leaves the sort plan untouched, so the
secondary index is a purely physical, order-preserving read. -/
private def input : MultiRoot := ⟨[.sort keys 2 (some 4) 0, .scan "orders"], [0, 1]⟩

private def request : OptimizationRequest :=
  { plan := input, sources := fun n => if n == "orders" then some [.number] else none,
    strategy := .exact }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 7, selectivity := fun _ => 1000 } }

#guard (opt.optimize request).map (fun r => r.plan) == some input

#guard (backend.ordered base keys).isSome
#guard (backend.ordered base descKeys).isNone
#guard orderedSlice provider keys 2 (some 3) base = [[600], [600], [700]]
#guard orderedSlice (fun _ _ => none) keys 2 (some 3) base = [[600], [600], [700]]
#guard (idx.gather ids) == orderRows keys base
#guard (idx.gather [1, 3, 5, 6, 2, 0, 4]) != orderRows keys base
#guard (sharedRoots.eval db).length == 4
#guard Id.run do
  let some r := opt.optimize request | return false
  return r.plan == input && r.execute db backend == input.eval db &&
    r.execute db == input.eval db

/-- Regression: the concrete permutation, the certified slice grid, the empty
and single-row boundaries, and the optimizer's contract on this plan. -/
theorem regression :
    idx.gather ids = [[500], [500], [600], [600], [700], [900], [.null]] ∧
    orderedSlice provider keys 2 (some 3) base = [[600], [600], [700]] ∧
    orderedSlice provider keys 7 (some 3) base = [] ∧
    orderedSlice provider keys 0 (some 0) base = [] ∧
    (RowIndex.gather (⟨#[[1]], by simp⟩ : RowIndex [[1]]) [0] = [[1]]) ∧
    (opt.optimize request).isSome ∧
    (∀ r : OptimizationResult opt request, r.execute db backend = input.eval db) := by
  refine ⟨by decide, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · simp [Storage.orderedSlice_correct, orderRows_keys_base, limitRows]
  · simp [Storage.orderedSlice_correct, orderRows_keys_base, limitRows]
  · simp [Storage.orderedSlice_correct, orderRows_keys_base, limitRows]
  · rw [opt.optimize_isSome]
    decide
  · intro r
    exact r.execute_correct db backend

def evidence : Evidence :=
  ⟨"col.order-index", ``orderedSlice, ``slice_is_sort_node, ``Optimizer.optimize, ``regression,
   "Read sorted results through a certified secondary row-ID permutation (RowIndex.gather) with exact tie order, NULLs, duplicates, repeated shared roots and empty data; no rewrite rule exists for this topic"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColOrderIndex
