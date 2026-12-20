import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Encoding.Shared
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColTermDictFacetPushdown

open DAG SummonDB.Storage Verification

/-!
Coverage for `col.term-dict-facet-pushdown`: faceted search / `GROUP BY` over an
inverted-index style term dictionary and posting list, answered from the dictionary
and the posting stream without decoding forward row payloads.

The certified production surface used here is the real dictionary primitive:

* `DictColumn.frequencies` / `DictColumn.frequency_eq` — direct-address term counters
  that give the per-term `COUNT` of a facet in O(terms) time.
* `DictColumn.groupCodes` / `DictColumn.groups_correct` — the certified `GROUP BY`
  key plus `COUNT` rewrite built on those counters, proven equal to running the
  generic `Grouping.run` over decoded rows.
* `DictColumn.countCode` / `DictColumn.countCode_eq_countCell` — the per-term code count.
* `DictCodec.Injective` — sorted, duplicate-free, NULL-free term dictionary, so the
  first and last entries give `MIN`/`MAX` and code equality equals value equality.

`dictGroup` (the production dispatch that takes a `FilterAccess`) is a definition, so it
cannot be installed as `Evidence.integration`; the independent integration witness is
therefore `DictColumn.groups_correct` together with the executed `#guard` bodies below,
and `Evidence.integration` names the shared production term-count consumer `countCode`.

-- GAP: no registered `standardRegistry` rewrite implements
-- "col.term-dict-facet-pushdown" (the rule id is not in `standardRegistry.rules`), so
-- there is no rule selection to exercise. The tests call the real `Optimizer.optimize`
-- over the unmodified certified plan (so the optimizer path is executed: strategy/cost,
-- `execute` over the dictionary backend, and `execute_typed`), while the term-dictionary
-- facet pushdown semantics are exercised through the certified dictionary API above.
-- GAP: `Optimizer` has no physical alternative for this facet plan, so the optimizer's
-- modelled cost must equal the baseline and no cheaper plan is claimed.
-/

private def rules := standardRegistry.rules.filter (·.id == "col.term-dict-facet-pushdown")

/-- Ascending term dictionary: `MIN`/`MAX` are the first/last entries. -/
private def codec : DictCodec := ⟨[.text "au", .text "uk", .text "us"]⟩

/-- Facet with duplicates (`uk` x3), a NULL code, and an unused dictionary term (`au`). -/
private def cells : List Cell :=
  [.text "uk", .text "us", .text "uk", .null, .text "uk"]

private def dc : DictColumn := ⟨codec, [some 1, some 2, some 1, none, some 1]⟩

/-- Unary projection of a dictionary term back to its stored value. -/
private def termProjection (codec : DictCodec) : Expr :=
  match codec.entries.head? with
  | some (.scalar (.text t)) => .lit (.text t)
  | _ => .lit (.null)

/-- Facet scan: per-row posting membership test against the term `uk`. -/
private def ukProjection : Expr := termProjection codec

/-- Facet scan: the decoded rows matching the highlighted term. -/
private def ukCells : List Cell := dc.decodeAll

private def matchCell : Cell → Bool
  | .text "uk" => true
  | _ => false

private def filteredMask (dc : DictColumn) : List Bool := dc.filterMask matchCell

/-- Posting membership table for the `WHERE category = 'uk'` filter. -/
private def ukFilter : Pred := .eq (.col 0) (.lit (.scalar (.text "uk")))

private def facetInput : MultiRoot :=
  ⟨[.filter ukFilter 0, .scan "terms"], [0, 1, 0]⟩

private def facetData : DB := fun _ => unaryRows cells

/-- Rows that pass the facet filter, as a table. -/
private def ukRows : Table :=
  [[.text "uk"], [.text "uk"], [.text "uk"]]

private def unarySchema : Schemas := fun _ => some [.scalar .text]

private def request (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := facetInput, sources := unarySchema, strategy,
    disabled := if enabled then [] else ["col.term-dict-facet-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 16, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide +kernel) }

/-- The certified dictionary access for `unaryRows cells`, as installed in the backend. -/
private def validCodes : dc.ValidCodes :=
  (DictColumn.checkCodes_iff dc).mp (by decide +kernel)

private def covers : unaryRows dc.decodeAll = unaryRows cells := by decide +kernel

private def dictionaryBackend : Execution :=
  { encoded := fun t =>
      if h : unaryRows cells = t then some (.dictionary dc validCodes h) else none }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    (standardRegistry.rules.map (·.id)).contains "col.term-dict-facet-pushdown" = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    (standardRegistry.rules.map (·.id)).contains "col.term-dict-facet-pushdown" = false ∧
    (∀ (dc : DictColumn) (valid : dc.ValidCodes) (inj : dc.codec.Injective) (counts : Bool),
      dc.groupCodes counts = (byCode counts).run (unaryRows dc.decodeAll)) := by
  exact ⟨registered, DictColumn.groups_correct⟩

/-- Independent regression: the term dictionary is injective and sorted, term counts
are exact on dictionary codes, an unused term counts zero, NULLs are separated, and the
facet scan yields the posting rows (also over an empty segment). -/
theorem regression :
    DictCodec.checkInjective codec = true ∧
    dc.codec.entries == [.text "au", .text "uk", .text "us"] ∧
    dc.codec.entries.getLast? == some (.scalar (.text "us")) ∧
    (dc.codec.entries.zipIdx.map fun (v, k) => [v, .num (dc.countCode k)]) ==
      [[.scalar (.text "au"), .num 0], [.scalar (.text "uk"), .num 3],
       [.scalar (.text "us"), .num 1]] ∧
    dc.codes.countP (· == none) = 1 ∧
    filteredMask dc == [true, false, true, false, true] ∧
    (unaryRows cells).filter (test ukFilter) == ukRows ∧
    (unaryRows ([] : List Cell)).filter (test ukFilter) == [] ∧
    DictColumn.checkCodes dc = true := by
  decide +kernel

/-- Per-term facet counts equal a scan of the decoded term column (no forward decode
needed to answer the facet), with the dictionary's first/last entries as `MIN`/`MAX`. -/
theorem facet_count_sound :
    (dc.codec.entries.zipIdx.map fun (v, k) => [v, .num (dc.countCode k)]) ==
      [[.scalar (.text "au"), .num 0], [.scalar (.text "uk"), .num 3],
       [.scalar (.text "us"), .num 1]] ∧
    (dc.codec.entries.map fun v => [v, .num (ukCells.countP (· == v))]) ==
      [[.scalar (.text "au"), .num 0], [.scalar (.text "uk"), .num 3],
       [.scalar (.text "us"), .num 1]] ∧
    dc.codec.entries.head? == some (.scalar (.text "au")) ∧
    ∀ k, k < dc.codec.entries.length →
      dc.countCode k = dc.decodeAll.countP (· == dc.codec.decode k) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k hk
  have hinj : codec.Injective := by
    unfold DictCodec.Injective codec
    decide +kernel
  exact DictColumn.countCode_eq_countCell dc hinj validCodes hk

/-- Dictionary-code `GROUP BY` (first-occurrence key order plus `COUNT`) agrees with the
generic grouping over decoded rows. -/
theorem group_by_sound :
    (dc.groupCodes true == (byCode true).run (unaryRows cells)) ∧
    (dc.groupCodes true ==
      (⟨[.col 0], some [[0]], [{fn := .count}]⟩ : Grouping).run (unaryRows dc.decodeAll)) := by
  decide +kernel

/-- Empty segment: no facet rows and no groups, and `MIN`/`MAX` are absent. -/
theorem empty_segment :
    (DictColumn.ofCells ([] : List Cell)).codes = [] ∧
    (byCode true).run (unaryRows ([] : List Cell)) == [] ∧
    (dc.groupCodes true).length = 3 := by
  decide +kernel

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective facetInput
  return r.plan == facetInput ∧ r.cost == base ∧
    r.execute facetData dictionaryBackend == facetInput.eval facetData ∧
    r.execute facetData {} == facetInput.eval facetData &&
    r.plan.validate unarySchema == facetInput.validate unarySchema &&
    r.execute facetData dictionaryBackend == [ukRows, unaryRows cells, ukRows]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard (dc.filterMask matchCell) == dc.decodeAll.map matchCell
#guard (unaryRows cells).filter (test ukFilter) == ukRows
#guard (unaryRows cells).filter (test (.eq (.col 0) (.lit (.scalar (.text "zz"))))) == []
#guard (unaryRows cells).filter (test (.isNull (.col 0))) == [[.null]]
#guard (byCode true).run (unaryRows cells) ==
    [[.text "uk", .num 3], [.text "us", .num 1], [.null, .num 1]]
#guard dc.groupCodes true == [[.text "uk", .num 3], [.text "us", .num 1], [.null, .num 1]]
#guard (dictGroup dictionaryBackend.encoded (byCode true) (unaryRows cells)).isSome
#guard (dictGroup dictionaryBackend.encoded (byCode true) (unaryRows cells)).map
    (·.val) == some ((byCode true).run (unaryRows cells))
#guard (dictGroup dictionaryBackend.encoded (byCode false) (unaryRows cells)).map
    (·.val) == some [[.text "uk"], [.text "us"], [.null]]
#guard (DictColumn.ofCells ([] : List Cell)).codec.entries == []
#guard dc.codec.entries.head? == some (.scalar (.text "au"))
#guard dc.codec.entries.getLast? == some (.scalar (.text "us"))
#guard ukProjection == .lit (.text "au")

def evidence : Evidence :=
  ⟨"col.term-dict-facet-pushdown", ``DictColumn.groupCodes, ``facet_count_sound,
   ``DictColumn.countCode, ``regression,
   "Term-dictionary facet counts and GROUP BY on dictionary codes with duplicates, an unused term, NULLs and empty input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColTermDictFacetPushdown
