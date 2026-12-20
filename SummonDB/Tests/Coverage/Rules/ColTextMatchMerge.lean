import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `col.text-match-merge` — full-text predicate consolidation (contract test)

-- GAP: the production optimizer has no `col.text-match-merge` rule. `standardRegistry.rules`
-- (built in `Rules.Schedule` from every family registry fragment) contains no id mentioning
-- text, match, or full-text consolidation, and the full-text machinery
-- (`SearchMetric.tokens`/`prefixes`/`contains`, `SearchQuery.ids`, `PackedIndex.tokens`,
-- `Storage.SearchAccess.lookup`) operates on a single `SearchMetric` with no notion of merging
-- two predicates on one column. `noRule` below records that fact, so there is no registration,
-- no rewrite pass, and no cost claim to make for the topic id.

What *is* production-checkable is the closest real primitive behind the topic, the full-text
probe contract of `Storage.SearchAccess.lookup`: every candidate path (certified `PostingList`,
shortlist, plain fallback) must return exactly `SearchQuery.ids` for the served rows. Reporting
the consolidated `text_match(body, '(vector) AND ((index) OR (quantization))')` predicate is a
*different* `SearchMetric`, so the obligation is that the consolidated metric and the two
separately probed metrics select the same rows, and that NULL, empty and duplicate text rows
stay out or stay in. That is `consolidation_regression` plus `boundaries`.
-/

namespace SummonDB.Tests.Coverage.ColTextMatchMerge
open DAG Verification

/-- The consolidated full-text predicate of the topic example, expressed with the production
`SearchMetric.tokens` metric: rows containing `vector`, `index` and `quantization`. -/
private def consolidated : SearchMetric := .tokens 0 ["vector", "index", "quantization"] true

/-- The same logical predicate evaluated as independent probes over the same column. -/
private def probeA : SearchMetric := .tokens 0 ["vector"] true
private def probeB : SearchMetric := .tokens 0 ["index", "quantization"] true

private def query (m : SearchMetric) : SearchQuery :=
  { metric := m, residual := .const true, fetch := none }

private def sources : Schemas := fun _ => some [.scalar .text]

/-- One shared text column with NULLs, duplicates, and term-bearing rows. -/
private def text : Table :=
  [[.text "vector index quantization"],
   [.text "vector index"],
   [.text "quantization vector"],
   [.null],
   [.text "vector index quantization"],
   [.text ""]]

/-- A real plan whose head is the full-text probe: root `0` filters the probe output, roots
`1`, `3`, `5` address the probe node again, and roots `2`, `4` address the same empty `values`
node. Root count, order, and duplicates are preserved exactly. -/
private def input : MultiRoot :=
  ⟨[.filter (.const true) 0,
    .tableFunctionScan (.search (query probeA) text),
    .values [.number] []],
   [0, 1, 2, 1, 2, 1]⟩

private def data : DB := fun _ => text

/-! ## No production rule backs the topic id -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem noRule : ("col.text-match-merge" ∈ standardRegistry.rules.map (·.id)) = false := by
  decide

/-! ## The production contract: one probe must equal the whole metric -/

/-- Every `Storage.SearchAccess.lookup` path returns exactly `SearchQuery.ids`. -/
theorem access_exact (a : Storage.SearchAccess) (q : SearchQuery) (t : Table) :
    (Storage.SearchAccess.lookup a q t).val = q.ids t :=
  (Storage.SearchAccess.lookup a q t).property

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- The consolidated metric and the two independent probes select exactly the same rows.
The two probes alone are *not* the consolidation: `probeA` returns rows the conjunction
rejects, so the merge cannot be expressed by keeping either probe's answer. -/
theorem consolidation_regression :
    (query probeA).ids text = [0, 1, 2, 4] ∧
    (query probeB).ids text = [0, 4] ∧
    ((query probeA).ids text).filter (fun i => ((query probeB).ids text).contains i) =
      (query consolidated).ids text ∧
    (query consolidated).ids text = [0, 4] ∧
    (query consolidated).ids text ≠ (query probeA).ids text ∧
    SearchQuery.asRows ((query consolidated).ids text) = [[0], [4]] := by native_decide

/-! ## Boundary: unsatisfiable metrics, empty tables, NULL and empty text, duplicates -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem boundaries :
    (query (.tokens 0 ["vector", "absent"] true)).ids text = [] ∧
    (query (.tokens 0 ["vector"] true)).ids [] = [] ∧
    (query (.tokens 0 ["vector"] true)).ids [[.null], [.text ""]] = [] ∧
    (query (.tokens 0 ["vector"] true)).ids [[.text "vector"], [.text "vector"]] = [0, 1] ∧
    (query consolidated).ids [[.text "vector index quantization"]] = [0] ∧
    (query consolidated).ids [[.null], [.text "vector index"]] = [] := by native_decide

/-- The consolidated query is served identically through the certified `PostingList` path and
through the uncertified fallback path of `Storage.SearchAccess.lookup`. -/
private def certifiedAccess : Storage.SearchAccess where
  postings m rows :=
    if h : m = consolidated ∧ rows = text then
      some (by rcases h with ⟨rfl, rfl⟩; exact Storage.PostingList.build _ _)
    else none

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem access_agreement :
    (Storage.SearchAccess.lookup certifiedAccess (query consolidated) text).val = [0, 4] ∧
    (Storage.SearchAccess.lookup {} (query consolidated) text).val = [0, 4] ∧
    (Storage.SearchAccess.lookup certifiedAccess (query consolidated) text).val =
      (Storage.SearchAccess.lookup {} (query consolidated) text).val := by native_decide

/-! ## Optimization through the real optimizer with the rule id absent from the registry -/

private def rules : List Rule := standardRegistry.rules.filter (·.id == "col.text-match-merge")

private theorem rules_eq_nil : rules = [] := by
  simp only [rules, List.filter_eq_nil_iff, beq_iff_eq]
  intro a ha heq
  have h : "col.text-match-merge" ∈ standardRegistry.rules.map (·.id) :=
    List.mem_map.mpr ⟨a, ha, heq⟩
  simp [noRule] at h

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by rw [rules_eq_nil]; decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.text-match-merge"] }

theorem sound :
    rules = [] ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨rules_eq_nil, ?_⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Explicit expected tables and schema at every root, with the repeats preserved. -/
theorem input_shape :
    input.eval data =
      [[[0], [1], [2], [4]], [[0], [1], [2], [4]], [],
       [[0], [1], [2], [4]], [], [[0], [1], [2], [4]]] ∧
    input.validate sources =
      some [[.number], [.number], [.number], [.number], [.number], [.number]] := by
  native_decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.plan == input && r.cost == baseline &&
    r.execute data == input.eval data &&
    r.plan.validate (request strategy enabled).sources == input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- GAP: no `evidence` entry is registered for `col.text-match-merge` because the production
-- optimizer has no such rule and therefore no production implementation, proof, or optimizer
-- integration exists for `Verification.audit` to check.
end SummonDB.Tests.Coverage.ColTextMatchMerge
