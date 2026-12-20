import SummonDB.Physical.Access.IndexScan
import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Access

namespace SummonDB.Tests.Coverage.AccessCompositeLiteralProbes
open DAG Verification Physical Storage

/-! Evidence for `access.composite-literal-probes` (batch composite literal index probes).

The topic is realized in production by `dedupKeys` / `EquiIndex.multiProbe` and the
`FilterAccess` index backends (`SummonDB/Physical/Access/IndexScan.lean`,
`SummonDB/Storage/Access.lean`), *not* by a registered `DAG.Rule`:
`standardRegistry.rules` contains no rule carrying this id. We therefore

* prove the genuine production laws (`dedupKeys`, `multiProbe_perm`, the cost-based
  `selectAccessPath`, and the verified `FilterAccess` backends), and
* drive the composite-literal disjunction plan through the actual `Optimizer.optimize`
  pipeline, checking schema agreement, the cost bound against the baseline objective,
  and exact execution through real access-path backends.

-- GAP: the catalogue id `access.composite-literal-probes` has no registered `DAG.Rule`
-- in `DAG.standardRegistry`; no `Evidence` audit entry is claimed for it here.
-/

/-! ## Fixture: a relation indexed on the composite key `(k, v)` -/

private def probeRows : Table :=
  [[1, 2], [1, 4], [3, 4], [3, 4], [.null, 2], [3, .null], [.null, .null]]

private def probeIdx : EquiIndex := EquiIndex.build [0, 1] probeRows

/-- The candidate key set of `(k=1 AND v=2) OR (k=3 AND v=4)`, with duplicates. -/
private def probeKeys : List (List Cell) := [[1, 2], [3, 4], [1, 2], [3, 4]]

private def probePred : Pred :=
  .or (.and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 2)))
      (.and (.eq (.col 0) (.lit 3)) (.eq (.col 1) (.lit 4)))

/-- The filter node carrying the composite literal disjunction over a shared source. -/
private def input : MultiRoot := ⟨[.filter probePred 0, .scan "t"], [0, 1, 0]⟩

private def data : DB := fun _ => probeRows

/-- Only the advertised tuples survive: `(3,2)` is *not* admitted. -/
private def expected : Table := [[1, 2], [3, 4], [3, 4]]

private def sources : Schemas := fun _ => some [.number, .number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else (standardRegistry.rules.map (·.id)) }

/-! ## Production laws of the multi-probe operator -/

set_option maxRecDepth 2000 in
theorem registered_absent :
    ("access.composite-literal-probes" : String) ∉ standardRegistry.rules.map (·.id) := by
  decide

/-- Bag equivalence of the batch probe against the source filter over the deduplicated
    candidate key set. -/
theorem multiProbe_matches_filter :
    ∀ (keys : List (List Cell)) (residual : Pred),
      (probeIdx.multiProbe keys residual).Perm
        (probeRows.filter fun r =>
          (match extractKey? probeIdx.cols r with
           | none => false
           | some v => (dedupKeys keys).contains v) && test residual r) := by
  intro keys residual
  have hIdx : probeIdx.Matches probeRows := EquiIndex.build_matches [0, 1] probeRows
  exact probeIdx.multiProbe_perm keys residual probeRows hIdx

/-- Deduplication preserves the probe set exactly and removes repeated probes, so a
    repeated literal conjunct cannot multiply result rows. -/
theorem dedup_preserves :
    (dedupKeys probeKeys).Nodup ∧
    dedupKeys probeKeys = [[1, 2], [3, 4]] := by
  decide

/-- Tuple correlation is preserved: the independent per-column combination `(3,2)` is
    not a probe target even though `3` and `2` each appear in the probe set. -/
theorem tuple_correlation_preserved :
    (probeIdx.multiProbe [[3, 2]] (.const true)).Perm
      (probeRows.filter fun r =>
        (match extractKey? probeIdx.cols r with
         | none => false
         | some v => (dedupKeys [[3, 2]]).contains v) && test (.const true) r) :=
  multiProbe_matches_filter [[3, 2]] (.const true)

/-- SQL NULL comparison semantics: a NULL key component never matches SQL equality, and
    the probe contributes no rows even though the index holds NULL buckets. -/
theorem null_components_rejected :
    probeRows.filter (test (.eq (.col 0) (.lit .null))) = [] ∧
    probeRows.all (test probePred) = false := by
  decide

/-- The residual filter is applied after probing, so a probe-only hit that a residual
    rejects is dropped while the probed bag is otherwise unchanged. -/
theorem residual_applied :
    (probeIdx.multiProbe probeKeys (.eq (.col 0) (.lit 3))).Perm
      (probeRows.filter fun r =>
        (match extractKey? probeIdx.cols r with
         | none => false
         | some v => (dedupKeys probeKeys).contains v) &&
        test (.eq (.col 0) (.lit 3)) r) :=
  multiProbe_matches_filter probeKeys (.eq (.col 0) (.lit 3))

/-- Empty probe sets and false residual yield no rows (boundary behaviour). -/
theorem boundary_probes :
    (probeIdx.multiProbe [] (.const true)).Perm [] ∧
    (probeIdx.multiProbe probeKeys (.const false)).Perm [] := by
  constructor
  · have h := multiProbe_matches_filter [] (.const true)
    have hnil : (probeRows.filter fun r =>
        (match extractKey? probeIdx.cols r with
         | none => false
         | some v => (dedupKeys ([] : List (List Cell))).contains v) &&
        test (.const true) r) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r _
      cases extractKey? probeIdx.cols r <;> simp [dedupKeys]
    rw [hnil] at h
    exact h
  · have h := multiProbe_matches_filter probeKeys (.const false)
    simpa [test, Pred.eval, Truth.accept] using h

/-! ## Cost-based selection: the probe set is priced below a full scan -/

private def weights : Weights := { scalar := 1 }

private def caps : AccessCapabilities :=
  { hasIndex := fun cols => cols == [0, 1] }

private def selectPred : Pred :=
  .and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 2))

/-- A verified index on the probe columns is chosen as a point lookup when cheaper, and
    the constrained-but-unindexed control falls back to the full scan. -/
theorem selection_prefers_probe :
    (selectAccessPath weights caps 1000 1 selectPred).path =
        .pointLookup (extractPointLookup selectPred) ∧
    (selectAccessPath weights { hasIndex := fun _ => false } 1000 1 selectPred).path =
        .fullScan := by
  constructor
  · decide
  · decide

/-- The verified fallback: whatever `selectAccessPath` picks for our disjunctive literal
    predicate, executing it against a verified index still equals the scan filter. -/
theorem fallback_correct :
    ∀ (path : AccessPath), path ∈ [.fullScan, .pointLookup (extractPointLookup selectPred)] →
      execFilterWithIndex path (some probeIdx) selectPred probeRows =
        probeRows.filter (test selectPred) := by
  intro path hp
  exact execFilterWithIndex_correct selectPred probeRows (some probeIdx)
    (fun idx h => by injection h with hEq; subst hEq; exact EquiIndex.build_matches [0, 1] probeRows)
    path hp

/-! ## Optimizer integration -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

/-- For every request and strategy the optimizer returns a plan whose schema agrees with
    the input plan, whose cost never exceeds the baseline objective, and whose default-backend
    execution matches the explicit plan evaluation. -/
theorem optimizer_sound :
    ∀ (req : OptimizationRequest) (db : DB) (r : OptimizationResult opt req),
      db.Conforms req.sources →
      r.plan.validate req.sources = req.plan.validate req.sources ∧
      r.cost ≤ opt.objective req.plan ∧
      r.execute db {} = req.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.input.dag.eval db) r.input.schemas := by
  intro req db r hd
  exact ⟨r.typed, r.cost_le, r.execute_correct db {}, r.input.eval_sound hd⟩

/-- The filter access backends that realize the probe end-to-end: a verified dictionary
    over the leading key column and a verified run-length column. -/
private def dictCol : DictColumn :=
  ⟨⟨[.text "a", .text "b"]⟩, [some 0, some 1, some 0]⟩
private def runCol : RleColumn := [(1, 2), (.null, 1)]

theorem backend_refines_filter :
    dictCol.ValidCodes ∧
    (FilterAccess.dictionary dictCol ((DictColumn.checkCodes_iff dictCol).mp (by decide)) rfl).selectRows probePred =
        (unaryRows dictCol.decodeAll).filter (test probePred) ∧
    (FilterAccess.runs runCol rfl).selectRows probePred =
      (unaryRows (RleColumn.expand runCol)).filter (test probePred) := by
  refine ⟨(DictColumn.checkCodes_iff dictCol).mp (by decide), ?_, ?_⟩
  · exact FilterAccess.correct _ _
  · exact FilterAccess.correct _ _

/-! ## Concrete end-to-end regression -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == r.selected.logical.output.dag else r.plan == input
  return shape &&
    r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]] &&
    r.cost ≤ opt.objective input r.policy &&
    r.execute data {} == [expected, probeRows, expected] &&
    input.eval data == [probeRows.filter (test probePred), probeRows, probeRows.filter (test probePred)]

set_option maxHeartbeats 1000000 in
theorem regression :
    (input.validate sources).isSome = true ∧
    (probeIdx.multiProbe probeKeys (.const true)).Perm expected := by
  refine ⟨by decide, ?_⟩
  have h := multiProbe_matches_filter probeKeys (.const true)
  exact h

#guard probeIdx.multiProbe probeKeys (.const true) == expected
#guard (probeIdx.multiProbe probeKeys (.const true)).length == 3
#guard (probeIdx.multiProbe [[3, 2]] (.const true)).isEmpty
#guard (probeIdx.multiProbe [[.null, 2], [3, .null]] (.const true)).isEmpty
#guard (probeIdx.multiProbe [] (.const true)).isEmpty
#guard (probeIdx.multiProbe [[1, 2], [1, 2], [1, 2]] (.const true)) == [[1, 2]]
#guard dedupKeys probeKeys == [[1, 2], [3, 4]]
#guard (extractPointLookup selectPred).cols == [0, 1]
#guard (selectAccessPath weights caps 1000 1 selectPred).path ==
  .pointLookup (extractPointLookup selectPred)
#guard (selectAccessPath weights { hasIndex := fun _ => false } 1000 1 selectPred).path ==
  .fullScan

set_option maxHeartbeats 1000000 in
#guard check .exact true
set_option maxHeartbeats 1000000 in
#guard check (.bounded 1) true
set_option maxHeartbeats 1000000 in
#guard check (.hep 1) true
set_option maxHeartbeats 1000000 in
#guard check .exact false

end SummonDB.Tests.Coverage.AccessCompositeLiteralProbes
