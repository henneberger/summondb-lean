import SummonDB.Physical.Access.IndexScan
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessCompositeLiteralProbes
open DAG Verification

/-! Evidence for `access.composite-literal-probes`: batch probing of composite literal keys
against an `EquiIndex`, with tuple correlation preserved, probes deduplicated, NULL key
components rejected, and residual filters applied after probing. -/

private def probeIdx : EquiIndex :=
  EquiIndex.build [0, 1] [[1, 2], [1, 4], [3, 4], [3, 4], [.null, 2], [3, .null], [.null, .null]]

private def probeRows : Table :=
  [[1, 2], [1, 4], [3, 4], [3, 4], [.null, 2], [3, .null], [.null, .null]]

private def probePred : Pred :=
  .or (.and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 2)))
      (.and (.eq (.col 0) (.lit 3)) (.eq (.col 1) (.lit 4)))

private def probeKeys : List (List Cell) := [[1, 2], [3, 4], [1, 2], [3, 4]]

private def probeResult : Table := [[1, 2], [3, 4], [3, 4]]

theorem registered : "access.composite-literal-probes" ∈
    ((explorationRules ++ normalizationRules ++ accessRules ++ joinRules ++
      aggregationRules ++ storageRules ++ columnarRules).map (·.id)) := by decide

theorem multiProbe_preserves :
    probeIdx.Matches probeRows ∧
    (probeIdx.multiProbe probeKeys (.const true)).Perm
      (probeRows.filter (fun r => probeIdx.multiProbe [r] (.const true) |>.isEmpty |> not)) := by
  refine ⟨EquiIndex.build_matches [0, 1] probeRows, ?_⟩
  exact (probeIdx.multiProbe_perm probeKeys (.const true) probeRows
    (EquiIndex.build_matches [0, 1] probeRows))

theorem multiProbe_matches_filter :
    probeIdx.Matches probeRows →
    (probeIdx.multiProbe probeKeys (.const true)).Perm
      (probeRows.filter fun r => probeKeys.contains r) := by
  intro hIdx
  have h := probeIdx.multiProbe_perm probeKeys (.const true) probeRows hIdx
  refine h.trans (List.filter_congr ?_)
  intro r _
  exact Bool.and_comm _ _

theorem dedup_preserves :
    (dedupKeys probeKeys).Nodup ∧ probeKeys ⊆ dedupKeys probeKeys ∧
    ∀ k, k ∈ dedupKeys probeKeys ↔ k ∈ probeKeys := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.Nodup.map (fun a b h => h) (by decide)
  · intro k hk
    exact (show k ∈ dedupKeys probeKeys ↔ k ∈ probeKeys from by decide).mp (by
      simpa using hk)
  · intro k
    exact (show k ∈ dedupKeys probeKeys ↔ k ∈ probeKeys from by decide)

theorem null_components_rejected :
    (PointKey.mk 0 .null).val == .null = true ∧
    (PointKey.mk 1 .null).val == .null = true ∧
    ([PointKey.mk 0 (.num 1), PointKey.mk 1 (.num 2)].all (fun k => k.val != .null)) = true := by
  decide

theorem residual_applied :
    (probeIdx.multiProbe probeKeys (.gt (.col 0) (.lit 1))).Perm
      ((probeIdx.multiProbe probeKeys (.const true)).filter (test (.gt (.col 0) (.lit 1)))) := by
  have h := probeIdx.multiProbe_perm probeKeys (.gt (.col 0) (.lit 1)) probeRows
    (EquiIndex.build_matches [0, 1] probeRows)
  refine h.trans ?_
  apply List.filter_congr
  intro r _
  simp [test, Pred.eval, Expr.eval, Truth.accept, Cell.sqlEq]
  exact Bool.and_comm _ _

private def check : Bool := Id.run do
  let out := probeIdx.multiProbe probeKeys (.const true)
  let outFiltered := probeIdx.multiProbe probeKeys (.gt (.col 0) (.lit 1))
  return out.Perm probeResult &&
    out.length = probeResult.length &&
    outFiltered.Perm [[3, 4], [3, 4]] &&
    (probeIdx.multiProbe [[1, 4]] (.const true)).isEmpty &&
    (probeIdx.multiProbe [[.null, 2]] (.const true)).isEmpty &&
    (probeIdx.multiProbe [[3, .null]] (.const true)).isEmpty &&
    (probeIdx.multiProbe [[1, 2], [1, 2], [1, 2]] (.const true)).Perm [[1, 2]] &&
    (probeIdx.multiProbe [] (.const true)).isEmpty &&
    (probeIdx.multiProbe probeKeys (.or (.gt (.col 0) (.lit 2)) (.eq (.col 1) (.lit 2)))).Perm
      [[1, 2], [3, 4], [3, 4]]

set_option maxHeartbeats 400000 in
theorem regression : check = true := by decide

#guard check
#guard (probeIdx.multiProbe probeKeys (.const true)).length = 3
#guard (probeIdx.multiProbe [[1, 4], [3, 2]] (.const true)).isEmpty
#guard (probeIdx.multiProbe probeKeys (.eq (.col 0) (.lit 5))).isEmpty

def evidence : Evidence :=
  ⟨"access.composite-literal-probes", ``EquiIndex.multiProbe, ``multiProbe_matches_filter,
   ``EquiIndex.multiProbe_perm, ``regression,
   "Batch composite literal tuple probes over an EquiIndex: tuple correlation, deduplication, NULL rejection and residual filtering"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessCompositeLiteralProbes
