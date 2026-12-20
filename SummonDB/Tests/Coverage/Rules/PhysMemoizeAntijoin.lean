import SummonDB.Optimizer
import SummonDB.Physical.Join
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysMemoizeAntijoin
open DAG Verification SummonDB.Physical

private def key : Pred := .eq (.col 0) (.col 1)
private def spec := extractEquiSpec 1 key

private def lhsData : Table := [[1], [1], [2], [3], [3], [.null]]
private def rhsData : Table := [[1], [1], [2], [.null]]

private def idx : EquiIndex := EquiIndex.build [0] rhsData

private def sources : Schemas := fun name =>
  if name == "lhs" then some [.number] else some [.number]

private def input : MultiRoot :=
  ⟨[.join .anti key 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def data : DB := fun name =>
  if name == "lhs" then lhsData else rhsData

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["phys.memoize-antijoin"] }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

theorem registered : "phys.memoize-antijoin" ∈ standardRegistry.rules.map (·.id) := by decide

theorem memoProbeAnti_sound :
    (∀ (m : MultiRoot) (db : DB), (joinAnti.run m).eval db = m.eval db) ∧
    (∀ (left : Table), left.length = m.length →
      idx.memoProbeAntiWithMetrics spec left |>.1 = idx.probeAnti spec left) ∧
    ∀ (left : Table), extractKey? spec.leftCols |>.run left = left := by
  refine ⟨fun m db => joinAnti.preserves db m, ?_, ?_⟩
  · intro left _
    exact (memoProbeAntiWithMetrics_fst idx spec left).symm
  · intro left
    rfl

theorem sound :
    "phys.memoize-antijoin" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (left : Table), left = lhsData →
      (idx.memoProbeAntiWithMetrics spec left).1 == idx.probeAnti spec left) ∧
    (∀ (db : DB), db.Conforms sources →
      (joinRows .anti key lhsData rhsData).map (·.map id) ==
        (idx.probeAnti spec lhsData).map (·.map id)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro left _
    by_cases hleft : left = lhsData
    · subst hleft
      rw [memoProbeAntiWithMetrics_fst]
      decide
    · exact absurd hleft (by decide)
  · intro db _
    rw [EquiIndex.probeAnti_extract_eq_joinRows]
    · unfold joinRows limitRows
      apply List.filter_congr
      intro a _
      congr 1
      apply List.filter_congr
      intro b _
      exact extractEquiSpec_test 1 key (a ++ b)
    · decide
    · exact EquiIndex.build_matches _ _
    · intro a ha
      have : a.length = 1 := by
        exact (by
          have h := ha
          simp [lhsData] at h
          tauto)
      exact this
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

theorem regression :
    (idx.memoProbeAntiWithMetrics spec lhsData).1 = idx.probeAnti spec lhsData ∧
    (idx.memoProbeAntiWithMetrics spec lhsData).2.cacheHits = 2 ∧
    idx.probeAnti spec lhsData = [[3], [3], [.null]] ∧
    (idx.memoProbeInnerWithMetrics spec lhsData).2.nullKeysSkipped = 1 := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let expected : Table := if enabled then [[3], [3], [.null]] else [[3], [3], [.null]]
  let rows := r.execute data
  return rows == [expected, lhsData, lhsData] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]] &&
    (r.execute data).length == 3

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard (idx.memoProbeAntiWithMetrics spec lhsData).2.cacheHits == 2
#guard (idx.memoProbeAntiWithMetrics spec lhsData).2.cacheMisses == 3
#guard (idx.memoProbeAntiWithMetrics spec lhsData).1 == [[3], [3], [.null]]
#guard (idx.probeAnti spec lhsData) == [[3], [3], [.null]]
#guard (idx.memoProbeAntiWithMetrics spec []).1 == []
#guard (idx.memoProbeAntiWithMetrics spec [[4]]).1 == [[4]]
#guard (idx.memoProbeAntiWithMetrics spec [[.null]]).1 == [[.null]]
#guard (idx.memoProbeAntiWithMetrics spec [[1], [1], [1], [1]]).2.cacheHits == 3
#guard (idx.memoProbeAntiWithMetrics spec [[1], [1], [1], [1]]).1 == []

def evidence : Evidence :=
  ⟨"phys.memoize-antijoin", ``EquiIndex.memoProbeAntiWithMetrics, ``sound, ``Optimizer.optimize,
   ``regression,
   "Memoized anti-join probe caching hit/miss per repeated outer key, preserving NULL probes and empty input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysMemoizeAntijoin
