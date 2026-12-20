import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessIndexScan
open DAG Verification

private def p : Pred := .and (.eq (.col 0) (.lit 5)) (.lt (.lit 9) (.col 1))

private def spec : PointLookupSpec := extractPointLookup p

private def caps : AccessCapabilities :=
  { prices := .legacy
    hasIndex := fun cols => cols == [0, 1] }

private def chosenExact : AccessCandidate :=
  selectAccessPath {} caps 1000 2 p

private def chosenScan : AccessCandidate :=
  selectAccessPath {} { caps with prices := { randIO := 100000, seqIO := 1 } } 1000 2 p

private def chosenMissing : AccessCandidate :=
  selectAccessPath {} { caps with hasIndex := fun _ => false } 1000 2 p

private def chosenEmpty : AccessCandidate :=
  selectAccessPath {} caps 1000 2 (.const false)

private def idx : EquiIndex := EquiIndex.build [0, 1] [[5, 2], [5, 9], [7, 2], [.null, 2], [5, .null]]

private def rows : Table := [[5, 2], [5, 9], [7, 2], [.null, 2], [5, .null]]

private def expected : Table := [[5, 2]]

private def indexExecution : Execution where
  index data := if h : data = rows then some ⟨EquiIndex.build [0, 1] data,
    by rw [← h]; exact EquiIndex.build_matches [0, 1] data⟩ else none

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem registered : "access.index-scan" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxHeartbeats 2000000 in
theorem point_lookup_sound (q : Pred) (t : Table) :
    (extractPointLookup q).eligible = true →
    (EquiIndex.build (extractPointLookup q).cols t).pointScan
        (extractPointLookup q) = t.filter (test q) := by
  intro h
  have hcols : (EquiIndex.build (extractPointLookup q).cols t).cols =
      (extractPointLookup q).cols := by simp [EquiIndex.build]
  have hm := EquiIndex.build_matches (extractPointLookup q).cols t
  exact EquiIndex.pointScan_extract_eq_filter _ q t hcols hm

set_option maxHeartbeats 2000000 in
theorem selection_sound (w : Weights) (c : AccessCapabilities) (n k : Nat) (q : Pred) :
    (selectAccessPath w c n k q).estimatedCost ≤
      estimateAccessCost w n k q .fullScan c.prices c.rowBytes c.pageBytes ∧
    ((extractPointLookup q).eligible && c.hasIndex (extractPointLookup q).cols) →
    (selectAccessPath w c n k q).estimatedCost ≤
      estimateAccessCost w n k q (.pointLookup (extractPointLookup q))
        c.prices c.rowBytes c.pageBytes := by
  simpa [selectAccessPath] using selectAccessPath_optimal w c n k q

theorem exec_sound (path : AccessPath) (prebuilt : Option EquiIndex) (q : Pred) (t : Table)
    (h : prebuilt = some idx → path = .pointLookup (extractPointLookup q) →
      idx.cols = (extractPointLookup q).cols ∧ (extractPointLookup q).eligible = true) :
    execFilterWithIndex path prebuilt q t = t.filter (test q) := by
  cases path with
  | fullScan => rfl
  | pointLookup s =>
    cases prebuilt with
    | none => rfl
    | some i =>
      by_cases hc : i.cols = s.cols
      · by_cases he : s.eligible
        · have hs : s = extractPointLookup q := by
            cases s
            rfl
          subst hs
          have hi := h rfl rfl
          have hcols : i.cols = (extractPointLookup q).cols := by simpa [hc] using hi.1
          have hvalid : s = extractPointLookup q := rfl
          have hnon := extractPointLookup_nonNull q
          have hscan := i.pointScan_extract_eq_filter q t hcols
          simpa [hvalid] using hscan
        · have : (i.cols == s.cols && s.eligible) = false := by simp [hc, he]
          simp [execFilterWithIndex, this]
      · have : (i.cols == s.cols && s.eligible) = false := by simp [hc]
        simp [execFilterWithIndex, this]

theorem concrete_regression :
    chosenExact.path = .pointLookup spec ∧ chosenExact.estimatedCost <
      estimateAccessCost {} 1000 2 p .fullScan ∧
    chosenScan.path = .fullScan ∧ chosenMissing.path = .fullScan ∧
    chosenEmpty.path = .fullScan ∧
    idx.pointScan spec = expected ∧
    idx.pointScan spec = rows.filter (test p) ∧
    (selectAccessPath {} caps 1000 2 p).estimatedCost ≤
      estimateAccessCost {} 1000 2 p .fullScan := by decide

#guard chosenExact.path == .pointLookup spec
#guard chosenExact.estimatedCost < estimateAccessCost {} 1000 2 p .fullScan
#guard chosenScan.path == .fullScan
#guard chosenMissing.path == .fullScan
#guard chosenEmpty.path == .fullScan
#guard idx.pointScan spec == expected
#guard idx.pointScan spec == rows.filter (test p)
#guard execFilterWithIndex chosenExact.path (some idx) p rows == expected
#guard execFilterWithIndex chosenScan.path (some idx) p rows == rows.filter (test p)
#guard execFilterWithIndex chosenExact.path none p rows == rows.filter (test p)
#guard execFilterWithIndex chosenExact.path (some idx) (.eq (.col 0) (.lit 7)) rows ==
    rows.filter (test (.eq (.col 0) (.lit 7)))
#guard extractPointLookup (.eq (.col 0) (.lit .null)) |>.keys.isEmpty

set_option maxHeartbeats 4000000 in
theorem sound :
    "access.index-scan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (q : Pred) (t : Table), (extractPointLookup q).eligible = true →
      (EquiIndex.build (extractPointLookup q).cols t).pointScan
        (extractPointLookup q) = t.filter (test q)) ∧
    (∀ (path : AccessPath) (prebuilt : Option EquiIndex) (q : Pred) (t : Table),
      (prebuilt = some idx → path = .pointLookup (extractPointLookup q) →
        idx.cols = (extractPointLookup q).cols ∧ (extractPointLookup q).eligible = true) →
      execFilterWithIndex path prebuilt q t = t.filter (test q)) ∧
    (∀ (w : Weights) (c : AccessCapabilities) (n k : Nat) (q : Pred),
      (selectAccessPath w c n k q).estimatedCost ≤
        estimateAccessCost w n k q .fullScan c.prices c.rowBytes c.pageBytes ∧
      ((extractPointLookup q).eligible && c.hasIndex (extractPointLookup q).cols) →
      (selectAccessPath w c n k q).estimatedCost ≤
        estimateAccessCost w n k q (.pointLookup (extractPointLookup q))
          c.prices c.rowBytes c.pageBytes) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult (o := {}) q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, point_lookup_sound, ?_, ?_, ?_⟩
  · intro path prebuilt q t h
    exact exec_sound path prebuilt q t h
  · intro w c n k q
    simpa [selectAccessPath] using selectAccessPath_optimal w c n k q
  · intro q r db backend hd
    refine ⟨rfl, r.execute_correct db backend, r.execute_typed hd backend⟩

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 20 },
    registry := standardRegistry }

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := ⟨[.filter p (.scan "orders")], [0]⟩,
    sources := fun _ => some [.number, .number], strategy,
    disabled := ["filter.push"] }

private def db : DB := fun _ => rows

set_option maxHeartbeats 4000000 in
#guard Id.run do
  let some r := opt.optimize (request .exact) | return false
  return r.plan.validate (request .exact).sources ==
      (request .exact).plan.validate (request .exact).sources &&
    r.execute db indexExecution == (request .exact).plan.eval db &&
    idx.pointScan spec == expected

#guard idx.pointScan spec == expected
#guard rows.filter (test p) == expected
#guard selectedRows := idx.pointScan spec

def evidence : Evidence :=
  ⟨"access.index-scan", ``extractPointLookup, ``sound, ``selectAccessPath, ``concrete_regression,
   "Sargable equality seek over a composite prefix with NULL and non-selected tuples; cost fallback and verified execution"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessIndexScan
