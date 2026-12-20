import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysLookupJoin
open DAG Verification Physical

/-!
## phys.lookup-join: replicated dimension table lookup join

-- GAP: `phys.lookup-join` is a *physical* planning topic and has no logical rule ID in
-- `standardRegistry.rules`; there is no `phys.lookup-join` rule to register or disable.
-- The production realisation of the topic is `Physical.realize`, which picks
-- `.indexLookup` exactly when a verified resident index (`EquiIndex` whose `cols` match the
-- extracted right key columns, carried as a proof-carrying `IndexProvider` on `Execution.index`)
-- is available; `Physical.plan`/`Physical.runNodeWithIndex` then probe it without rebuilding a
-- hash table. This test therefore exercises that real primitive directly (plus
-- `selectInnerJoin`/`execInnerJoin`) and the actual `Optimizer.optimize` search on a
-- repeated-root plan, and omits `Evidence` for the unsupported registration scope.

The witness: a replicated dimension table `dim` carrying a resident primary-key index,
repeatedly probed by local fact partitions, with repeated roots, duplicate keys and NULL keys.
-/

/-- Fact partitions: duplicate keys, a NULL key, and an unmatched key (`7`). -/
private def factRows : Table := [[1, 10], [.null, 20], [4, 30], [4, 40], [7, 50]]

/-- Replicated dimension table with a duplicate primary key and a NULL key. -/
private def dimRows : Table := [[1, 100], [4, 400], [4, 401], [.null, 0]]

/-- Equi-join on `fact.c0 = dim.c0`. -/
private def keyPred : Pred := .eq (.col 0) (.col 2)

private def factSchema : Schema := [.number, .number]
private def dimSchema : Schema := [.number, .number]
private def outSchema : Schema := [.number, .number, .number, .number]

private def sources : Schemas := fun name =>
  if name == "fact" then some factSchema
  else if name == "dim" then some dimSchema
  else none

private def data : DB := fun name =>
  if name == "fact" then factRows
  else if name == "dim" then dimRows
  else []

/-- Graph: local fact scan joined to the resident dimension scan; roots repeat node 0 and 2. -/
private def input : MultiRoot :=
  ⟨[.join .inner keyPred 0 1, .scan "fact", .scan "dim"], [0, 2, 0]⟩

/-- The resident primary-key index of the replicated dimension (columns `[0]`). -/
private def residentIndex : EquiIndex := EquiIndex.build [0] dimRows

/-- Proof-carrying index provider: only `dimRows` has a resident index. -/
private def backend : Execution :=
  { index := fun rows =>
      if h : rows = dimRows then
        some ⟨residentIndex, h ▸ EquiIndex.build_matches [0] dimRows⟩
      else none }

/-- Distinct, independently written expected table: fact order preserved, bucket order kept,
NULL keys never match, `7` drops out of the inner join. -/
private def expected : Table :=
  [[1, 10, 1, 100], [4, 30, 4, 400], [4, 30, 4, 401],
   [4, 40, 4, 400], [4, 40, 4, 401]]

/-- Expected per-root outputs: root 0 = join, root 2 = dim scan, root 0 again. -/
private def expectedRoots : List Table := [expected, dimRows, expected]

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := standardRegistry.rules.map (·.id),
    physicalDepth := some 1 }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }, registry := standardRegistry }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem registration_scope :
    ¬ ("phys.lookup-join" ∈ standardRegistry.rules.map (·.id)) ∧
    residentIndex.Matches dimRows ∧
    (extractEquiSpec factSchema.length keyPred).rightCols = [0] ∧
    (extractEquiSpec factSchema.length keyPred).eligible = true := by
  exact ⟨by decide +kernel, EquiIndex.build_matches [0] dimRows, by decide +kernel, by decide +kernel⟩

/-- The physical selector publishes a cost no worse than the nested loop, and the
index-lookup branch is the chosen one for this witness. -/
theorem selector :
    let spec := extractEquiSpec factSchema.length keyPred
    let cand := selectInnerJoin {} { hasRightIndex := fun cols => cols == [0] }
      factSchema factRows.length dimRows.length keyPred
    cand.algo = .indexLookup spec ∧
    cand.estimatedCost ≤
      estimateInnerJoinCost {} factRows.length dimRows.length keyPred .nestedLoop := by
  have hle := selectInnerJoin_le {} { hasRightIndex := fun cols => cols == [0] }
    factSchema factRows.length dimRows.length keyPred
  exact ⟨by decide +kernel, hle⟩

/-- Lookup fast path: on a schema-conforming replicated dimension with a matching resident
index, `realize` selects `.indexLookup` and `execInnerJoin` probes the resident index
without rebuilding, and the result equals the nested-loop inner-join reference. -/
theorem lookup_sound :
    let spec := extractEquiSpec factSchema.length keyPred
    residentIndex.Matches dimRows ∧
    realize spec (some residentIndex) none 4 = .indexLookup spec ∧
    execInnerJoin (realize spec (some residentIndex) none 4)
        (some residentIndex) keyPred factRows dimRows =
      residentIndex.probeInner spec factRows ∧
    execInnerJoin (realize spec (some residentIndex) none 4)
        (some residentIndex) keyPred factRows dimRows =
      joinRows .inner keyPred factRows dimRows ∧
    -- Negative boundary: with no resident index and no build budget the selector keeps the
    -- nested-loop join, and a wrong-column resident index is refused by `realize`.
    realize spec none (some 0) 4 = .nestedLoop ∧
    realize spec (some (EquiIndex.build [1] dimRows)) (some 0) 4 = .nestedLoop ∧
    -- Empty fact side and empty dimension side both yield empty output.
    execInnerJoin (.indexLookup spec) (some residentIndex) keyPred [] dimRows = [] ∧
    execInnerJoin (.indexLookup spec) (some (EquiIndex.build [0] [])) keyPred factRows [] = [] := by
  dsimp only
  have hreal :
      realize (extractEquiSpec factSchema.length keyPred) (some residentIndex) none 4 =
        .indexLookup (extractEquiSpec factSchema.length keyPred) := by decide +kernel
  refine ⟨EquiIndex.build_matches [0] dimRows, hreal, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_⟩
  · rw [hreal]
    exact execInnerJoin_indexLookup_fastPath factSchema keyPred residentIndex factRows dimRows
      (by decide +kernel) (by decide +kernel) rfl
  · exact execInnerJoin_correct factSchema.length keyPred factRows dimRows (some residentIndex)
      (fun idx h => by
        cases h; exact EquiIndex.build_matches [0] dimRows)
      _ (by rw [hreal]; simp)
  · rw [execInnerJoin_correct factSchema.length keyPred factRows [] (some (EquiIndex.build [0] []))
      (fun idx h => by cases h; exact EquiIndex.build_matches [0] []) _ (by simp)]
    simp [joinRows]

/-- The producer/consumer witness: `execEquiJoin` equals the exact nested-loop join on both a
resident index and the no-index fallback, so the physical rewrite never changes results. -/
theorem node_probe_sound (kind : JoinKind) (idx : Option EquiIndex) (cap : Option Nat)
    (hidx : ∀ x, idx = some x → x.Matches dimRows) :
    execEquiJoin kind
        (realize (extractEquiSpec factSchema.length keyPred) idx cap dimRows.length)
        idx keyPred factRows dimRows =
      joinRows kind keyPred factRows dimRows :=
  execEquiJoin_correct kind factSchema.length keyPred factRows dimRows idx hidx _
    (by unfold realize; repeat (first | split | simp))

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let rows := r.execute data backend
  let plain := r.execute data
  return rows == expectedRoots &&
    plain == input.eval data &&
    r.plan == input &&
    r.plan.validate sources == some [outSchema, dimSchema, outSchema] &&
    r.cost == opt.objective input r.policy

-- A non-trivial probe ordering: with a resident index `realize` cannot fall back.
#guard (realize (extractEquiSpec factSchema.length keyPred) (some residentIndex) (some 0) 4) ==
  .indexLookup (extractEquiSpec factSchema.length keyPred)
#guard (realize (extractEquiSpec factSchema.length keyPred) none (some 0) 4) == .nestedLoop
#guard residentIndex.bucketCount == 2

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

end SummonDB.Tests.Coverage.PhysLookupJoin
