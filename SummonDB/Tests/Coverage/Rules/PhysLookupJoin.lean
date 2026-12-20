import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysLookupJoin
open DAG Verification Physical

/-!
## phys.lookup-join: replicated dimension table lookup join

Witness for the index-lookup fast path of the physical inner-join selector.
The right side is a fully replicated dimension table carrying a resident
primary-key index; the left side is a repeated-root scan of local fact rows.

The witness exercises `selectInnerJoin` directly (the production physical
selector), the `execInnerJoin` index-lookup fast path, and the real
`Optimizer.optimize` search with a verified `Execution.index` provider.
-/

/-- Left fact rows: repeated root probe, duplicate keys and a NULL key. -/
private def factRows : Table := [[1, 10], [.null, 20], [4, 30], [4, 40], [7, 50]]

/-- Replicated dimension table: duplicate PK row and a NULL key. -/
private def dimRows : Table := [[1, 100], [4, 400], [4, 401], [.null, 0]]

/-- Primary-key equi-join on `0 = 1`. -/
private def keyPred : Pred := .eq (.col 0) (.col 1)

private def factSchema : Schema := [.number, .number]
private def dimSchema : Schema := [.number, .number]
private def outSchema : Schema := [.number, .number, .number]

private def sources : Schemas := fun name =>
  if name == "fact" then some factSchema
  else if name == "dim" then some dimSchema
  else none

private def data : DB := fun name =>
  if name == "fact" then factRows
  else if name == "dim" then dimRows
  else []

/-- Graph: local fact scan joined to the resident dimension scan, root reuses
the fact scan (repeated root). -/
private def input : MultiRoot :=
  ⟨[.join .inner keyPred 0 1, .scan "fact", .scan "dim"], [0, 0, 2]⟩

/-- Capability gate advertising the resident PK index on the dimension. -/
private def caps : JoinCapabilities :=
  { hasRightIndex := fun cols => cols == [0] }

/-- The resident in-memory primary-key index of the replicated dimension. -/
private def residentIndex : EquiIndex := EquiIndex.build [0] dimRows

private def backend : Execution :=
  { index := fun name =>
      if name == "dim" then some ⟨residentIndex, EquiIndex.build_matches [0] dimRows⟩
      else none }

/-- Reference semantics: the same query as a nested-loop join, with the
repeated root preserved. -/
private def expected : Table := joinRows .inner keyPred factRows dimRows

private def expectedRoots : List Table := [expected, factRows, expected]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "phys.lookup-join" ∈ standardRegistry.rules.map (·.id) := by decide

theorem index_matches : residentIndex.Matches dimRows :=
  EquiIndex.build_matches [0] dimRows

/-- The selector picks the index-lookup algorithm when a resident right index
is advertised, and that the pick is no more expensive than the nested loop. -/
theorem selector (s : Schema) (l r : Nat) (p : Pred) :
    let spec := extractEquiSpec s.length p
    let chosen := selectInnerJoin caps s l r p
    chosen.algo ∈ [.nestedLoop, .hashIndex spec, .indexLookup spec] ∧
    chosen.estimatedCost ≤
      estimateInnerJoinCost {} l r p .nestedLoop caps.prices caps.sizing ∧
    (spec.eligible && caps.hasRightIndex spec.rightCols = true →
      chosen.estimatedCost ≤
        estimateInnerJoinCost {} l r p (.indexLookup spec) caps.prices caps.sizing) := by
  intro spec chosen
  refine ⟨selectInnerJoin_algo_mem {} caps s l r p, ?_, ?_⟩
  · exact selectInnerJoin_le {} caps s l r p
  · intro h
    exact (selectInnerJoin_optimal {} caps s l r p).2.2 h

/-- General soundness: the index-lookup fast path executes exactly as the
index-free nested-loop reference, on any conforming left table, and the
optimizer's result validates and preserves both semantics and root schemas. -/
theorem sound :
    "phys.lookup-join" ∈ standardRegistry.rules.map (·.id) ∧
    residentIndex.Matches dimRows ∧
    (∀ (s : Schema) (p : Pred) (left right : Table) (prebuilt : Option EquiIndex),
      (∀ idx, prebuilt = some idx → idx.Matches right) →
      execInnerJoin (.indexLookup (extractEquiSpec s.length p)) prebuilt p left right =
        joinRows .inner p left right) ∧
    (∀ (left : Table), left.all factSchema.accepts = true →
      execInnerJoin (.indexLookup (extractEquiSpec factSchema.length keyPred))
        (some residentIndex) keyPred left dimRows =
        left.flatMap (fun a => dimRows.filter (fun b => p.joinProbe keyPred a b))) ∧
    ∀ (o : Optimizer) (q : OptimizationRequest) (r : OptimizationResult o q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, index_matches, ?_, ?_, ?_⟩
  · intro s p left right prebuilt hIdx
    exact execInnerJoin_correct s.length p left right prebuilt hIdx
      (.indexLookup (extractEquiSpec s.length p)) (by simp)
  · intro left hAcc
    have hFast :
        execInnerJoin (.indexLookup (extractEquiSpec factSchema.length keyPred))
          (some residentIndex) keyPred left dimRows =
          residentIndex.probeInner (extractEquiSpec factSchema.length keyPred) left :=
      execInnerJoin_indexLookup_fastPath factSchema keyPred residentIndex left dimRows
        hAcc (by decide) (by decide)
    rw [hFast]
    exact EquiIndex.probeInner_eq_joinRows residentIndex factSchema.length keyPred
      left dimRows (by decide) index_matches
  · intro o q r db backend hdb
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hdb

/-- The production optimized request: one route, index provider on `dim`. -/
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    physicalDepth := if enabled then some 1 else some 0 }

private def opt : Optimizer :=
  { stats := { rows := fun n => if n == "dim" then 4 else 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := r.execute data backend
  return rows == expectedRoots &&
    r.execute data == input.eval data &&
    List.Forall₂ Table.Conforms rows r.input.schemas &&
    r.plan.validate sources == some [outSchema, factSchema, outSchema] &&
    (if enabled then
      (selectInnerJoin caps factSchema factRows.length dimRows.length keyPred).algo ==
        .indexLookup (extractEquiSpec factSchema.length keyPred)
     else true)

/-- Pinned regression: the selector's rewrite shape on the witness join, and
that the resident dimension index is the primary-key index. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (selectInnerJoin caps factSchema factRows.length dimRows.length keyPred).algo =
      .indexLookup (extractEquiSpec factSchema.length keyPred) ∧
    (extractEquiSpec factSchema.length keyPred).eligible = true ∧
    (extractEquiSpec factSchema.length keyPred).rightCols = [0] ∧
    execInnerJoin (.indexLookup (extractEquiSpec factSchema.length keyPred))
      (some residentIndex) keyPred factRows dimRows = expected ∧
    input.validate sources = some [outSchema, factSchema, outSchema] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard (selectInnerJoin caps factSchema factRows.length dimRows.length keyPred).algo ==
  .indexLookup (extractEquiSpec factSchema.length keyPred)
#guard execInnerJoin (.indexLookup (extractEquiSpec factSchema.length keyPred))
  (some residentIndex) keyPred factRows dimRows == expected
#guard expected == [[1, 10, 100], [.null, 20, 0], [4, 30, 400], [4, 30, 401],
  [4, 40, 400], [4, 40, 401], [7, 50, .null]]
#guard residentIndex.bucketCount == 0
#guard expectedRoots.length == 3

def evidence : Evidence :=
  ⟨"phys.lookup-join", ``selectInnerJoin, ``sound, ``Optimizer.optimize, ``regression,
   "Replicated dimension table primary-key lookup join on a repeated-root fact scan, with NULL and duplicate keys"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysLookupJoin
