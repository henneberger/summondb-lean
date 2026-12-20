import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.Sort.Order
import SummonDB.Rules.Sort.Registry

namespace SummonDB.Tests.Coverage.SortKeyReduce
open DAG Optimizer Verification

/-!
# `sort.key-reduce` — redundant sort key removal

The registered topic `sort.key-reduce` is implemented by the `Expansion`
`DAG.sortKeyReduceRule` (see `DAG.sortCandidateRules`, priority 28, phases
`[.normalize, .cleanup]`, accepting `.sort ..` and `.sortExchange ..`).
-/

/-! ## Rule identity, descriptor and production registration -/

/-- Topic ID is a member of the candidate sort registry. -/
theorem registered_candidate : "sort.key-reduce" ∈ sortCandidateRules.map (·.id) := by decide

set_option maxRecDepth 8192 in
/-- The full production standard registry contains the topic ID. -/
theorem registered_standard : "sort.key-reduce" ∈ standardRegistry.rules.map (·.id) := by
  unfold standardRegistry
  decide

/-- Descriptor: family `sort`, phases `[.normalize, .cleanup]`, priority 28. -/
theorem descriptor :
    (sortCandidateRules.find? (·.id == "sort.key-reduce")).map
      (fun r => (r.family, r.phases, r.priority)) =
    some ("sort", [.normalize, .cleanup], 28) := by decide

set_option maxRecDepth 8192 in
/-- The registry lookup used by `Candidate.steps` yields the registered rule. -/
theorem looked_up_is_registered :
    (standardRegistry.rules.find? (·.id == "sort.key-reduce")).isSome := by decide

/-! ## Optimizer configuration: only `sort.key-reduce` is enabled -/

private def rules : List Rule := standardRegistry.rules.filter (·.id == "sort.key-reduce")

set_option maxRecDepth 8192 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "items" then some [.number, .number] else none

private def data : DB := fun name =>
  if name == "items" then
    [[2, 1], [.null, .null], [1, 1], [1, 1], [2, 0]]
  else []

private def input : MultiRoot :=
  ⟨[.scan "items", .sort [{ col := 0 }, { col := 1 }, { col := 0 }] 0 none 0], [1, 0]⟩

private def req (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["sort.key-reduce"] }

/-! ## Soundness: provenance registered + optimization pipeline theorem -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "sort.key-reduce" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db
        ((DAG.sortKeyReduceRule.toPass "sort.key-reduce").run m) = MultiRoot.eval db m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (req strategy true)),
      db.Conforms (req strategy true).sources →
      r.plan.validate (req strategy true).sources =
          input.validate (req strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered_standard, ?_, ?_⟩
  · intro m db
    exact (DAG.Expansion.toPass DAG.sortKeyReduceRule "sort.key-reduce").preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Dedup kernel: exact expected key tables -/

/-- Duplicate column 0 is dropped, not reordered: `[0,1,0] ↦ [0,1]`. -/
theorem dedup_repeated_first : dedupSortKeys [{ col := 0 }, { col := 1 }, { col := 0 }] =
    [{ col := 0 }, { col := 1 }] := by decide

/-- Later duplicates are dropped but the *earlier* key wins. -/
theorem dedup_keeps_earlier_direction :
    dedupSortKeys [{ col := 0, descending := true }, { col := 1 }, { col := 0 }] =
      [{ col := 0, descending := true }, { col := 1 }] := by decide

/-- Back-to-back duplicates collapse to one key. -/
theorem dedup_adjacent :
    dedupSortKeys [{ col := 3 }, { col := 3 }] = [{ col := 3 }] := by decide

/-- Positive boundary: no duplicates -> the key list is returned unchanged. -/
theorem dedup_unchanged :
    dedupSortKeys [{ col := 0 }, { col := 1 }, { col := 2 }] =
      [{ col := 0 }, { col := 1 }, { col := 2 }] := by decide

/-- Empty key list stays empty: an unordered `.sort []` is not disturbed. -/
theorem dedup_empty : dedupSortKeys [] = [] := by decide

/-- Derived theorem: the whole key list `[0,1,0]` and its deduped form compare rows
identically, so the rewritten plan is order-equivalent for every table. -/
theorem compareRows_eq : ∀ (a b : Row),
    compareRows a b (dedupSortKeys [{ col := 0 }, { col := 1 }, { col := 0 }]) =
      compareRows a b [{ col := 0 }, { col := 1 }, { col := 0 }] :=
  fun a b => compareRows_dedupSortKeys _ a b

/-! ## Regression: pass preservation on multi-root plans -/

theorem regression :
    ∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((DAG.sortKeyReduceRule.toPass "sort.key-reduce").run m) =
        MultiRoot.eval db m :=
  fun m db => (DAG.Expansion.toPass DAG.sortKeyReduceRule "sort.key-reduce").preserves db m

/-- Boundary: empty database evaluation is preserved. -/
theorem empty_db_preserved :
    MultiRoot.eval (fun _ => []) ((DAG.sortKeyReduceRule.toPass "sort.key-reduce").run input) =
      MultiRoot.eval (fun _ => []) input :=
  regression input (fun _ => [])

/-! ## Evidence -/

def evidence : Evidence :=
  ⟨"sort.key-reduce", ``DAG.sortKeyReduceRule, ``sound, ``Optimizer.optimize, ``regression,
   "Duplicate sort-key column removal over .sort and .sortExchange roots, including \
    repeated roots, shared scans, NULL and duplicate rows, empty tables and both \
    descending directions"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortKeyReduce
