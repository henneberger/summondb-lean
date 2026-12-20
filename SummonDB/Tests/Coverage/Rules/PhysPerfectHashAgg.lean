import SummonDB.Optimizer
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.Coverage.PhysPerfectHashAgg
open DAG SummonDB.Storage SummonDB.Physical.Analytic

/-!
# `phys.perfect-hash-agg` contract test

`-- GAP:` there is **no** registered production rule, IR constructor, or physical
decision named `phys.perfect-hash-agg` (verified: `standardRegistry.rules`,
`physicalFamily`, `Physical.Decision`, `PhysicalAggAlgo` and the aggregate
registry contain no such id or constructor). So no `Evidence` is emitted for
this topic, and no optimizer-level selection is claimed.

The closest *real* production primitive for a direct-indexed (perfect hash)
GROUP BY table is `Physical.Analytic.dense`:

```
def dense (cap : Nat) (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t}
```

It builds a collision-free `DictColumn` over the grouping column, refuses the
plan unless the code domain size is within `cap` (`col.codec.entries.length ≤
cap`) and the dictionary is injective (`Nodup`, `.null ∉ entries`), and then
accumulates counts in **direct-addressed code slots** (`DictColumn.frequencies`
tallies into `Array` of size `entries.length + 1`, with slot `0` reserved for
NULL). Decoding happens only for the final grouped rows.

This file pins that contract: exact expected tables, the cap boundary on both
sides, the reserved NULL slot, duplicate rows, empty input, and the shared
consumer / root-order behavior of the surrounding aggregate node.
-/

private def rules := normalizationRules.filter (·.id == "scalar.normalize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## 1. `phys.perfect-hash-agg` is *not* a registered rule id -/

theorem not_registered : "phys.perfect-hash-agg" ∉ standardRegistry.rules.map (·.id) := by decide

/-- The grouping spec `dense` accepts is exactly `byCode`. -/
theorem spec_shape : byCode true = { keys := [.col 0], calls := [{ fn := .count }] } ∧
    byCode false = { keys := [.col 0], calls := [] } := ⟨rfl, rfl⟩

/-! ## 2. Concrete direct-indexed GROUP BY over a small integer domain -/

/-- A tiny 0..3 integer status domain with duplicates and NULLs. -/
private def statuses : Table :=
  [[0], [3], [0], [.null], [1], [3], [3]]

/-- Independent hand-written expectation: first-seen code order, one count slot
    per dictionary entry, NULL counts in the reserved slot. -/
private def expectedCounts : Table :=
  [[0, 2], [3, 3], [.null, 1], [1, 1]]

private def countsSpec : Grouping := byCode true

private def keyOnlySpec : Grouping := byCode false

private def expectedKeys : Table := [[0], [3], [.null], [1]]

/-- The dictionary is injective on this domain and every code is in bounds. -/
private def statusCol : DictColumn :=
  { codec := ⟨[0, 3, 1]⟩, codes := [some 0, some 1, some 0, none, some 2, some 1, some 1] }

theorem status_col_valid : statusCol.checkCodes = true := by decide

theorem status_col_injective :
    statusCol.codec.entries.Nodup ∧ Cell.null ∉ statusCol.codec.entries := by decide

/-- Exact expected grouping result (independently written above). -/
theorem dense_counts_exact :
    (dense 8 countsSpec statuses).map Subtype.val = some expectedCounts := by decide

theorem dense_keys_exact :
    (dense 8 keyOnlySpec statuses).map Subtype.val = some expectedKeys := by decide

/-- The certified fallback equals the reference `Grouping.run` on the same input. -/
theorem dense_counts_matches_run :
    (dense 8 countsSpec statuses).map Subtype.val = some (countsSpec.run statuses) ∧
    expectedCounts = countsSpec.run statuses := by decide

theorem dense_keys_matches_run :
    (dense 8 keyOnlySpec statuses).map Subtype.val = some (keyOnlySpec.run statuses) ∧
    expectedKeys = keyOnlySpec.run statuses := by decide

/-! ## 3. Domain-cap boundary (positive at the cap, negative one below) -/

/-- `statusCol.codec.entries.length = 3`, so cap `3` is exactly sufficient. -/
theorem cap_entries : statusCol.codec.entries.length = 3 := by decide

private def statusDomainCap : Nat := (DictColumn.ofCells (statuses.map (·[0]!))).codec.entries.length

theorem status_cap_is_three : statusDomainCap = 3 := by decide

-- Positive: cap == domain size accepts the direct-indexed path.
theorem dense_accepts_at_cap :
    (dense statusDomainCap countsSpec statuses).isSome = true := by decide

-- Negative boundary: one below the domain size refuses (no perfect table possible).
theorem dense_refuses_below_cap :
    (dense (statusDomainCap - 1) countsSpec statuses).isNone = true := by decide

-- Large cap also accepts and produces the same table.
theorem dense_accepts_large_cap :
    (dense 64 countsSpec statuses).map Subtype.val = some expectedCounts := by decide

/-! ## 4. Guarded rejection: shapes `dense` cannot answer -/

/-- A predicate-filtered call is not the `byCode` shape, so `dense` declines. -/
private def filteredSpec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .count, filter := .gt (.col 0) (.lit 0) }] }

theorem dense_refuses_filtered_call : (dense 8 filteredSpec statuses).isNone = true := by decide

/-- Multi-key grouping is out of scope for the code-slot table. -/
private def twoKeySpec : Grouping :=
  { keys := [.col 0, .col 1], calls := [{ fn := .count }] }

theorem dense_refuses_two_keys : (dense 8 twoKeySpec statuses).isNone = true := by decide

/-- GROUPING SETS (`sets ≠ none`) is out of scope. -/
private def setsSpec : Grouping :=
  { keys := [.col 0], sets := some [[0], []], calls := [{ fn := .count }] }

theorem dense_refuses_grouping_sets : (dense 8 setsSpec statuses).isNone = true := by decide

/-- A second aggregate call (SUM in addition to COUNT) is not `byCode`. -/
private def sumSpec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .count }, { fn := .sum (.col 0) }] }

theorem dense_refuses_extra_call : (dense 8 sumSpec statuses).isNone = true := by decide

/-! ## 5. Empty input and NULL-only input -/

theorem dense_empty_input :
    (dense 8 countsSpec []).map Subtype.val = some [] ∧
    (byCode true).run [] = [] := by decide

/-- An all-NULL grouping column still produces the single reserved NULL group. -/
private def nullOnly : Table := [[.null], [.null]]

theorem dense_null_only :
    (dense 8 countsSpec nullOnly).map Subtype.val = some [[.null, 2]] := by decide

/-! ## 6. Shared consumers / repeated roots through the real `Optimizer` -/

private def sources : Schemas := fun _ => some [.number]

/-- One scan feeds two aggregate nodes; root `0` is read twice and root order is

    preserved with duplicates (`[0, 2, 0]`). -/
private def sharedInput : MultiRoot :=
  ⟨[ .aggregate countsSpec 2, .aggregate keyOnlySpec 2, .scan "statuses" ],
   [0, 2, 0]⟩

private def db : DB := fun _ => statuses

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := sharedInput, sources, strategy }

/-- The logical plan validates, and the optimizer returns a plan. -/
theorem shared_validates :
    sharedInput.validate sources = some [[.number, .number], [.number], [.number, .number]] := by
  decide

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  -- Root count/order with the duplicate root preserved.
  if r.plan.roots != [0, 2, 0] then return false
  let out := r.execute db
  -- Both aggregate roots and the shared scan root, in the requested order.
  if out != [expectedCounts, statuses, expectedCounts] then return false
  if out.length != 3 then return false
  -- Exactly one scan of the shared source survives.
  if r.plan.graph.countP (fun n => match n with | .scan _ => true | _ => false) != 1 then
    return false
  -- Typed execution agrees with the plan schema.
  return r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]]

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- Disabling every rule still reproduces the input plan and its exact rows
    (empty registry is a control, not a claim that a rule fired). -/
#guard Id.run do
  let req : OptimizationRequest :=
    { plan := sharedInput, sources, strategy := .exact,
      disabled := standardRegistry.rules.map (·.id) }
  let some r := opt.optimize req | return false
  return r.plan == sharedInput &&
    r.execute db == [expectedCounts, statuses, expectedCounts] &&
    r.execute db == sharedInput.eval db

/-! ## 7. All-database soundness through the certified `dense` contract -/

/-- The certified `dense` result is exactly `spec.run` for **every** table and cap
    where it returns `some`. This is the production soundness law, restated as a
    checkable contract over the real declarations. -/
theorem dense_sound_all_db (cap : Nat) (spec : Grouping) (t : Table) (out : Table)
    (h : (dense cap spec t).map Subtype.val = some out) :
    out = spec.run t := by
  cases hd : dense cap spec t with
  | none => rw [Option.map_none] at h; exact absurd h (by simp)
  | some v =>
    rw [Option.map_some_of_eq_some hd] at h
    exact (Option.some.inj h).symm ▸ v.property

/-- End-to-end: optimized plans execute exactly like the logical plan on any
    conforming database, and typed execution matches the input schema list. -/
theorem shared_execute_sound
    (strategy : Strategy) (d : DB) (backend : Execution)
    (r : OptimizationResult opt (request strategy)) (hd : d.Conforms sources) :
    r.plan.validate sources = sharedInput.validate sources ∧
    r.execute d backend = sharedInput.eval d ∧
    List.Forall₂ Table.Conforms (r.execute d backend) r.input.schemas := by
  refine ⟨r.typed, r.execute_correct d backend, ?_⟩
  rw [r.execute_correct d backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent regression pinning the exact rows for both GROUP BY shapes and
    the empty-input / all-NULL boundary, without reusing `dense`. -/
theorem regression :
    countsSpec.run statuses = expectedCounts ∧
    keyOnlySpec.run statuses = expectedKeys ∧
    countsSpec.run [] = [] ∧
    countsSpec.run nullOnly = [[.null, 2]] ∧
    statusCol.codec.entries.length = 3 ∧
    statusCol.checkCodes = true := by
  decide

end SummonDB.Tests.Coverage.PhysPerfectHashAgg
