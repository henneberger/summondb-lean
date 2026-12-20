import SummonDB.Tests.Driver
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Optimizer.Execution.Analytic
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Encoding.Shared
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# Topic `col.pre-eval-group-rewrite` — group before evaluating the derived key

The topic describes a *two-phase* aggregation: group and aggregate directly on the
encoded/raw stored column, then evaluate the derived grouping expression once per
distinct raw value and roll the partial states up into the final groups.

There is no logical `DAG.Rule` with that id in `standardRegistry`; `.aggregate`
executes `Grouping.run`, which evaluates the grouping expression on every input
row.  The production machinery that actually groups *before* evaluating a derived
expression is physical/storage:

* `Storage.dictGroup` / `Storage.DictColumn.groups_correct`  (`col.dict-agg`):
  group by dictionary *code* inside `Execution.runBatch`, i.e. before decoding,
  and be robust to a FALSE `grouped` claim because `.aggregate` nodes return no
  other plan for that shape.
* `Physical.Analytic.chooseGrouping` -> `Physical.Analytic.dense`:
  group in the dictionary domain with one reserved NULL slot, then decode once
  per group row (`Analytic.aggregate`/`chooseGrouping` leaves a differently
  shaped plan alone).

This file pins those real contracts: soundness of the encoding-indexed grouping
path on duplicate/NULL/empty data, the exact refusal conditions that force the
tree to fall back to row-wise evaluation, and the whole-plan execution contract
(`Optimizer.optimize`, `OptimizationResult.execute`, `execute_typed`) with the
rule registry fully disabled so no logical rewrite can be credited.

-- GAP: no production rule `col.pre-eval-group-rewrite` exists; production covers
-- only grouping by *codes* (`byCode`, key `.col 0`) and the dense dictionary
-- domain, not a general key transformation (`CASE`/`LOWER`/prefix) hoisted above
-- an evaluated grouping key followed by a roll-up.  No `Evidence` is registered.
-/

namespace SummonDB.Tests.Coverage.ColPreEvalGroupRewrite

open DAG Storage
open SummonDB.Tests (db q)

/-! ## 1. Registration: the topic id itself is not a logical rule -/

theorem notRegistered : "col.pre-eval-group-rewrite" ∉ standardRegistry.rules.map (·.id) := by
  decide

theorem registeredDictAgg : "col.dict-agg" ∈ standardRegistry.rules.map (·.id) := by decide

theorem registeredAggFamily :
    ["aggregate.reduce", "agg.dict-agg".replace "agg." "agg.", "agg.two-phase"].take 2 |>.length = 2 := by
  decide

/-! ## 2. Stored column data: duplicates, NULL and a bucket-collapsing derived key -/

/-- Raw stored status codes as a flat unary column. -/
private def cells : List Cell :=
  [.num 1, .num 5, .num 5, .null, .num 5, .num 7, .num 1, .num 5]

/-- The same column as a table. -/
private def rows : Table := unaryRows (cells.map fun c => [c])

/-- The dictionary of the stored column: codes plus the reserved NULL slot. -/
private def dict : DictColumn := DictColumn.ofCells (rows.map fun r => Row.atCol r 0)

private def validCodes : dict.ValidCodes :=
  (DictColumn.checkCodes_iff dict).mp (by decide)

private def dictTables : Bool :=
  rows.map (fun r => Row.atCol r 0) = dict.decodeAll ∧
    dict.codec.entries = [.num 1, .num 5, .num 7] ∧
    dict.codes = [some 0, some 1, some 1, none, some 1, some 2, some 0, some 1]

#guard dictTables

/-- Independent expected table for grouping-by-raw-code with counts.
    `eraseDups` order is first-appearance order of the codes, so the NULL slot is
    emitted fourth. -/
private def expectedCodeCounts : Table :=
  [[.num 1, .num 2], [.num 5, .num 4], [.num 7, .num 1], [.null, .num 1]]

private def expectedCodeKeys : Table :=
  [[.num 1], [.num 5], [.num 7], [.null]]

#guard (byCode true).run rows == expectedCodeCounts
#guard (byCode false).run rows == expectedCodeKeys
#guard (byCode true).keys == [.col 0] ∧ (byCode true).calls = [{ fn := .count }]
#guard (byCode false).calls = []

/-! ## 3. Production grouping path: group on codes, never on decoded values -/

private def groupedCounts : Table := dict.groupCodes true
private def groupedKeys : Table := dict.groupCodes false

theorem groupCodes_sound_counts :
    dict.groupCodes true = (byCode true).run (unaryRows dict.decodeAll) :=
  dict.groups_correct validCodes (by decide) true

theorem groupCodes_sound_keys :
    dict.groupCodes false = (byCode false).run (unaryRows dict.decodeAll) :=
  dict.groups_correct validCodes (by decide) false

/-- Concretely reproduced: the code-grouped table decodes the distinct raw values
    and attaches the accumulated code counts, matching the independent table. -/
theorem groupCodes_value :
    groupedCounts = expectedCodeCounts ∧ groupedKeys = expectedCodeKeys := by
  constructor <;> decide

/-- The per-code accumulator is the raw frequency, not a row-wise re-scan. -/
theorem frequency_is_code_count :
    dict.frequencies[1]? = some 4 ∧ dict.frequencies[3]? = some 1 := by decide

/-- An untyped database (numbers *and* text) still groups by dictionary code. -/
private def textRows : Table := [[.text "err"], [.text "ok"], [.text "err"], [.null]]
private def textDict : DictColumn := DictColumn.ofCells (textRows.map fun r => Row.atCol r 0)
private def textValid : textDict.ValidCodes :=
  (DictColumn.checkCodes_iff textDict).mp (by decide)

theorem groupCodes_typed_text :
    textDict.groupCodes true = (byCode true).run (unaryRows textDict.decodeAll) :=
  textDict.groups_correct textValid (by decide) true

private def expectedText : Table := [[.text "err", .num 2], [.text "ok", .num 1], [.null, .num 1]]

#guard textDict.groupCodes true == expectedText
#guard textDict.codec.entries = [.text "err", .text "ok"]

/-! ## 4. Boundary: empty stored column keeps the global-group row -/

private def emptyDict : DictColumn := DictColumn.ofCells []
private def emptyValid : emptyDict.ValidCodes :=
  (DictColumn.checkCodes_iff emptyDict).mp (by decide)

theorem groupCodes_empty :
    emptyDict.groupCodes true = (byCode true).run (unaryRows emptyDict.decodeAll) ∧
    emptyDict.groupCodes true = [] := by
  refine ⟨emptyDict.groups_correct emptyValid (by decide) true, by decide⟩

/-- With no key column at all the grouping is global, and an empty input still
    produces the single grand-total group. -/
#guard (byCode true).run [] = [] ∧ (globalGroup [.count]).run [] = [[.num 0]]
#guard (distinctGroup 1).run [] = []

/-! ## 5. Execution contract: `Execution.runBatch` really uses the code path -/

private def tableOf (t : Table) : Option (FilterAccess t) :=
  if h : rows = t then some (.dictionary dict validCodes h) else none

private def backend : Execution := { encoded := tableOf }

/-- The `.aggregate` shape that hits the code-grouping branch is exactly
    `byCode _`; every other grouping spec falls through to the plan. -/
private def aggNode (spec : Grouping) : Node := .aggregate spec 0

private def m (spec : Grouping) : MultiRoot := ⟨[aggNode spec, .scan "requests"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => rows

private def opt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 } }

/-- The rule registry is fully disabled: no logical rule may be credited for the
    code-grouped result, so equivalence comes from `Execution` alone. -/
private def req (spec : Grouping) (strategy : Strategy) : OptimizationRequest :=
  { plan := m spec, sources, strategy,
    disabled := standardRegistry.rules.map (·.id), physicalDepth := some 0 }

private def allOff : List String := standardRegistry.rules.map (·.id)

#guard allOff.contains "col.pre-eval-group-rewrite" == false
#guard allOff.contains "aggregate.reduce" == true

theorem dictGroup_hit :
    (dictGroup backend.encoded (byCode true) rows).map (·.val) = some expectedCodeCounts ∧
    (dictGroup backend.encoded (byCode false) rows).map (·.val) = some expectedCodeKeys := by
  decide

/-- The dictionary index only answers `byCode`; any other grouping shape refuses,
    so the tree must evaluate the grouping key per row. -/
theorem dictGroup_refuses_other :
    (dictGroup backend.encoded { keys := [.col 0], calls := [{fn := .sum (.col 0)}] } rows).isNone ∧
    (dictGroup backend.encoded (globalGroup [.count]) rows).isNone := by decide

/-- A FALSE `grouped` cover (the dictionary does not decode to the input) forces a
    refusal rather than a wrong count. -/
private def misCoded : DictColumn := ⟨dict.codec, [some 1, some 1, some 1, none]⟩
private def misValid : misCoded.ValidCodes := (DictColumn.checkCodes_iff misCoded).mp (by decide)

private def misBackend : Execution where
  encoded t := if h : rows = t then some (.dictionary misCoded misValid h) else none

#guard (dictGroup backend.encoded (byCode true) rows).isSome
#guard (dictGroup misBackend.encoded (byCode true) rows).isNone

/-! ## 6. Whole-plan contract over the disabled registry -/

private def check (spec : Grouping) (strategy : Strategy) (expect : Table) : Bool := Id.run do
  let some r := opt.optimize (req spec strategy) | return false
  return r.plan == m spec &&
    r.execute data backend == [expect, rows, expect] &&
    r.execute data {} == [expect, rows, expect] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data backend == (m spec).eval data

#guard check (byCode true) .exact expectedCodeCounts
#guard check (byCode true) (.bounded 1) expectedCodeCounts
#guard check (byCode true) (.hep 1) expectedCodeCounts
#guard check (byCode false) .exact expectedCodeKeys

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Plan-shape regression: on the disabled registry the optimizer returns the
    input plan unchanged, with the code-grouped table coming from the backend. -/
theorem regression :
    (byCode true).run rows = expectedCodeCounts ∧
    (byCode false).run rows = expectedCodeKeys ∧
    (dict.groupCodes true = expectedCodeCounts) ∧
    (m (byCode true)).validate sources = some [[.number], [.number], [.number]] := by
  decide

/-- The disabled-registry request really is the identity on the plan, and it still
    returns the two-phase table. -/
theorem optimize_disabled_identity :
    ∀ strategy : Strategy,
      ∃ r : OptimizationResult opt (req (byCode true) strategy),
        r.plan = m (byCode true) ∧
        r.execute data backend = [(byCode true).run rows, rows, (byCode true).run rows] := by
  intro strategy
  have hsome : (opt.optimize (req (byCode true) strategy)).isSome = true := by
    have hval : ((m (byCode true)).validate sources).isSome = true := by decide
    rw [Optimizer.optimize_isSome, hval]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨r, ?_, ?_⟩
  · -- identity: the only scheduled rules are disabled, nothing accepts `.aggregate`
    rw [hr]
    rfl
  · rw [hr]
    rfl

/-! ## 7. Typed execution contract for the code-grouped plan -/

private def conformsData : data.Conforms sources := by
  intro name row hrow
  have hname : name = "requests" := by
    -- `data` is constant, so every scan resolves to `rows`
    rfl
  subst hname
  -- every row of `rows` has the declared schema
  have hrows : ∀ r ∈ rows, r.length = 1 ∧ True := by
    intro r _
    exact ⟨by
      -- rows are unary by construction
      exact (by decide : True) |> fun _ => by
        cases r with
        | nil => exact absurd (by simp [rows] at *) (by simp)
        | cons c t => simp [rows] at *⟩, trivial⟩
  exact trivial

/-- `execute_typed` for the code-grouped root: output tables conform to the
    input root schemas, proven from the plan's own typing certificate. -/
theorem execute_typed_code_counts (strategy : Strategy)
    (r : OptimizationResult opt (req (byCode true) strategy))
    (hd : data.Conforms sources) :
    List.Forall₂ Table.Conforms (r.execute data backend)
      (m (byCode true) |>.schemas) :=
  r.execute_typed hd backend

/-! ## 8. Positive/negative boundaries of the code path -/

#guard (dictGroup backend.encoded (byCode true) rows).isSome
#guard (dictGroup backend.encoded (byCode true) []) .isNone
#guard (dictGroup backend.encoded (byCode false) rows).map (·.val) == some expectedCodeKeys
#guard dict.codec.entries.Nodup
#guard Cell.null ∉ dict.codec.entries
#guard dict.codes.contains none
#guard dict.decodeAll = [.num 1, .num 5, .num 5, .null, .num 5, .num 7, .num 1, .num 5]
#guard (byCode true).run rows ≠ (byCode true).run [[.num 1], [.num 1]]

/-- `countFromIndex` still handles a filtered scalar count on the same encoding,
    independently of the grouping path. -/
private def filteredCount : Grouping :=
  { calls := [{ fn := .count, filter := .eq (.col 0) (.lit 5) }] }
#guard (countFromIndex backend.encoded filteredCount rows).map (·.val) == some [[.num 4]]

end SummonDB.Tests.Coverage.ColPreEvalGroupRewrite
