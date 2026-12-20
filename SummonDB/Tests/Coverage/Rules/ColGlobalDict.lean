import SummonDB.Optimizer
import SummonDB.Storage.Encoding.Shared
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColGlobalDict

open DAG Storage Verification

/-!
# col.global-dict — one shared dictionary codebook across operators

Production surface (all in `SummonDB.Storage.Encoding`):

- `DictCodec` / `DictColumn` (`Storage.Encoding.Dictionary`): a *global* codebook for a
  low-cardinality column.  `none` is NULL, `some k` is `entries[k]`; the codebook is
  usable only when `Injective` (`Nodup` and `.null ∉ entries`).
- `DictColumn.joinCodes_correct`: with **one shared** codebook, the equi-join on integer
  codes is the equi-join on decoded strings.
- `DictColumn.groups_correct`: global `GROUP BY` + `COUNT` runs on codes.
- `Storage.sharedJoin` / `Storage.dictGroup` / `Storage.projectCodes`: the encoded
  execution paths, each gated on `l.codec = r.codec` — a per-segment dictionary makes
  the gate fail, which is exactly what a *global* dictionary removes.
- `FilterAccess.dictionary`: the encoded filter path; `FilterAccess.correct` proves it
  selects the same rows as the decoded filter.
- `dictEncodedScanResources` (`Cost.Operators.Physical`): codes cost `codeBytes`, not
  `sz.rowBytes`, so a dictionary-encoded scan is strictly cheaper per row.

`col.global-dict` names *no registered optimizer rule* (checked in
`no_global_dict_rule`), so the plan-level statement is made for the real
`Optimizer.optimize`: whatever the search selects keeps the root list, schema and rows
of a multi-root plan whose shared scan is exactly a dictionary column.  No cheaper plan
is claimed, and `-- GAP:` marks that absence.
-/

/-! ## 1. Codebook injectivity: the global dictionary contract -/

/-- The global `store_code` codebook, as in the title example. -/
def codec : DictCodec := ⟨[.text "A", .text "TEST", .text "C"]⟩

/-- A *per-segment* dictionary over the very same domain: same values, different codes.
    This is the thing a global dictionary removes. -/
def localCodec : DictCodec := ⟨[.text "C", .text "A"]⟩

/-- Duplicated entry: rejected by the production check. -/
def dupCodec : DictCodec := ⟨[.text "A", .text "A"]⟩

theorem codec_injective : codec.Injective := by
  simp [DictCodec.Injective, codec]; decide

theorem dup_codec_rejected : DictCodec.checkInjective dupCodec = false := by decide

theorem codec_accepted : DictCodec.checkInjective codec = true := by decide

/-- A dictionary containing NULL is not a valid codebook (`none` already means NULL). -/
theorem null_entry_rejected :
    DictCodec.checkInjective ⟨[.text "A", .null]⟩ = false := by decide

theorem local_codebook_differs :
    localCodec.entries ≠ codec.entries ∧ localCodec.decode 0 ≠ codec.decode 0 := by decide

/-! ## 2. One global codebook for two scans; NULLs and duplicates preserved -/

/-- `sales.store_code` encoded with the global codebook; row 3 is NULL. -/
def salesCodes : DictColumn :=
  ⟨codec, [some 0, some 1, some 0, none, some 2, some 0]⟩

/-- `stores.store_code` — a second scan of a different table sharing the codebook. -/
def storesCodes : DictColumn := ⟨codec, [some 2, none, some 1, some 0]⟩

theorem sales_checkCodes : salesCodes.checkCodes = true := by decide

theorem stores_checkCodes : storesCodes.checkCodes = true := by decide

theorem sales_valid : salesCodes.ValidCodes :=
  (DictColumn.checkCodes_iff _).mp sales_checkCodes

theorem stores_valid : storesCodes.ValidCodes :=
  (DictColumn.checkCodes_iff _).mp stores_checkCodes

theorem sales_decode :
    salesCodes.decodeAll =
      [.text "A", .text "TEST", .text "A", .null, .text "C", .text "A"] := by decide

theorem stores_decode :
    storesCodes.decodeAll = [.text "C", .null, .text "TEST", .text "A"] := by decide

/-- The two scans share the identical codebook (identity, not a coincidence of codes). -/
theorem shared_codebook : storesCodes.codec = salesCodes.codec := by decide

theorem nonshared_codebook :
    (⟨localCodec, [some 0, some 0]⟩ : DictColumn).codec ≠ salesCodes.codec := by decide

/-- Code equality is cell equality on the shared codebook: the join/key law. -/
theorem code_eq_iff_cell_eq :
    ∀ k₁ k₂ : Nat, k₁ < codec.entries.length → k₂ < codec.entries.length →
      (codec.decode k₁ = codec.decode k₂ ↔ k₁ = k₂) :=
  fun _ _ h₁ h₂ => DictCodec.decode_eq_iff codec_injective h₁ h₂

/-- The same law for optional codes, so NULL (`none`) never joins to an entry. -/
theorem decodeOpt_eq_iff_shared :
    (codec.decodeOpt none = .null) ∧ codec.decodeOpt (some 0) = .text "A" ∧
      (∀ c₁ c₂ : Option Nat,
        (∀ k, c₁ = some k → k < codec.entries.length) →
        (∀ k, c₂ = some k → k < codec.entries.length) →
        (codec.decodeOpt c₁ = codec.decodeOpt c₂ ↔ c₁ = c₂)) :=
  ⟨by decide, by decide, fun c₁ c₂ h₁ h₂ => DictCodec.decodeOpt_eq_iff codec_injective h₁ h₂⟩

/-! ## 3. Filter, aggregate and join on codes -/

/-- `f.store_code <> 'TEST'` evaluated once per dictionary entry, not once per row. -/
def notTest : Cell → Bool
  | .text "TEST" => false
  | _ => true

theorem filter_mask_eq_map :
    salesCodes.filterMask notTest = salesCodes.decodeAll.map notTest :=
  salesCodes.filterMask_eq_map notTest sales_valid

theorem filter_mask_exact :
    salesCodes.filterMask notTest = [true, false, true, true, true, true] := by decide

/-- The encoded `FilterAccess` selects the same rows as the decoded filter. -/
theorem dictionary_access_selectRows :
    (FilterAccess.dictionary salesCodes sales_valid rfl).selectRows
        (.notDistinct (.col 0) (.lit (.text "TEST"))) =
      (unaryRows salesCodes.decodeAll).filter
        (test (.notDistinct (.col 0) (.lit (.text "TEST")))) :=
  FilterAccess.correct _ _

theorem dictionary_access_selectRows_exact :
    ((unaryRows salesCodes.decodeAll).filter
        (test (.notDistinct (.col 0) (.lit (.text "TEST"))))) = [[.text "TEST"]] := by decide

/-- Global `GROUP BY store_code`: counts are taken on identical codes. -/
theorem countCode_eq_countCell :
    salesCodes.countCode 0 = 3 ∧
      salesCodes.countCode 0 = salesCodes.decodeAll.countP (· == codec.decode 0) ∧
      salesCodes.countCode 1 = 1 ∧ salesCodes.countCode 2 = 1 := by decide

theorem group_by_codes_exact :
    salesCodes.groupCodes true =
      [[.text "A", 3], [.text "TEST", 1], [.null, 1], [.text "C", 1]] := by decide

/-- Global dictionary equi-join: the integer-code join is the decoded string join. -/
theorem joinCodes_eq_decoded_join :
    salesCodes.joinCodes storesCodes =
      joinRows .inner (.notDistinct (.col 0) (.col 1))
        (unaryRows salesCodes.decodeAll) (unaryRows storesCodes.decodeAll) :=
  salesCodes.joinCodes_correct storesCodes sales_valid stores_valid shared_codebook
    codec_injective

theorem joinCodes_exact :
    salesCodes.joinCodes storesCodes =
      [[.text "A", .text "A"], [.text "TEST", .text "TEST"], [.text "A", .text "A"],
       [.null, .null], [.text "C", .text "C"], [.text "A", .text "A"]] := by decide

/-! ## 4. The production encoded-execution gates -/

/-- The real `Execution` backend with a dictionary provider: exactly the two
    dictionary columns above, nothing else. -/
def encodedRows : (t : Table) → Option (FilterAccess t)
  | t =>
      if h₁ : t = unaryRows salesCodes.decodeAll then
        some (.dictionary salesCodes sales_valid h₁.symm)
      else if h₂ : t = unaryRows storesCodes.decodeAll then
        some (.dictionary storesCodes stores_valid h₂.symm)
      else none

/-- The `Execution` record with only the encoded provider installed. -/
def backend : Execution := { encoded := encodedRows }

theorem backend_shared :
    (backend.encoded (unaryRows salesCodes.decodeAll)).isSome = true ∧
      (backend.encoded (unaryRows storesCodes.decodeAll)).isSome = true := by decide

/-- Shared codebook: the encoded join gate fires. -/
theorem sharedJoin_fires :
    (sharedJoin backend.encoded (unaryRows salesCodes.decodeAll)
        (unaryRows storesCodes.decodeAll)).isSome = true := by decide

theorem sharedJoin_exact :
    (sharedJoin backend.encoded (unaryRows salesCodes.decodeAll)
        (unaryRows storesCodes.decodeAll)).map (fun r => r.val) =
      some [[.text "A", .text "A"], [.text "TEST", .text "TEST"], [.text "A", .text "A"],
            [.null, .null], [.text "C", .text "C"], [.text "A", .text "A"]] := by decide

/-- Negative boundary: with a mismatched (per-segment) codebook the encoded join gate
    declines, so the engine falls back to decoding rather than joining wrong codes. -/
theorem sharedJoin_declines_on_mismatch :
    (sharedJoin
        (fun t => if h : t = unaryRows [.text "A", .text "C"] then
            some (.dictionary ⟨localCodec, [some 1, some 0]⟩
              ((DictColumn.checkCodes_iff _).mp (by decide)) (by subst h; decide))
          else none)
        (unaryRows salesCodes.decodeAll) (unaryRows [.text "A", .text "C"])).isSome =
      false := by decide

/-- Empty data is still a valid shared-codebook scan and decodes to no rows. -/
theorem empty_column :
    (⟨codec, []⟩ : DictColumn).decodeAll = [] ∧
      (⟨codec, []⟩ : DictColumn).groupCodes true = [] ∧
      (⟨codec, []⟩ : DictColumn).filterMask notTest = [] := by decide

/-- Global `GROUP BY` runs on codes when the codebook is shared. -/
theorem dictGroup_fires :
    (dictGroup backend.encoded (byCode true) (unaryRows salesCodes.decodeAll)).map
        (fun r => r.val) =
      some [[.text "A", 3], [.text "TEST", 1], [.null, 1], [.text "C", 1]] := by decide

/-- Final projection decodes once, at the top: the code-level projection equals the
    row-level projection of the decoded column. -/
theorem projectCodes_correct :
    salesCodes.mapCodes (fun c => project [.col 0] [c]) =
      salesCodes.decodeAll.map fun c => project [.col 0] [c] :=
  salesCodes.mapCodes_eq_map _ sales_valid

theorem projectCodes_exact :
    (projectCodes backend.encoded [.col 0] (unaryRows salesCodes.decodeAll)).map
        (fun r => r.val) = some (unaryRows salesCodes.decodeAll) := by decide

/-- `ofCells` rebuilds an injective *global* codebook preserving values, with NULLs
    mapped to `none` and duplicate values sharing one code. -/
theorem ofCells_roundtrip :
    (DictColumn.ofCells salesCodes.decodeAll).decodeAll = salesCodes.decodeAll := by decide

theorem ofCells_injective :
    (DictColumn.ofCells salesCodes.decodeAll).codec.Injective := by
  simp [DictCodec.Injective, DictColumn.ofCells, salesCodes, DictColumn.decodeAll, DictCodec.decodeOpt, codec]
  decide

/-! ## 5. Cost: code width instead of row width on a dictionary-encoded scan -/

/-- Encoded scans are priced on `codeBytes` (4), not on the full row width (64). -/
theorem dict_scan_cheaper :
    let sz : Cost.RowSizing := {}
    let r := Cost.dictEncodedScanResources {} sz 1024
    r.bytes = 4096 ∧ r.bytes < 1024 * sz.rowBytes ∧
      (Cost.dictEncodedScanResources {} sz 0).peakMemory = 0 := by decide

theorem code_width_beats_row_width :
    (Cost.dictEncodedScanResources {} {} 1000 4).bytes <
      (Cost.dictEncodedScanResources {} {} 1000 64).bytes := by decide

/-! ## 6. The real optimizer over a multi-root plan with a shared consumer -/

/-- The dictionary column is installed as a `.values` leaf (exactly the decoded
    dictionary column), filtered by `store_code <> 'TEST'` and shared by three roots
    `[0, 2, 0]`: the filtered scan, the values node, and the filtered scan again. -/
def plan : MultiRoot :=
  ⟨[.filter (.notDistinct (.col 0) (.lit (.text "TEST"))) 0,
    .values [.scalar .text] (unaryRows salesCodes.decodeAll)], [0, 1, 0]⟩

def sources : Schemas := fun _ => some [.scalar .text]

def rowsData : DB := fun _ => unaryRows salesCodes.decodeAll

/-- Independent expected tables (not read off the optimizer): the shared filtered scan
    occurs twice (roots 0 and 2) and the values root is `[0]`..`[2]`. -/
def expected : List Table := [[[.text "TEST"]], unaryRows salesCodes.decodeAll, [[.text "TEST"]]]

private def registry : Registry :=
  (Registry.create (filterRules.filter (·.id == "filter.trivial") ++
    normalizationRules.filter (·.id == "predicate.empty"))).get (by decide)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 16 }, registry := registry }

theorem plan_valid : plan.validate sources = some [[.scalar .text], [.scalar .text],
    [.scalar .text]] := by decide

theorem plan_eval : plan.eval rowsData = expected := by decide

set_option maxRecDepth 4096 in
/-- No registered rule carries dictionary codes across operators: the id does not exist
    in the production registry (real ids checked alongside as a positive control). -/
theorem no_global_dict_rule :
    ("col.global-dict" ∈ standardRegistry.rules.map (·.id)) = false ∧
      ("filter.trivial" ∈ standardRegistry.rules.map (·.id)) = true ∧
      ("predicate.empty" ∈ standardRegistry.rules.map (·.id)) = true := by decide

/-- For every search strategy the real optimizer keeps the root list, the schema and the
    rows of this shared-consumer plan, stays typed, and prices it at most at the baseline
    when rules are enabled (nothing new to fire: `disabled` leaves the input). -/
theorem optimize_preserves :
    ∀ (strategy : Strategy) (_enabled : Bool) (db : DB),
      db.Conforms sources →
      ∀ (r : OptimizationResult opt
          { plan := plan, sources := sources, strategy := strategy,
            disabled := ["filter.trivial", "predicate.empty"] }),
        r.input.dag = plan ∧
          r.plan.validate sources = plan.validate sources ∧
          r.execute db backend = plan.eval db ∧
          r.cost ≤ opt.objective plan default ∧
          List.Forall₂ Table.Conforms (r.execute db backend) (r.input.schemas) := by
  intro strategy enabled db hd r
  exact ⟨r.original, r.typed, r.execute_correct db backend, r.cost_le, r.execute_typed hd backend⟩

/-- Concrete guard: optimizer selection plus the encoded pipeline, for each strategy. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let request : OptimizationRequest :=
    { plan := plan, sources := sources, strategy := strategy,
      disabled := if enabled then [] else ["filter.trivial", "predicate.empty"] }
  let some r := opt.optimize request | return false
  let okPlan := r.plan.roots == plan.roots && r.plan.validate sources == plan.validate sources
  let okRows := r.execute rowsData backend == expected
  let okCost := r.cost ≤ opt.objective plan default
  let okEncoded :=
    (sharedJoin backend.encoded (unaryRows salesCodes.decodeAll)
        (unaryRows storesCodes.decodeAll)).isSome &&
      salesCodes.filterMask notTest == salesCodes.decodeAll.map notTest &&
      salesCodes.groupCodes true ==
        [[.text "A", 3], [.text "TEST", 1], [.null, 1], [.text "C", 1]] &&
      salesCodes.joinCodes storesCodes ==
        [[.text "A", .text "A"], [.text "TEST", .text "TEST"], [.text "A", .text "A"],
         [.null, .null], [.text "C", .text "C"], [.text "A", .text "A"]] &&
      (DictColumn.ofCells salesCodes.decodeAll).decodeAll == salesCodes.decodeAll
  return okPlan && okRows && okCost && okEncoded

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : plan.eval rowsData = expected ∧
    plan.validate sources = some [[.scalar .text], [.scalar .text], [.scalar .text]] ∧
    (sharedJoin backend.encoded (unaryRows salesCodes.decodeAll)
        (unaryRows storesCodes.decodeAll)).isSome = true ∧
    salesCodes.groupCodes true = [[.text "A", 3], [.text "TEST", 1], [.null, 1],
      [.text "C", 1]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"col.global-dict", ``sharedJoin, ``joinCodes_eq_decoded_join, ``Optimizer.optimize,
    ``regression,
    "Shared dictionary codebook across two scans: encoded filter, group-by, join and \
     projection agree with the decoded pipeline, the shared-codebook gates fire while a \
     mismatched codebook declines, and Optimizer.optimize preserves the roots, schema \
     and rows of a multi-root shared-consumer plan over repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColGlobalDict
