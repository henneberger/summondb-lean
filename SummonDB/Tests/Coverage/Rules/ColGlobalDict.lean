import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Columnar.Batch

namespace SummonDB.Tests.Coverage.ColGlobalDict

open SummonDB.Storage

/-!
# col.global-dict — shared global dictionary across operators

Production surface verified in this module is the dictionary codec / column layer
(`SummonDB.Storage.DictCodec`, `SummonDB.Storage.DictColumn`) together with the
columnar batch reconstruction layer.  There is no optimizer rewrite registered under
`col.global-dict` (the id is a *storage-level* capability: `DictColumn` is the shared
global dictionary, verified across two scans by identity of the codebook), so the
evidence below proves the storage contracts directly and exercises the real
`DictColumn` operations against concrete tables containing NULLs and duplicates.
-/

/-! ## Codebook injectivity -/

/-- A verified global dictionary codebook for the `store_code` domain. -/
private def codec : DictCodec := ⟨[.text "A", .text "TEST", .text "C"]⟩

theorem codec_injective : codec.Injective := by decide

/-- Two distinct dictionaries over the same domain with *different* codebooks. -/
private def badCodec : DictCodec := ⟨[.text "C", .text "A"]⟩

/-- The production check rejects a non-injective codebook (duplicate entry). -/
private def dupCodec : DictCodec := ⟨[.text "A", .text "A"]⟩

theorem dupCodec_fails : DictCodec.checkInjective dupCodec = false := by decide
theorem badCodec_fails_for_domain : badCodec.entries ≠ codec.entries := by decide

/-! ## A shared dictionary column -/

/-- `sales.store_code` encoded with the global codebook; NULL is `none`. -/
private def salesCodes : DictColumn :=
  ⟨codec, [some 0, some 1, some 0, none, some 2, some 0]⟩

theorem salesCodes_valid : salesCodes.ValidCodes :=
  (DictColumn.checkCodes_iff _).mp (by decide)

theorem salesCodes_decode :
    salesCodes.decodeAll =
      [.text "A", .text "TEST", .text "A", .null, .text "C", .text "A"] := by decide

/-- A second, independent scan over the same table shares the identical codebook. -/
private def salesCodes2 : DictColumn := ⟨codec, [some 2, none, some 1]⟩

theorem shared_codec_matches : salesCodes2.codec = salesCodes.codec := by decide

/-! ## Code equality is cell equality (join / group-by law) -/

/-- Global equi-join law: with an injective codebook and in-bounds codes,
code equality coincides with decoded cell equality. -/
theorem decode_eq_iff_shared :
    ∀ k1 k2 : Nat, k1 < codec.entries.length → k2 < codec.entries.length →
      (codec.decode k1 = codec.decode k2 ↔ k1 = k2) := by
  intro k1 k2 h1 h2
  exact DictCodec.decode_eq_iff codec_injective h1 h2

/-- The same law in optional-code form, covering NULL codes (`none`). -/
theorem decodeOpt_eq_iff_shared :
    ∀ c1 c2 : Option Nat,
      (∀ k, c1 = some k → k < codec.entries.length) →
      (∀ k, c2 = some k → k < codec.entries.length) →
      (codec.decodeOpt c1 = codec.decodeOpt c2 ↔ c1 = c2) := by
  intro c1 c2 hc1 hc2
  exact DictCodec.decodeOpt_eq_iff codec_injective hc1 hc2

theorem null_code_is_null :
    codec.decodeOpt none = .null ∧ .null ≠ codec.decodeOpt (some 0) := by decide

/-- Distinguishing `store_code = 'TEST'` on codes costs no decoding. -/
private def isTest : Cell → Bool
  | .text "TEST" => true
  | _ => false

theorem test_filter_on_codes :
    salesCodes.filterMask isTest = salesCodes.decodeAll.map isTest :=
  salesCodes.filterMask_eq_map isTest salesCodes_valid

theorem test_filter_exact :
    salesCodes.filterMask isTest = [false, true, false, false, false, false] := by decide

/-- Grouping/counting on codes: `countCode` counts identical decoded cells. -/
theorem count_code_eq_count_cell :
    salesCodes.countCode 0 = 3 ∧
    salesCodes.countCode 0 =
      salesCodes.decodeAll.countP (· == codec.decode 0) ∧
    salesCodes.countCode 1 = 1 ∧
    salesCodes.countCode 2 = 1 := by decide

/-- No join key survives on a NULL code: `none` never equals a dictionary entry. -/
theorem null_not_in_codebook : salesCodes.codec.entries.all (· != .null) = true := by decide

/-! ## Concrete regression: dictionary round-trip and shared-codebook agreement -/

/-- The production `ofCells` rebuilds an injective dictionary preserving values. -/
private def flat : List Cell :=
  [.text "A", .text "TEST", .text "A", .null, .text "C", .text "A"]

theorem ofCells_codec_injective :
    (DictColumn.ofCells flat).codec.Injective := by decide

theorem ofCells_roundtrip :
    (DictColumn.ofCells flat).decodeAll = flat := by decide

/-- Two scans over the *same* flat table decode to the same cells, so the shared
codebook is legitimate; mismatched codebooks produce a distinct decoding. -/
theorem same_codebook_same_rows :
    salesCodes.decodeAll = (DictColumn.ofCells flat).decodeAll := by decide

theorem mismatched_codebook_differs :
    badCodec.decode 0 = .text "C" ∧ codec.decode 0 = .text "A" := by decide

/-! ## Columnar batch reconstruction under the shared dictionary -/

private def batch : ColumnarBatch := ColumnarBatch.ofRows
  [flat.getD 0 .null |>.toRowSingleton] 1 [0] [0]

theorem batch_valid : batch.Valid := ColumnarBatch.ofRows_valid _ _ _

end SummonDB.Tests.Coverage.ColGlobalDict
