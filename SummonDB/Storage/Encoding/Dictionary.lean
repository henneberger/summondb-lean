import SummonDB.Storage.Pruning.Ordering

namespace SummonDB.Storage

/-!
## Certified Dictionary-Encoded Column Execution

Covers `col.dict-filter`, `col.dict-agg`, `col.global-dict`, `col.dict-join`,
`col.vkey-join`, and `col.term-dict-facet-pushdown`:
- `DictCodec` with injective validity (`Nodup` and `.null ∉ entries`).
- `DictColumn` storing `Option Nat` codes (`none` = NULL, `some k` = `entries[k]`).
- Dictionary-level filter evaluation (`dictFilterMask_eq_map`): evaluates predicate
  once per dictionary entry instead of once per row.
- Dictionary-code grouping/counting (`dictCodeCount_eq_cellCount`) and global
  dictionary equi-join (`dictCode_eq_iff_cell_eq`).
-/

/-- Dictionary mapping integer codes `0 .. entries.length - 1` to non-NULL `Cell` values. -/
structure DictCodec where
  entries : List Cell
  deriving Repr, DecidableEq, Hashable

/-- Decode an integer code to its `Cell` value (out-of-range defaults to `.null`). -/
def DictCodec.decode (codec : DictCodec) (code : Nat) : Cell :=
  codec.entries[code]?.getD .null

/-- Decode an optional code (`none` = `.null`). -/
def DictCodec.decodeOpt (codec : DictCodec) : Option Nat → Cell
  | none => .null
  | some k => codec.decode k

/-- A dictionary is injective when all entries are distinct and none is `.null`. -/
def DictCodec.Injective (codec : DictCodec) : Prop :=
  codec.entries.Nodup ∧ .null ∉ codec.entries

/-- Computable check for `DictCodec.Injective`. -/
def DictCodec.checkInjective (codec : DictCodec) : Bool :=
  codec.entries.eraseDups == codec.entries && !codec.entries.contains .null

/-- Global dictionary equi-join law (`col.global-dict`, `col.dict-join`, `col.vkey-join`):
for an injective dictionary and in-bounds codes `k1, k2`, code equality is equivalent
to decoded cell equality (and decoded cells are non-NULL). -/
theorem DictCodec.decode_ne_null {codec : DictCodec} (hinj : codec.Injective)
    {k : Nat} (hk : k < codec.entries.length) :
    codec.decode k ≠ .null := by
  unfold decode
  rw [List.getElem?_eq_getElem hk]
  simp only [Option.getD_some]
  intro heq
  apply hinj.2
  rw [← heq]
  exact List.getElem_mem hk

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem DictCodec.decode_eq_iff {codec : DictCodec} (hinj : codec.Injective)
    {k1 k2 : Nat} (hk1 : k1 < codec.entries.length) (hk2 : k2 < codec.entries.length) :
    codec.decode k1 = codec.decode k2 ↔ k1 = k2 := by
  unfold decode
  rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
  simp only [Option.getD_some]
  exact ⟨nodup_getElem_inj hinj.1 hk1 hk2, fun h => by subst h; rfl⟩

theorem DictCodec.decodeOpt_eq_iff {codec : DictCodec} (hinj : codec.Injective)
    {c1 c2 : Option Nat}
    (hc1 : ∀ k, c1 = some k → k < codec.entries.length)
    (hc2 : ∀ k, c2 = some k → k < codec.entries.length) :
    codec.decodeOpt c1 = codec.decodeOpt c2 ↔ c1 = c2 := by
  cases c1 with
  | none =>
    cases c2 with
    | none => simp [decodeOpt]
    | some k2 =>
      simp only [decodeOpt]
      exact ⟨fun h => absurd h.symm (decode_ne_null hinj (hc2 k2 rfl)), fun h => by cases h⟩
  | some k1 =>
    cases c2 with
    | none =>
      simp only [decodeOpt]
      exact ⟨fun h => absurd h (decode_ne_null hinj (hc1 k1 rfl)), fun h => by cases h⟩
    | some k2 =>
      simp only [decodeOpt, Option.some.injEq]
      exact decode_eq_iff hinj (hc1 k1 rfl) (hc2 k2 rfl)

/-- A dictionary-encoded column. -/
structure DictColumn where
  codec : DictCodec
  codes : List (Option Nat)
  deriving Repr, DecidableEq, Hashable

/-- In-bounds validity: every non-NULL code indexes into `codec.entries`. -/
def DictColumn.ValidCodes (dc : DictColumn) : Prop :=
  ∀ c ∈ dc.codes, ∀ k, c = some k → k < dc.codec.entries.length

/-- Computable certificate check for `ValidCodes`. -/
def DictColumn.checkCodes (dc : DictColumn) : Bool :=
  dc.codes.all fun
    | none => true
    | some k => decide (k < dc.codec.entries.length)

theorem DictColumn.checkCodes_iff (dc : DictColumn) :
    dc.checkCodes = true ↔ dc.ValidCodes := by
  simp only [checkCodes, ValidCodes, List.all_eq_true]
  constructor
  · intro h c hc k hck
    subst hck
    simpa using h (some k) hc
  · intro h c hc
    cases c with
    | none => rfl
    | some k => simpa using h (some k) hc k rfl

/-- Decode the entire column to flat `Cell` values. -/
def DictColumn.decodeAll (dc : DictColumn) : List Cell :=
  dc.codes.map dc.codec.decodeOpt

/-- Dictionary-level expression evaluation (`col.dict-filter`):
evaluates `f` once per dictionary entry and once for `.null`, then maps codes
through the resulting boolean lookup table without decoding rows. -/
def DictColumn.mapCodes {α : Type} (dc : DictColumn) (f : Cell → α) : List α :=
  let dictMask := dc.codec.entries.map f
  let nullMatch := f .null
  dc.codes.map fun
    | none => nullMatch
    | some k => dictMask[k]?.getD nullMatch

theorem DictColumn.mapCodes_eq_map {α : Type} (dc : DictColumn) (f : Cell → α)
    (hvalid : dc.ValidCodes) :
    dc.mapCodes f = dc.decodeAll.map f := by
  unfold mapCodes decodeAll
  rw [List.map_map]
  apply List.map_congr_left
  intro c hc
  cases c with
  | none => rfl
  | some k =>
    have hk : k < dc.codec.entries.length := hvalid (some k) hc k rfl
    have hk' : k < (dc.codec.entries.map f).length := by simpa using hk
    simp only [Function.comp_apply, DictCodec.decodeOpt, DictCodec.decode]
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', List.getElem_map]
    rfl

abbrev DictColumn.filterMask (dc : DictColumn) (f : Cell → Bool) := dc.mapCodes f

theorem DictColumn.filterMask_eq_map (dc : DictColumn) (f : Cell → Bool)
    (hvalid : dc.ValidCodes) : dc.filterMask f = dc.decodeAll.map f :=
  dc.mapCodes_eq_map f hvalid

/-- Dictionary-code count (`col.dict-agg`, `col.term-dict-facet-pushdown`):
counts occurrences of code `some k` directly on integer codes before decoding. -/
def DictColumn.countCode (dc : DictColumn) (k : Nat) : Nat :=
  dc.codes.countP (· == some k)

theorem DictColumn.countCode_eq_countCell (dc : DictColumn)
    (hinj : dc.codec.Injective) (hvalid : dc.ValidCodes)
    {k : Nat} (hk : k < dc.codec.entries.length) :
    dc.countCode k = dc.decodeAll.countP (· == dc.codec.decode k) := by
  unfold countCode decodeAll
  rw [List.countP_map]
  apply List.countP_congr
  intro c hc
  simp only [Function.comp_apply, beq_iff_eq]
  have hiff := DictCodec.decodeOpt_eq_iff hinj (c1 := c) (c2 := some k)
    (fun m hm => hvalid c hc m hm)
    (fun m hm => by cases hm; exact hk)
  exact hiff.symm

/-- Build a `DictColumn` from a flat list of `Cell`s, preserving exact values
with an injective dictionary (`Nodup`, `.null ∉ entries`). -/
def DictColumn.ofCells (cells : List Cell) : DictColumn :=
  let entries := (cells.filter (· != .null)).eraseDups
  let codes := cells.map fun v =>
    if v == .null then none else entries.idxOf? v
  { codec := ⟨entries⟩, codes := codes }

end SummonDB.Storage
