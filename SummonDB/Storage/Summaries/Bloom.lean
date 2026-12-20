import SummonDB.Storage.Pruning.Decisions

namespace SummonDB.Storage

/-!
## Certified Bloom / Membership Filter Column Summary

Covers `col.bloom-skip`, `col.striped-ef-token-filter`, and `col.strimps`:
- Two-hash bitset `BloomFilter` over `Cell` values.
- Computable `check` and semantic `Valid` invariant (`ofRows_valid`).
- Soundness of Bloom-based segment exclusion for `eq`, `notDistinct`, `and`, and `or`
  (`IN`-list disjunctions), with checked fallback on stale Bloom metadata.
-/

/-- Two-hash bitmask Bloom filter over non-NULL `Cell` values. -/
structure BloomFilter where
  numBits : Nat := 64
  mask : Nat := 0
  deriving Repr, DecidableEq, Hashable

/-- First hash slot for a cell in `[0, max numBits 1)`. -/
def BloomFilter.slot1 (numBits : Nat) (v : Cell) : Nat :=
  (hash v).toNat % (max numBits 1)

/-- Second independent hash slot for a cell in `[0, max numBits 1)`. -/
def BloomFilter.slot2 (numBits : Nat) (v : Cell) : Nat :=
  ((hash v).toNat / 31 + 17) % (max numBits 1)

/-- Insert a cell into the Bloom filter (NULLs are ignored). -/
def BloomFilter.insert (bf : BloomFilter) (v : Cell) : BloomFilter :=
  if v == .null then
    bf
  else
    let s1 := BloomFilter.slot1 bf.numBits v
    let s2 := BloomFilter.slot2 bf.numBits v
    { bf with mask := bf.mask ||| (1 <<< s1) ||| (1 <<< s2) }

/-- Membership test: `false` certifies the cell is definitely absent; `true` means
the cell may be present (false positives allowed). -/
def BloomFilter.mayContain (bf : BloomFilter) (v : Cell) : Bool :=
  bf.mask.testBit (BloomFilter.slot1 bf.numBits v) &&
  bf.mask.testBit (BloomFilter.slot2 bf.numBits v)

/-- Build a Bloom filter for column `col` over `rows`. -/
def BloomFilter.ofRows (col : Nat) (rows : Table) (numBits : Nat := 64) : BloomFilter :=
  rows.foldl (fun bf r => bf.insert (Row.atCol r col)) { numBits := numBits, mask := 0 }

/-- Semantic validity invariant: every non-NULL cell in column `col` of `rows`
tests `true` under `bf.mayContain`. -/
def BloomFilter.Valid (col : Nat) (bf : BloomFilter) (rows : Table) : Prop :=
  ∀ r ∈ rows, Row.atCol r col ≠ .null → bf.mayContain (Row.atCol r col) = true

/-- Computable certificate check verifying `bf` is sound for column `col` of `rows`. -/
def BloomFilter.check (col : Nat) (bf : BloomFilter) (rows : Table) : Bool :=
  rows.all fun r => (Row.atCol r col == .null) || bf.mayContain (Row.atCol r col)

theorem BloomFilter.check_iff_valid (col : Nat) (bf : BloomFilter) (rows : Table) :
    bf.check col rows = true ↔ bf.Valid col rows := by
  simp only [check, Valid, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h r hr hnn
    rcases h r hr with hnull | hmc
    · exact absurd hnull hnn
    · exact hmc
  · intro h r hr
    by_cases hnull : Row.atCol r col = .null
    · exact Or.inl hnull
    · exact Or.inr (h r hr hnull)

private theorem testBit_lor_shiftLeft_self (m s : Nat) :
    (m ||| (1 <<< s)).testBit s = true := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp

private theorem testBit_lor_mono {m a k : Nat} (h : m.testBit k = true) :
    (m ||| a).testBit k = true := by
  rw [Nat.testBit_or, h]
  rfl

private theorem BloomFilter.mayContain_insert_self (bf : BloomFilter) {v : Cell}
    (hnn : v ≠ .null) :
    (bf.insert v).mayContain v = true := by
  unfold insert mayContain
  simp only [beq_iff_eq, hnn, ↓reduceIte]
  have h1 : ((bf.mask ||| (1 <<< slot1 bf.numBits v)) ||| (1 <<< slot2 bf.numBits v)).testBit
      (slot1 bf.numBits v) = true :=
    testBit_lor_mono (testBit_lor_shiftLeft_self bf.mask (slot1 bf.numBits v))
  have h2 : ((bf.mask ||| (1 <<< slot1 bf.numBits v)) ||| (1 <<< slot2 bf.numBits v)).testBit
      (slot2 bf.numBits v) = true :=
    testBit_lor_shiftLeft_self _ (slot2 bf.numBits v)
  simp [h1, h2]

private theorem BloomFilter.mayContain_insert_mono {bf : BloomFilter} {v w : Cell}
    (h : bf.mayContain w = true) :
    (bf.insert v).mayContain w = true := by
  unfold insert
  by_cases hnull : v = .null
  · simp only [beq_iff_eq, hnull, ↓reduceIte]; exact h
  · simp only [beq_iff_eq, hnull, ↓reduceIte]
    unfold mayContain at h ⊢
    have hp := Eq.mp (Bool.and_eq_true _ _) h
    have h1 := testBit_lor_mono (a := 1 <<< slot2 bf.numBits v)
      (testBit_lor_mono (a := 1 <<< slot1 bf.numBits v) hp.1)
    have h2 := testBit_lor_mono (a := 1 <<< slot2 bf.numBits v)
      (testBit_lor_mono (a := 1 <<< slot1 bf.numBits v) hp.2)
    simp [h1, h2]

private theorem BloomFilter.foldl_valid (col : Nat) (acc : BloomFilter) (seen rows : Table)
    (hseen : acc.Valid col seen) :
    (rows.foldl (fun bf r => bf.insert (Row.atCol r col)) acc).Valid col (rows ++ seen) := by
  induction rows generalizing acc seen with
  | nil => simpa using hseen
  | cons r rest ih =>
    simp only [List.foldl_cons]
    have hseen' : (acc.insert (Row.atCol r col)).Valid col (r :: seen) := by
      intro row hmem hnn
      rcases List.mem_cons.1 hmem with rfl | htail
      · exact mayContain_insert_self acc hnn
      · exact mayContain_insert_mono (hseen row htail hnn)
    have hres := ih (acc.insert (Row.atCol r col)) (r :: seen) hseen'
    intro row hmem hnn
    apply hres row _ hnn
    simp only [List.mem_append, List.mem_cons] at hmem ⊢
    rcases hmem with (rfl | hrest) | hseen_mem
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hrest
    · exact Or.inr (Or.inr hseen_mem)

theorem BloomFilter.ofRows_valid (col : Nat) (rows : Table) (numBits : Nat := 64) :
    (BloomFilter.ofRows col rows numBits).Valid col rows := by
  have hempty : ({ numBits := numBits, mask := 0 } : BloomFilter).Valid col [] := by
    intro r hr; cases hr
  simpa using foldl_valid col _ [] rows hempty

/-- A storage segment augmented with per-column Bloom filters alongside zone maps. -/
structure BloomSegment where
  seg : Segment
  blooms : List (Nat × BloomFilter) := []
  deriving Repr, DecidableEq, Hashable

def BloomSegment.bloom? (bs : BloomSegment) (col : Nat) : Option BloomFilter :=
  bs.blooms.lookup col

def BloomSegment.Valid (bs : BloomSegment) : Prop :=
  bs.seg.Valid ∧ ∀ entry ∈ bs.blooms, entry.2.Valid entry.1 bs.seg.rows

def BloomSegment.check (bs : BloomSegment) : Bool :=
  bs.seg.check && bs.blooms.all (fun entry => entry.2.check entry.1 bs.seg.rows)

theorem BloomSegment.check_iff_valid (bs : BloomSegment) :
    bs.check = true ↔ bs.Valid := by
  simp only [check, Valid, Bool.and_eq_true, List.all_eq_true,
    Segment.check_iff_valid, BloomFilter.check_iff_valid]

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.lookup] at h
    by_cases hk : k == k'
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have hkeq : k = k' := eq_of_beq hk
      subst hkeq; subst h
      exact List.mem_cons_self ..
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem BloomSegment.bloom?_valid {bs : BloomSegment} {col : Nat} {bf : BloomFilter}
    (hvalid : bs.Valid) (hbf : bs.bloom? col = some bf) :
    bf.Valid col bs.seg.rows :=
  hvalid.2 (col, bf) (mem_of_lookup_some hbf)

def BloomSegment.ofRows (rows : Table) (cols : List Nat) (byteSize : Nat := 0)
    (numBits : Nat := 64) : BloomSegment :=
  { seg := Segment.ofRows rows cols byteSize
    blooms := cols.map (fun c => (c, BloomFilter.ofRows c rows numBits)) }

theorem BloomSegment.ofRows_valid (rows : Table) (cols : List Nat) (byteSize : Nat := 0)
    (numBits : Nat := 64) :
    (BloomSegment.ofRows rows cols byteSize numBits).Valid := by
  refine ⟨Segment.ofRows_valid rows cols byteSize, ?_⟩
  intro entry hmem
  simp only [BloomSegment.ofRows, List.mem_map] at hmem
  rcases hmem with ⟨c, _, rfl⟩
  exact BloomFilter.ofRows_valid c rows numBits

/-- Bloom-assisted segment decision: checks Bloom membership for equality and
`notDistinct` (and composes over `and` / `or` so `IN`-list disjunctions can be skipped
when all values miss the Bloom filter), delegating to zone-map `decideSegment` otherwise. -/
def decideBloomSegment (bs : BloomSegment) : Pred → SegmentDecision
  | .eq (.col c) (.lit v) =>
    if v != .null then
      match bs.bloom? c with
      | some bf => if !bf.mayContain v then .skip else decideSegment bs.seg (.eq (.col c) (.lit v))
      | none => decideSegment bs.seg (.eq (.col c) (.lit v))
    else decideSegment bs.seg (.eq (.col c) (.lit v))
  | .eq (.lit v) (.col c) =>
    if v != .null then
      match bs.bloom? c with
      | some bf => if !bf.mayContain v then .skip else decideSegment bs.seg (.eq (.lit v) (.col c))
      | none => decideSegment bs.seg (.eq (.lit v) (.col c))
    else decideSegment bs.seg (.eq (.lit v) (.col c))
  | .notDistinct (.col c) (.lit v) =>
    if v != .null then
      match bs.bloom? c with
      | some bf =>
        if !bf.mayContain v then .skip else decideSegment bs.seg (.notDistinct (.col c) (.lit v))
      | none => decideSegment bs.seg (.notDistinct (.col c) (.lit v))
    else decideSegment bs.seg (.notDistinct (.col c) (.lit v))
  | .notDistinct (.lit v) (.col c) =>
    if v != .null then
      match bs.bloom? c with
      | some bf =>
        if !bf.mayContain v then .skip else decideSegment bs.seg (.notDistinct (.lit v) (.col c))
      | none => decideSegment bs.seg (.notDistinct (.lit v) (.col c))
    else decideSegment bs.seg (.notDistinct (.lit v) (.col c))
  | .and a b =>
    match decideBloomSegment bs a, decideBloomSegment bs b with
    | .skip, _ | _, .skip => .skip
    | .acceptAll, .acceptAll => .acceptAll
    | .acceptAll, .residual b' => .residual b'
    | .residual a', .acceptAll => .residual a'
    | .residual a', .residual b' => .residual (.and a' b')
  | .or a b =>
    match decideBloomSegment bs a, decideBloomSegment bs b with
    | .acceptAll, _ | _, .acceptAll => .acceptAll
    | .skip, .skip => .skip
    | .skip, .residual b' => .residual b'
    | .residual a', .skip => .residual a'
    | .residual a', .residual b' => .residual (.or a' b')
  | p => decideSegment bs.seg p

private theorem bloom_skip_eq_sound {bs : BloomSegment} (hvalid : bs.Valid)
    {c : Nat} {v : Cell} {bf : BloomFilter}
    (hbf : bs.bloom? c = some bf) (_hnn : v ≠ .null) (hmiss : bf.mayContain v = false) :
    ∀ r ∈ bs.seg.rows, test (.eq (.col c) (.lit v)) r = false := by
  have hv := bs.bloom?_valid hvalid hbf
  intro r hr
  cases ht : test (.eq (.col c) (.lit v)) r with
  | false => rfl
  | true =>
    have heq : Row.atCol r c ≠ .null ∧ Row.atCol r c = v := by
      have h1 := (accept_eq_true_iff _).1 ht
      exact (Pred.eq_spec r (.col c) (.lit v)).1 h1
    have hmc := hv r hr heq.1
    rw [heq.2, hmiss] at hmc
    cases hmc

private theorem bloom_skip_notDistinct_sound {bs : BloomSegment} (hvalid : bs.Valid)
    {c : Nat} {v : Cell} {bf : BloomFilter}
    (hbf : bs.bloom? c = some bf) (hnn : v ≠ .null) (hmiss : bf.mayContain v = false) :
    ∀ r ∈ bs.seg.rows, test (.notDistinct (.col c) (.lit v)) r = false := by
  have hv := bs.bloom?_valid hvalid hbf
  intro r hr
  cases ht : test (.notDistinct (.col c) (.lit v)) r with
  | false => rfl
  | true =>
    have heq : Row.atCol r c = v := (test_notDistinct_iff r (.col c) (.lit v)).1 ht
    have hnnr : Row.atCol r c ≠ .null := by rw [heq]; exact hnn
    have hmc := hv r hr hnnr
    rw [heq, hmiss] at hmc
    cases hmc

theorem decideBloomSegment_sound (bs : BloomSegment) (hvalid : bs.Valid) (p : Pred) :
    (decideBloomSegment bs p).Sound bs.seg.rows p := by
  induction p with
  | eq a b =>
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [decideBloomSegment]
        by_cases hnn : v ≠ .null
        · have hne : (v != .null) = true := by simp [hnn]
          simp only [hne, ↓reduceIte]
          cases hbf : bs.bloom? c with
          | none => exact decideSegment_sound bs.seg hvalid.1 _
          | some bf =>
            cases hmc : bf.mayContain v with
            | false =>
              simp only [hmc, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
              exact bloom_skip_eq_sound hvalid hbf hnn hmc
            | true =>
              simp only [hmc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact decideSegment_sound bs.seg hvalid.1 _
        · have hne : (v != .null) = false := by simp [Classical.not_not.1 hnn]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact decideSegment_sound bs.seg hvalid.1 _
      | _ => exact decideSegment_sound bs.seg hvalid.1 _
    | lit v =>
      cases b with
      | col c =>
        simp only [decideBloomSegment]
        by_cases hnn : v ≠ .null
        · have hne : (v != .null) = true := by simp [hnn]
          simp only [hne, ↓reduceIte]
          cases hbf : bs.bloom? c with
          | none => exact decideSegment_sound bs.seg hvalid.1 _
          | some bf =>
            cases hmc : bf.mayContain v with
            | false =>
              simp only [hmc, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              have h := bloom_skip_eq_sound hvalid hbf hnn hmc r hr
              rw [← h]
              simp only [test, Pred.eval, Cell.sqlEq, Expr.eval, Truth.accept]
              by_cases h1 : Row.atCol r c = .null
              · simp [h1]
              · simp only [h1, hnn, or_self, ↓reduceIte]
                by_cases heq : v = Row.atCol r c
                · simp [heq]
                · simp [heq, Ne.symm heq]
            | true =>
              simp only [hmc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact decideSegment_sound bs.seg hvalid.1 _
        · have hne : (v != .null) = false := by simp [Classical.not_not.1 hnn]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact decideSegment_sound bs.seg hvalid.1 _
      | _ => exact decideSegment_sound bs.seg hvalid.1 _
    | _ => exact decideSegment_sound bs.seg hvalid.1 _
  | notDistinct a b =>
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [decideBloomSegment]
        by_cases hnn : v ≠ .null
        · have hne : (v != .null) = true := by simp [hnn]
          simp only [hne, ↓reduceIte]
          cases hbf : bs.bloom? c with
          | none => exact decideSegment_sound bs.seg hvalid.1 _
          | some bf =>
            cases hmc : bf.mayContain v with
            | false =>
              simp only [hmc, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
              exact bloom_skip_notDistinct_sound hvalid hbf hnn hmc
            | true =>
              simp only [hmc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact decideSegment_sound bs.seg hvalid.1 _
        · have hne : (v != .null) = false := by simp [Classical.not_not.1 hnn]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact decideSegment_sound bs.seg hvalid.1 _
      | _ => exact decideSegment_sound bs.seg hvalid.1 _
    | lit v =>
      cases b with
      | col c =>
        simp only [decideBloomSegment]
        by_cases hnn : v ≠ .null
        · have hne : (v != .null) = true := by simp [hnn]
          simp only [hne, ↓reduceIte]
          cases hbf : bs.bloom? c with
          | none => exact decideSegment_sound bs.seg hvalid.1 _
          | some bf =>
            cases hmc : bf.mayContain v with
            | false =>
              simp only [hmc, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              have h := bloom_skip_notDistinct_sound hvalid hbf hnn hmc r hr
              rw [← h]
              simp only [test, Pred.eval, Expr.eval, Truth.accept]
              by_cases heq : v = Row.atCol r c
              · simp [heq]
              · simp [heq, Ne.symm heq]
            | true =>
              simp only [hmc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact decideSegment_sound bs.seg hvalid.1 _
        · have hne : (v != .null) = false := by simp [Classical.not_not.1 hnn]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact decideSegment_sound bs.seg hvalid.1 _
      | _ => exact decideSegment_sound bs.seg hvalid.1 _
    | _ => exact decideSegment_sound bs.seg hvalid.1 _
  | and a b iha ihb =>
    unfold decideBloomSegment
    cases ha : decideBloomSegment bs a <;> cases hb : decideBloomSegment bs b <;>
      rw [ha] at iha <;> rw [hb] at ihb
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
  | or a b iha ihb =>
    unfold decideBloomSegment
    cases ha : decideBloomSegment bs a <;> cases hb : decideBloomSegment bs b <;>
      rw [ha] at iha <;> rw [hb] at ihb
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [ihb r hr]
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [ihb r hr]
    · intro r hr; rw [test_or, test_or]; simp [iha r hr, ihb r hr]
  | const _ | unknown | isNull _ | gt _ _ | neg _ =>
    exact decideSegment_sound bs.seg hvalid.1 _

def scanBloomSegment (p : Pred) (bs : BloomSegment) : Table :=
  evalDecision bs.seg.rows (decideBloomSegment bs p)

def scanBloomSegmentChecked (p : Pred) (bs : BloomSegment) : Table :=
  if bs.check then scanBloomSegment p bs else bs.seg.rows.filter (test p)

theorem scanBloomSegment_eq_filter (p : Pred) (bs : BloomSegment) (hvalid : bs.Valid) :
    scanBloomSegment p bs = bs.seg.rows.filter (test p) :=
  evalDecision_eq_filter (decideBloomSegment_sound bs hvalid p)

theorem scanBloomSegmentChecked_eq_filter (p : Pred) (bs : BloomSegment) :
    scanBloomSegmentChecked p bs = bs.seg.rows.filter (test p) := by
  unfold scanBloomSegmentChecked
  split
  · rename_i hcheck
    exact scanBloomSegment_eq_filter p bs ((BloomSegment.check_iff_valid bs).1 hcheck)
  · rfl

end SummonDB.Storage
