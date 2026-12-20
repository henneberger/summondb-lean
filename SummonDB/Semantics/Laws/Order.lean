import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Field.Rat
import SummonDB.IR.Types.Schema
import SummonDB.Semantics.CellOrder
import SummonDB.Semantics.NullLaws
import SummonDB.Semantics.Observation

namespace SummonDB

/-!
# Compositional Order Contract and Top-K Slice Laws

Establishes the exact conditions under which `SortKey.compareRows`, `compareRows`,
and `orderRows` (`List.mergeSort`) form a total preorder, preserve `OrderModuloTies`,
upgrade `BagEq` to `ExactEq` under tie-uniqueness, and preserve sliced/top-k results
under boundary-local tie conditions.

Also records the minimal counterexamples showing why:
1. Untyped/heterogeneous cells break transitivity of `compareRows` (unlike a
   uniformly-ordered scalar domain).
2. Dropping tie-uniqueness or boundary-tie conditions breaks top-k preservation.
-/

/-- Domain-restricted three-way total preorder on a predicate `P`. -/
structure TotalPreorderOn {α : Type} (P : α → Prop) (cmp : α → α → Ordering) : Prop where
  swap : ∀ a b, P a → P b → cmp b a = (cmp a b).swap
  trans : ∀ a b c, P a → P b → P c → cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt

namespace TotalPreorderOn

variable {α : Type} {P : α → Prop} {cmp : α → α → Ordering}

theorem refl (h : TotalPreorderOn P cmp) {a : α} (ha : P a) : cmp a a = .eq := by
  have hs := h.swap a a ha ha
  cases hc : cmp a a <;> simp_all [Ordering.swap]

theorem gt_iff_lt (h : TotalPreorderOn P cmp) {a b : α} (ha : P a) (hb : P b) :
    cmp a b = .gt ↔ cmp b a = .lt := by
  rw [h.swap a b ha hb]
  cases cmp a b <;> simp [Ordering.swap]

theorem lt_of_lt_of_le (h : TotalPreorderOn P cmp) {a b c : α}
    (ha : P a) (hb : P b) (hc : P c)
    (hab : cmp a b = .lt) (hbc : cmp b c ≠ .gt) : cmp a c = .lt := by
  have hac := h.trans a b c ha hb hc (by simp [hab]) hbc
  cases hord : cmp a c with
  | lt => rfl
  | gt => exact absurd hord hac
  | eq =>
    have hca : cmp c a ≠ .gt := by rw [h.swap a c ha hc, hord]; simp [Ordering.swap]
    have hba := h.trans b c a hb hc ha hbc hca
    rw [h.swap a b ha hb, hab] at hba
    simp [Ordering.swap] at hba

theorem lt_of_le_of_lt (h : TotalPreorderOn P cmp) {a b c : α}
    (ha : P a) (hb : P b) (hc : P c)
    (hab : cmp a b ≠ .gt) (hbc : cmp b c = .lt) : cmp a c = .lt := by
  have hac := h.trans a b c ha hb hc hab (by simp [hbc])
  cases hord : cmp a c with
  | lt => rfl
  | gt => exact absurd hord hac
  | eq =>
    have hca : cmp c a ≠ .gt := by rw [h.swap a c ha hc, hord]; simp [Ordering.swap]
    have hcb := h.trans c a b hc ha hb hca hab
    rw [h.swap b c hb hc, hbc] at hcb
    simp [Ordering.swap] at hcb

theorem eq_trans (h : TotalPreorderOn P cmp) {a b c : α}
    (ha : P a) (hb : P b) (hc : P c)
    (hab : cmp a b = .eq) (hbc : cmp b c = .eq) : cmp a c = .eq := by
  have h1 := h.trans a b c ha hb hc (by simp [hab]) (by simp [hbc])
  have h2 := h.trans c b a hc hb ha
    (by rw [h.swap b c hb hc, hbc]; simp [Ordering.swap])
    (by rw [h.swap a b ha hb, hab]; simp [Ordering.swap])
  rw [h.swap a c ha hc] at h2
  cases hord : cmp a c <;> simp_all [Ordering.swap]

theorem lt_of_lt_not_lt (h : TotalPreorderOn P cmp) {x y z : α}
    (hx : P x) (hy : P y) (hz : P z)
    (hxy : cmp x y = .lt) (hxz : cmp x z ≠ .lt) : cmp z y = .lt :=
  h.lt_of_le_of_lt hz hx hy
    (by rw [h.swap x z hx hz]; cases hord : cmp x z <;> simp_all [Ordering.swap]) hxy

end TotalPreorderOn

/-! ## Cell comparison symmetry, equality, and typed comparability -/

private theorem uint8_cmp_swap' (a b : UInt8) : compare a b = (compare b a).swap := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬ (b < a) := Nat.not_lt.mpr (Nat.le_of_lt h1)
    have h3 : b ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ h1
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have h3 : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1)
        (fun h => h2 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))
      simp [h1, h2, h3]

private theorem uint8_cmp_eq' (a b : UInt8) (h : compare a b = .eq) : a = b := by
  simp only [compare, compareOfLessAndEq] at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

private theorem list_lex_swap {α : Type} (cmp : α → α → Ordering)
    (hswap : ∀ a b, cmp a b = (cmp b a).swap) :
    ∀ xs ys : List α, List.compareLex cmp xs ys = (List.compareLex cmp ys xs).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
    simp only [List.compareLex]
    rw [hswap a b]
    cases hba : cmp b a with
    | lt => rfl
    | gt => rfl
    | eq => exact list_lex_swap cmp hswap xs ys

private theorem list_lex_eq {α : Type} (cmp : α → α → Ordering)
    (heq : ∀ a b, cmp a b = .eq → a = b) :
    ∀ {xs ys : List α}, List.compareLex cmp xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [List.compareLex] at h
  | _ :: _, [], h => by simp [List.compareLex] at h
  | a :: xs, b :: ys, h => by
    simp only [List.compareLex] at h
    cases hab : cmp a b with
    | lt => rw [hab] at h; cases h
    | gt => rw [hab] at h; cases h
    | eq =>
      rw [hab] at h
      rw [heq a b hab, list_lex_eq cmp heq h]

theorem Cell.compare?_swap (x y : Cell) :
    x.compare? y = (y.compare? x).map Ordering.swap := by
  cases x with
  | array _ | record _ | map _ =>
    cases y with
    | array _ | record _ | map _ => rfl
    | scalar b => cases b <;> rfl
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> rfl
    | scalar b =>
      cases a <;> cases b <;> try rfl
      · rename_i qa qb
        simp only [Cell.compare?, Option.map_some, Option.some.injEq]
        by_cases hlt : qa < qb
        · have hnot : ¬ (qb < qa) := not_lt.mpr hlt.le
          have hne : qb ≠ qa := ne_of_gt hlt
          simp [hlt, hnot, hne, Ordering.swap]
        · by_cases heq : qa = qb
          · subst heq; simp [Ordering.swap]
          · have hgt : qb < qa := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            simp [hlt, heq, hgt, Ordering.swap]
      · rename_i ba bb
        cases ba <;> cases bb <;> rfl
      · rename_i sa sb
        exact congrArg some (Std.OrientedOrd.eq_swap (a := sa) (b := sb))
      · rename_i bsa bsb
        exact congrArg some (list_lex_swap compare uint8_cmp_swap' bsa bsb)
      · rename_i da db
        exact congrArg some (Std.OrientedOrd.eq_swap (a := da) (b := db))
      · rename_i da db
        exact congrArg some (Std.OrientedOrd.eq_swap (a := da) (b := db))
      · rename_i da db
        exact congrArg some (Std.OrientedOrd.eq_swap (a := da) (b := db))

theorem Cell.compare?_eq_some_eq_imp_eq {x y : Cell} (h : x.compare? y = some .eq) : x = y := by
  cases x with
  | array _ | record _ | map _ => simp [Cell.compare?] at h
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> simp [Cell.compare?] at h
    | scalar b =>
      cases a <;> cases b <;> simp only [Cell.compare?, Option.some.injEq] at h <;> try contradiction
      · split at h
        · cases h
        · split at h
          · next _ heq => subst heq; rfl
          · cases h
      · rename_i ba bb; cases ba <;> cases bb <;> simp_all
      · exact congrArg (Cell.scalar ∘ Atom.text) (Std.LawfulEqOrd.eq_of_compare h)
      · exact congrArg (Cell.scalar ∘ Atom.binary) (list_lex_eq compare uint8_cmp_eq' h)
      · exact congrArg (Cell.scalar ∘ Atom.date) (Std.LawfulEqOrd.eq_of_compare h)
      · exact congrArg (Cell.scalar ∘ Atom.timestamp) (Std.LawfulEqOrd.eq_of_compare h)
      · exact congrArg (Cell.scalar ∘ Atom.interval) (Std.LawfulEqOrd.eq_of_compare h)

theorem Cell.compare?_trans_ne_gt {x y z : Cell}
    (hxy_some : (x.compare? y).isSome = true)
    (hyz_some : (y.compare? z).isSome = true)
    (h1 : x.compare? y ≠ some .gt)
    (h2 : y.compare? z ≠ some .gt) :
    x.compare? z ≠ some .gt := by
  cases hxy : x.compare? y with
  | none => simp [hxy] at hxy_some
  | some o1 =>
    cases hyz : y.compare? z with
    | none => simp [hyz] at hyz_some
    | some o2 =>
      cases o1 with
      | gt => exact absurd hxy h1
      | eq =>
        have hxeq : x = y := Cell.compare?_eq_some_eq_imp_eq hxy
        subst hxeq; exact h2
      | lt =>
        cases o2 with
        | gt => exact absurd hyz h2
        | eq =>
          have hyeq : y = z := Cell.compare?_eq_some_eq_imp_eq hyz
          subst hyeq; exact h1
        | lt =>
          have hyx : y.compare? x = some .gt := by
            rw [Cell.compare?_swap, hxy]; rfl
          have hzy : z.compare? y = some .gt := by
            rw [Cell.compare?_swap, hyz]; rfl
          have hzx : z.compare? x = some .gt := Cell.compare?_trans_gt hzy hyx
          rw [Cell.compare?_swap, hzx]
          decide

theorem Cell.compare?_isSome_of_same_scalarType {k : ScalarType} {x y : Cell}
    (hx : (DataType.scalar k).accepts x = true)
    (hy : (DataType.scalar k).accepts y = true)
    (hxnn : x ≠ .null) (hynn : y ≠ .null) :
    (x.compare? y).isSome = true := by
  cases x with
  | array _ | record _ | map _ => simp [DataType.accepts, Cell.null] at hx
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => simp [DataType.accepts, Cell.null] at hy
    | scalar b =>
      simp only [DataType.accepts, ScalarType.accepts, Bool.or_eq_true, beq_iff_eq] at hx hy
      have ha : a ≠ .null := fun h => hxnn (by subst h; rfl)
      have hb : b ≠ .null := fun h => hynn (by subst h; rfl)
      have hka : a.kind = k := by
        rcases hx with h | h | h
        · exact absurd h hxnn
        · exact absurd h ha
        · exact h
      have hkb : b.kind = k := by
        rcases hy with h | h | h
        · exact absurd h hynn
        · exact absurd h hb
        · exact h
      have hkind : a.kind = b.kind := hka.trans hkb.symm
      cases a <;> cases b <;> simp [Atom.kind] at hkind <;> try contradiction
      all_goals simp [Cell.compare?]

/-! ## Row-level comparability and total preorder laws -/

theorem SortKey.compareRows_swap (key : SortKey) (a b : Row) :
    key.compareRows b a = (key.compareRows a b).swap := by
  unfold SortKey.compareRows
  dsimp only
  by_cases heq : Row.atCol a key.col = Row.atCol b key.col
  · simp [heq, Ordering.swap]
  · have hne : Row.atCol b key.col ≠ Row.atCol a key.col := Ne.symm heq
    simp only [heq, hne, ↓reduceIte]
    by_cases ha : Row.atCol a key.col = .null
    · have hb : Row.atCol b key.col ≠ .null := fun h => heq (ha.trans h.symm)
      cases key.nullsFirst <;> simp [ha, hb, Ordering.swap]
    · by_cases hb : Row.atCol b key.col = .null
      · cases key.nullsFirst <;> simp [ha, hb, Ordering.swap]
      · simp only [ha, hb, ↓reduceIte]
        cases key.descending <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [Cell.compare?_swap (Row.atCol b key.col) (Row.atCol a key.col)]
          cases (Row.atCol a key.col).compare? (Row.atCol b key.col) <;> simp [Ordering.swap]
        · rw [Cell.compare?_swap (Row.atCol a key.col) (Row.atCol b key.col)]
          cases (Row.atCol b key.col).compare? (Row.atCol a key.col) <;> simp [Ordering.swap]

theorem compareRows_swap (keys : List SortKey) (a b : Row) :
    compareRows b a keys = (compareRows a b keys).swap := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    rw [compareRows, compareRows, SortKey.compareRows_swap]
    cases k.compareRows a b <;> simp [Ordering.swap, ih]

theorem compareRows_self (keys : List SortKey) (a : Row) :
    compareRows a a keys = .eq := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    have hk : k.compareRows a a = .eq := if_pos rfl
    simp only [compareRows, hk, ih]

/-- Weakest domain comparability condition for `SortKey` comparisons:
every pair of non-null cells in each sort column is comparable under `Cell.compare?`. -/
def KeysComparable (P : Row → Prop) (keys : List SortKey) : Prop :=
  ∀ k ∈ keys, ∀ a b, P a → P b →
    Row.atCol a k.col ≠ .null → Row.atCol b k.col ≠ .null →
    ((Row.atCol a k.col).compare? (Row.atCol b k.col)).isSome = true

theorem KeysComparable.mono {P Q : Row → Prop} {keys : List SortKey}
    (himp : ∀ r, Q r → P r) (h : KeysComparable P keys) : KeysComparable Q keys :=
  fun k hk a b ha hb => h k hk a b (himp a ha) (himp b hb)

theorem KeysComparable.of_perm {t₁ t₂ : Table} {keys : List SortKey}
    (hp : BagEq t₁ t₂) (h : KeysComparable (· ∈ t₁) keys) :
    KeysComparable (· ∈ t₂) keys :=
  h.mono (fun _ hr => (hp.mem_iff _).mpr hr)

/-- Any schema whose sort-key columns have scalar (ordered) types satisfies `KeysComparable`. -/
theorem Schema.accepts_keysComparable (s : Schema) (keys : List SortKey)
    (hord : ∀ k ∈ keys, (s[k.col]?.all DataType.ordered) = true) :
    KeysComparable (fun r => s.accepts r = true) keys := by
  intro k hk a b ha hb hann hbnn
  have hcol := hord k hk
  cases hs : s[k.col]? with
  | none =>
    have hge : s.length ≤ k.col := by
      rw [List.getElem?_eq_none_iff] at hs; exact hs
    simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at ha
    have : Row.atCol a k.col = .null := Row.atCol_out_of_bounds a k.col (by omega)
    exact absurd this hann
  | some dt =>
    simp only [hs, Option.all_some] at hcol
    cases dt with
    | array _ | map _ | record _ => simp [DataType.ordered] at hcol
    | scalar sk =>
      have hacc : ∀ r : Row, s.accepts r = true → (DataType.scalar sk).accepts (Row.atCol r k.col) = true := by
        intro r hr
        simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr
        have hlt : k.col < s.length := by
          by_contra hlt'
          have hge : s.length ≤ k.col := Nat.le_of_not_lt hlt'
          rw [List.getElem?_eq_none hge] at hs
          cases hs
        have hrlt : k.col < r.length := hr.1 ▸ hlt
        have hmem : (s[k.col], r[k.col]) ∈ s.zip r := by
          rw [List.mem_iff_getElem]
          refine ⟨k.col, by simp [hlt, hrlt], by simp⟩
        have hdt : s[k.col] = DataType.scalar sk := by
          rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hs
          exact hs
        have hpair := hr.2 (s[k.col], r[k.col]) hmem
        rw [hdt] at hpair
        simpa [Row.atCol, List.getElem?_eq_getElem hrlt] using hpair
      exact Cell.compare?_isSome_of_same_scalarType (hacc a ha) (hacc b hb) hann hbnn

theorem SortKey.compareRows_eq_iff {P : Row → Prop} {k : SortKey}
    (hc : KeysComparable P [k]) {a b : Row} (ha : P a) (hb : P b) :
    k.compareRows a b = .eq ↔ Row.atCol a k.col = Row.atCol b k.col := by
  constructor
  · intro h
    unfold SortKey.compareRows at h
    dsimp only at h
    split at h
    · assumption
    · next hne =>
      split at h
      · cases hnf : k.nullsFirst <;> simp [hnf] at h
      · next hann =>
        split at h
        · cases hnf : k.nullsFirst <;> simp [hnf] at h
        · next hbnn =>
          have hsome := hc k (by simp) a b ha hb hann hbnn
          cases hd : k.descending with
          | false =>
            simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
            cases hcmp : (Row.atCol a k.col).compare? (Row.atCol b k.col) with
            | none => simp [hcmp] at hsome
            | some o =>
              simp only [hcmp, Option.getD_some] at h
              subst h
              exact Cell.compare?_eq_some_eq_imp_eq hcmp
          | true =>
            simp only [hd, ↓reduceIte] at h
            have hsome' := hc k (by simp) b a hb ha hbnn hann
            cases hcmp : (Row.atCol b k.col).compare? (Row.atCol a k.col) with
            | none => simp [hcmp] at hsome'
            | some o =>
              simp only [hcmp, Option.getD_some] at h
              subst h
              exact (Cell.compare?_eq_some_eq_imp_eq hcmp).symm
  · intro heq
    simp [SortKey.compareRows, heq]

theorem SortKey.compareRows_totalPreorderOn {P : Row → Prop} {k : SortKey}
    (hc : KeysComparable P [k]) :
    TotalPreorderOn P k.compareRows where
  swap a b _ _ := SortKey.compareRows_swap k a b
  trans a b c ha hb hcP hab hbc := by
    unfold SortKey.compareRows at hab hbc ⊢
    dsimp only at hab hbc ⊢
    by_cases hac : Row.atCol a k.col = Row.atCol c k.col
    · simp [hac]
    · simp only [hac, ↓reduceIte]
      by_cases hann : Row.atCol a k.col = .null
      · by_cases hcnn : Row.atCol c k.col = .null
        · exact absurd (hann.trans hcnn.symm) hac
        · simp only [hann, ↓reduceIte] at hab ⊢
          by_cases hnf : k.nullsFirst = true
          · simp [hnf]
          · have hnf' : k.nullsFirst = false := Bool.eq_false_iff.mpr hnf
            simp only [hnf', Bool.false_eq_true, ↓reduceIte] at hab ⊢
            by_cases hbnn : Row.atCol b k.col = .null
            · simp [hbnn, hcnn, hnf'] at hbc
              exact absurd hbc.symm hcnn
            · have hne : (Cell.null : Cell) ≠ Row.atCol b k.col := fun h => hbnn h.symm
              simp [hne] at hab
      · simp only [hann, ↓reduceIte] at hab ⊢
        by_cases hcnn : Row.atCol c k.col = .null
        · simp only [hcnn, ↓reduceIte] at hbc ⊢
          by_cases hnf : k.nullsFirst = true
          · simp only [hnf, ↓reduceIte] at hbc ⊢
            by_cases hbnn : Row.atCol b k.col = .null
            · have hne : Row.atCol a k.col ≠ .null := hann
              simp [hbnn, hne, hnf] at hab
            · have hne : Row.atCol b k.col ≠ .null := hbnn
              simp [hne] at hbc
          · have hnf' : k.nullsFirst = false := Bool.eq_false_iff.mpr hnf
            simp [hnf']
        · simp only [hcnn, ↓reduceIte] at hbc ⊢
          by_cases hbnn : Row.atCol b k.col = .null
          · by_cases hnf : k.nullsFirst = true
            · simp [hbnn, hann, hnf] at hab
            · have hnf' : k.nullsFirst = false := Bool.eq_false_iff.mpr hnf
              have hne : (Cell.null : Cell) ≠ Row.atCol c k.col := fun h => hcnn h.symm
              simp [hbnn, hne, hnf'] at hbc
          · have h1 : (if k.descending then (Row.atCol b k.col).compare? (Row.atCol a k.col)
                       else (Row.atCol a k.col).compare? (Row.atCol b k.col)) ≠ some .gt := by
              by_cases hab_eq : Row.atCol a k.col = Row.atCol b k.col
              · rw [hab_eq]
                cases k.descending <;> simp [Cell.compare?_self_ne_gt]
              · simp only [hab_eq, hann, hbnn, ↓reduceIte] at hab
                intro hgt; rw [hgt] at hab; exact hab rfl
            have h2 : (if k.descending then (Row.atCol c k.col).compare? (Row.atCol b k.col)
                       else (Row.atCol b k.col).compare? (Row.atCol c k.col)) ≠ some .gt := by
              by_cases hbc_eq : Row.atCol b k.col = Row.atCol c k.col
              · rw [hbc_eq]
                cases k.descending <;> simp [Cell.compare?_self_ne_gt]
              · simp only [hbc_eq, hbnn, hcnn, ↓reduceIte] at hbc
                intro hgt; rw [hgt] at hbc; exact hbc rfl
            have h3 : (if k.descending then (Row.atCol c k.col).compare? (Row.atCol a k.col)
                       else (Row.atCol a k.col).compare? (Row.atCol c k.col)) ≠ some .gt := by
              cases hd : k.descending with
              | false =>
                simp only [hd, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
                exact Cell.compare?_trans_ne_gt
                  (hc k (by simp) a b ha hb hann hbnn)
                  (hc k (by simp) b c hb hcP hbnn hcnn) h1 h2
              | true =>
                simp only [hd, ↓reduceIte] at h1 h2 ⊢
                exact Cell.compare?_trans_ne_gt
                  (hc k (by simp) c b hcP hb hcnn hbnn)
                  (hc k (by simp) b a hb ha hbnn hann) h2 h1
            intro hgt
            cases hcmp : (if k.descending then (Row.atCol c k.col).compare? (Row.atCol a k.col)
                          else (Row.atCol a k.col).compare? (Row.atCol c k.col)) with
            | none => simp [hcmp] at hgt
            | some o =>
              simp only [hcmp, Option.getD_some] at hgt
              subst hgt
              exact h3 hcmp

/-- Under `KeysComparable P keys`, `compareRows · · keys` is a total preorder on `P`. -/
theorem compareRows_totalPreorderOn {P : Row → Prop} {keys : List SortKey}
    (hc : KeysComparable P keys) :
    TotalPreorderOn P (fun a b => compareRows a b keys) where
  swap a b _ _ := compareRows_swap keys a b
  trans a b c ha hb hcP hab hbc := by
    induction keys with
    | nil => simp [compareRows]
    | cons k ks ih =>
      have hck : KeysComparable P [k] := fun k' hk' => hc k' (by simp_all)
      have hcks : KeysComparable P ks := fun k' hk' => hc k' (by simp [hk'])
      have htk := SortKey.compareRows_totalPreorderOn hck
      simp only [compareRows] at hab hbc ⊢
      cases h1 : k.compareRows a b <;> cases h2 : k.compareRows b c <;> simp only [h1, h2] at hab hbc
      · rw [htk.lt_of_lt_of_le ha hb hcP h1 (by simp [h2])]; simp
      · rw [htk.lt_of_lt_of_le ha hb hcP h1 (by simp [h2])]; simp
      · contradiction
      · rw [htk.lt_of_le_of_lt ha hb hcP (by simp [h1]) h2]; simp
      · rw [htk.eq_trans ha hb hcP h1 h2]
        exact ih hcks hab hbc
      · contradiction
      · contradiction
      · contradiction
      · contradiction

/-- Under `KeysComparable P keys`, `compareRows a b keys = .eq` iff `keyTuple keys a = keyTuple keys b`. -/
theorem compareRows_eq_iff_keyTuple_eq {P : Row → Prop} {keys : List SortKey}
    (hc : KeysComparable P keys) {a b : Row} (ha : P a) (hb : P b) :
    compareRows a b keys = .eq ↔ keyTuple keys a = keyTuple keys b := by
  induction keys with
  | nil => simp [compareRows, keyTuple]
  | cons k ks ih =>
    have hck : KeysComparable P [k] := fun k' hk' => hc k' (by simp_all)
    have hcks : KeysComparable P ks := fun k' hk' => hc k' (by simp [hk'])
    simp only [compareRows, keyTuple, List.map_cons, List.cons.injEq]
    cases hk : k.compareRows a b with
    | lt =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hcol
      rw [(SortKey.compareRows_eq_iff hck ha hb).mpr hcol] at hk
      cases hk
    | gt =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hcol
      rw [(SortKey.compareRows_eq_iff hck ha hb).mpr hcol] at hk
      cases hk
    | eq =>
      have hcol := (SortKey.compareRows_eq_iff hck ha hb).mp hk
      simp only [hcol, true_and]
      exact ih hcks

/-! ## `List.mergeSort` naturality and sortedness on restricted domains -/

private theorem merge_map {α β : Type} (f : α → β)
    (le₁ : α → α → Bool) (le₂ : β → β → Bool)
    (hcomm : ∀ a b, le₂ (f a) (f b) = le₁ a b) :
    ∀ xs ys : List α,
      (List.merge xs ys le₁).map f = List.merge (xs.map f) (ys.map f) le₂
  | [], ys => by simp [List.merge]
  | x :: xs, [] => by simp [List.merge]
  | x :: xs, y :: ys => by
    simp only [List.merge, List.map_cons, hcomm x y]
    cases le₁ x y with
    | true =>
      simp only [↓reduceIte, List.map_cons]
      exact congrArg (f x :: ·) (merge_map f le₁ le₂ hcomm xs (y :: ys))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
      exact congrArg (f y :: ·) (merge_map f le₁ le₂ hcomm (x :: xs) ys)

/-- Parametric naturality of `List.mergeSort` under `List.map` when the comparator commutes. -/
theorem List.mergeSort_map_comm {α β : Type} (f : α → β)
    (le₁ : α → α → Bool) (le₂ : β → β → Bool)
    (hcomm : ∀ a b, le₂ (f a) (f b) = le₁ a b) :
    ∀ l : List α, (l.mergeSort le₁).map f = (l.map f).mergeSort le₂ := by
  intro l
  have hgo : ∀ (n : Nat) (xs : List α), xs.length ≤ n → (xs.mergeSort le₁).map f = (xs.map f).mergeSort le₂ := by
    intro n
    induction n with
    | zero =>
      intro xs hle
      cases xs with
      | nil => simp [List.mergeSort]
      | cons _ _ => simp at hle
    | succ n ih =>
      intro xs hle
      match xs with
      | [] => simp [List.mergeSort.eq_1]
      | [a] => simp [List.mergeSort.eq_2]
      | a :: b :: rest =>
        rw [List.mergeSort.eq_3, List.map_cons, List.map_cons, List.mergeSort.eq_3]
        simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd,
          List.length_cons, List.length_map]
        have h1len : (List.take ((rest.length + 1 + 1 + 1) / 2) (a :: b :: rest)).length ≤ n := by
          simp only [List.length_take, List.length_cons] at hle ⊢; omega
        have h2len : (List.drop ((rest.length + 1 + 1 + 1) / 2) (a :: b :: rest)).length ≤ n := by
          simp only [List.length_drop, List.length_cons] at hle ⊢; omega
        rw [merge_map f le₁ le₂ hcomm, ih _ h1len, ih _ h2len,
            List.map_take, List.map_drop]
        rfl
  exact hgo l.length l (Nat.le_refl _)

/-- Sortedness of `orderRows keys t` when `KeysComparable (· ∈ t) keys`. -/
theorem orderRows_sorted {keys : List SortKey} {t : Table}
    (hc : KeysComparable (· ∈ t) keys) :
    (orderRows keys t).Pairwise (fun a b => compareRows a b keys ≠ .gt) := by
  unfold orderRows
  split
  · next hemp =>
    have hnil : keys = [] := List.isEmpty_iff.mp hemp
    subst hnil
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => by simp [compareRows]
  · let Sub := { r : Row // r ∈ t }
    let leSub : Sub → Sub → Bool := fun a b => compareRows a.val b.val keys != .gt
    let leRow : Row → Row → Bool := fun a b => compareRows a b keys != .gt
    have htp := compareRows_totalPreorderOn hc
    have htrans : ∀ a b c : Sub, leSub a b = true → leSub b c = true → leSub a c = true := by
      intro a b c hab hbc
      simp only [leSub, bne_iff_ne, ne_eq] at hab hbc ⊢
      exact htp.trans a.val b.val c.val a.property b.property c.property hab hbc
    have htotal : ∀ a b : Sub, (leSub a b || leSub b a) = true := by
      intro a b
      simp only [leSub, Bool.or_eq_true, bne_iff_ne, ne_eq]
      rw [compareRows_swap keys b.val a.val]
      cases compareRows b.val a.val keys <;> simp [Ordering.swap]
    have hpw : (t.attach.mergeSort leSub).Pairwise (fun a b => leSub a b = true) :=
      List.sorted_mergeSort htrans htotal t.attach
    have hmap : (t.attach.mergeSort leSub).map Subtype.val = t.mergeSort leRow := by
      rw [List.mergeSort_map_comm Subtype.val leSub leRow (fun _ _ => rfl), List.map_attach_eq_pmap]
      simp
    rw [← hmap, List.pairwise_map]
    exact hpw.imp fun h => by simpa [leSub, bne_iff_ne] using h

/-! ## Tie agreement and exact equality under `BagEq` -/

private theorem countP_split {P : Row → Prop} {cmp : Row → Row → Ordering}
    (h : TotalPreorderOn P cmp) {pre post : Table} {x : Row}
    (hmem : ∀ r ∈ pre ++ x :: post, P r)
    (hs : (pre ++ x :: post).Pairwise (fun a b => cmp a b ≠ .gt)) :
    (pre ++ x :: post).countP (fun z => cmp z x == .lt) ≤ pre.length ∧
      pre.length < (pre ++ x :: post).countP (fun z => cmp x z != .lt) := by
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨_, ⟨hpost, _⟩, hcross⟩ := hs
  have hx : P x := hmem x (by simp)
  have hdrop : post.countP (fun z => cmp z x == .lt) = 0 := by
    rw [List.countP_eq_zero]
    intro z hz
    have hzP : P z := hmem z (by simp [hz])
    have hxz : cmp x z ≠ .gt := hpost z hz
    simp only [beq_iff_eq]
    intro hlt
    exact hxz ((h.gt_iff_lt hx hzP).mpr hlt)
  have htake : pre.countP (fun z => cmp x z != .lt) = pre.length := by
    rw [List.countP_eq_length]
    intro z hz
    have hzP : P z := hmem z (by simp [hz])
    have hzx : cmp z x ≠ .gt := hcross z hz x (by simp)
    simp only [bne_iff_ne, ne_eq]
    intro hlt
    exact hzx ((h.gt_iff_lt hzP hx).mpr hlt)
  rw [List.countP_append, List.countP_cons, hdrop, List.countP_append, List.countP_cons, htake]
  simp only [h.refl hx]
  have hle := List.countP_le_length (p := fun z => cmp z x == .lt) (l := pre)
  simp
  omega

private theorem countP_at {P : Row → Prop} {cmp : Row → Row → Ordering}
    (h : TotalPreorderOn P cmp) {l : Table}
    (hmem : ∀ r ∈ l, P r)
    (hs : l.Pairwise (fun a b => cmp a b ≠ .gt)) (i : Nat) (hi : i < l.length) :
    l.countP (fun z => cmp z l[i] == .lt) ≤ i ∧ i < l.countP (fun z => cmp l[i] z != .lt) := by
  have hsplit : l.take i ++ l[i] :: l.drop (i + 1) = l := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hlen : (l.take i).length = i := by simp; omega
  have hsp := countP_split h (pre := l.take i) (post := l.drop (i + 1)) (x := l[i])
    (hsplit ▸ hmem) (hsplit ▸ hs)
  rw [hsplit, hlen] at hsp
  exact hsp

/-- Two sorted permutations over a total preorder agree up to ties at every position. -/
theorem sorted_perm_ties {P : Row → Prop} {cmp : Row → Row → Ordering}
    (h : TotalPreorderOn P cmp) {l₁ l₂ : Table}
    (hm₁ : ∀ r ∈ l₁, P r) (hm₂ : ∀ r ∈ l₂, P r)
    (h₁ : l₁.Pairwise (fun a b => cmp a b ≠ .gt))
    (h₂ : l₂.Pairwise (fun a b => cmp a b ≠ .gt))
    (hp : l₁.Perm l₂) :
    List.Forall₂ (fun a b => cmp a b = .eq) l₁ l₂ := by
  have key : ∀ {l₁ l₂ : Table},
      (∀ r ∈ l₁, P r) → (∀ r ∈ l₂, P r) →
      l₁.Pairwise (fun a b => cmp a b ≠ .gt) →
      l₂.Pairwise (fun a b => cmp a b ≠ .gt) →
      l₁.Perm l₂ →
      ∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), cmp l₁[i] l₂[i] ≠ .lt := by
    intro l₁ l₂ hm₁ hm₂ h₁ h₂ hp i hi₁ hi₂ hlt
    have hmono : l₁.countP (fun z => cmp l₁[i] z != .lt) ≤ l₁.countP (fun z => cmp z l₂[i] == .lt) :=
      List.countP_mono_left fun z hzP hnz => by
        simp only [bne_iff_ne, ne_eq] at hnz
        simpa using h.lt_of_lt_not_lt (hm₁ _ (List.getElem_mem hi₁))
          (hm₂ _ (List.getElem_mem hi₂)) (hm₁ z hzP) hlt hnz
    have h5 : l₁.countP (fun z => cmp z l₂[i] == .lt) = l₂.countP (fun z => cmp z l₂[i] == .lt) :=
      hp.countP_eq _
    have h3 := (countP_at h hm₁ h₁ i hi₁).2
    have h4 := (countP_at h hm₂ h₂ i hi₂).1
    omega
  have hall : ∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), cmp l₁[i] l₂[i] = .eq := by
    intro i hi₁ hi₂
    have a := key hm₁ hm₂ h₁ h₂ hp i hi₁ hi₂
    have b := key hm₂ hm₁ h₂ h₁ hp.symm i hi₂ hi₁
    rw [h.swap _ _ (hm₁ _ (List.getElem_mem hi₁)) (hm₂ _ (List.getElem_mem hi₂))] at b
    cases hc : cmp l₁[i] l₂[i] <;> simp_all [Ordering.swap]
  exact List.forall₂_iff_get.mpr ⟨hp.length_eq, fun i hi₁ hi₂ => hall i hi₁ hi₂⟩

/-- Sorting two `BagEq` tables with `KeysComparable` sort keys produces `OrderModuloTies` outputs. -/
theorem orderRows_bag_to_orderModuloTies {keys : List SortKey} {t₁ t₂ : Table}
    (hc : KeysComparable (· ∈ t₁) keys) (hp : BagEq t₁ t₂) :
    OrderModuloTies keys (orderRows keys t₁) (orderRows keys t₂) := by
  have hbag : BagEq (orderRows keys t₁) (orderRows keys t₂) :=
    (orderRows_perm keys t₁).trans (hp.trans (orderRows_perm keys t₂).symm)
  refine ⟨hbag, ?_⟩
  have htp := compareRows_totalPreorderOn hc
  have hm₁ : ∀ r ∈ orderRows keys t₁, r ∈ t₁ := fun r hr => (orderRows_perm keys t₁).subset hr
  have hm₂ : ∀ r ∈ orderRows keys t₂, r ∈ t₁ := fun r hr =>
    (hp.mem_iff r).mpr ((orderRows_perm keys t₂).subset hr)
  have hties := sorted_perm_ties htp hm₁ hm₂
    (orderRows_sorted hc) (orderRows_sorted (hc.of_perm hp)) hbag
  have hmap : ∀ {l₁ l₂ : Table},
      (∀ r ∈ l₁, r ∈ t₁) → (∀ r ∈ l₂, r ∈ t₁) →
      List.Forall₂ (fun a b => compareRows a b keys = .eq) l₁ l₂ →
      l₁.map (keyTuple keys) = l₂.map (keyTuple keys) := by
    intro l₁ l₂ h₁ h₂ hf
    induction hf with
    | nil => rfl
    | @cons x y xs ys hxy _ ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨(compareRows_eq_iff_keyTuple_eq hc (h₁ x (by simp)) (h₂ y (by simp))).mp hxy,
             ih (fun r hr => h₁ r (by simp [hr])) (fun r hr => h₂ r (by simp [hr]))⟩
  exact hmap hm₁ hm₂ hties

/-- Weakest tie-uniqueness premise: equal sort keys on `t` force equal rows. -/
def KeyUniqueOn (keys : List SortKey) (t : Table) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, keyTuple keys a = keyTuple keys b → a = b

/-- Under `KeysComparable` and `KeyUniqueOn`, `orderRows` upgrades `BagEq` to `ExactEq`. -/
theorem orderRows_bag_to_exact_of_keyUnique {keys : List SortKey} {t₁ t₂ : Table}
    (hc : KeysComparable (· ∈ t₁) keys)
    (huniq : KeyUniqueOn keys t₁)
    (hp : BagEq t₁ t₂) :
    ExactEq (orderRows keys t₁) (orderRows keys t₂) := by
  have hord := orderRows_bag_to_orderModuloTies hc hp
  have hm₁ : ∀ r ∈ orderRows keys t₁, r ∈ t₁ := fun r hr => (orderRows_perm keys t₁).subset hr
  have hm₂ : ∀ r ∈ orderRows keys t₂, r ∈ t₁ := fun r hr =>
    (hp.mem_iff r).mpr ((orderRows_perm keys t₂).subset hr)
  have hgo : ∀ {l₁ l₂ : Table},
      (∀ r ∈ l₁, r ∈ t₁) → (∀ r ∈ l₂, r ∈ t₁) →
      l₁.map (keyTuple keys) = l₂.map (keyTuple keys) → l₁ = l₂ := by
    intro l₁ l₂ h₁ h₂ hmap
    induction l₁ generalizing l₂ with
    | nil => cases l₂ <;> simp_all
    | cons x xs ih =>
      cases l₂ with
      | nil => simp at hmap
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rw [huniq x (h₁ x (by simp)) y (h₂ y (by simp)) hmap.1,
            ih (fun r hr => h₁ r (by simp [hr])) (fun r hr => h₂ r (by simp [hr])) hmap.2]
  exact hgo hm₁ hm₂ hord.2

/-! ## Ordered slices (`OFFSET` / `LIMIT` / Top-K) -/

/-- Any `OFFSET` / `LIMIT` slice of `orderRows` preserves the sort-key sequence under `BagEq`. -/
theorem sortSlice_keyTuple_eq {keys : List SortKey} (offset : Nat) (fetch : Option Nat)
    {t₁ t₂ : Table} (hc : KeysComparable (· ∈ t₁) keys) (hp : BagEq t₁ t₂) :
    (limitRows fetch ((orderRows keys t₁).drop offset)).map (keyTuple keys) =
    (limitRows fetch ((orderRows keys t₂).drop offset)).map (keyTuple keys) := by
  have hmap := (orderRows_bag_to_orderModuloTies hc hp).2
  cases fetch with
  | none =>
    simp only [limitRows, List.map_drop, hmap]
  | some n =>
    simp only [limitRows, List.map_take, List.map_drop, hmap]

/-- Under `KeysComparable` and `KeyUniqueOn`, any `SORT ... OFFSET ... LIMIT` upgrades
    `BagEq` to `ExactEq`. -/
theorem sortSlice_exact_of_keyUnique {keys : List SortKey} (offset : Nat) (fetch : Option Nat)
    {t₁ t₂ : Table} (hc : KeysComparable (· ∈ t₁) keys)
    (huniq : KeyUniqueOn keys t₁) (hp : BagEq t₁ t₂) :
    ExactEq (limitRows fetch ((orderRows keys t₁).drop offset))
            (limitRows fetch ((orderRows keys t₂).drop offset)) := by
  rw [orderRows_bag_to_exact_of_keyUnique hc huniq hp]
  rfl

/-- Boundary-local tie-free condition at index `k` of a table `s`:
    no key value straddles the cut between `k - 1` and `k`. -/
def NoTieAtBoundary (keys : List SortKey) (s : Table) (k : Nat) : Prop :=
  k = 0 ∨ s.length ≤ k ∨
    ∀ (h1 : k - 1 < s.length) (h2 : k < s.length),
      keyTuple keys s[k - 1] ≠ keyTuple keys s[k]

/-- A key-prefix of a sorted table with no tie at boundary `k` is characterized by a
    key-determined filter, so its multiset is invariant across `OrderModuloTies` permutations. -/
theorem take_bag_of_orderModuloTies_noTie {keys : List SortKey} {s₁ s₂ : Table}
    (hc : KeysComparable (· ∈ s₁) keys)
    (hs₁ : s₁.Pairwise (fun a b => compareRows a b keys ≠ .gt))
    (hs₂ : s₂.Pairwise (fun a b => compareRows a b keys ≠ .gt))
    (hord : OrderModuloTies keys s₁ s₂)
    (k : Nat) (hcut : NoTieAtBoundary keys s₁ k) :
    BagEq (s₁.take k) (s₂.take k) := by
  have hlen : s₁.length = s₂.length := hord.length_eq
  rcases hcut with rfl | hge | hneq
  · simp [BagEq]
  · rw [List.take_of_length_le hge, List.take_of_length_le (hlen ▸ hge)]
    exact hord.1
  · by_cases hk : k < s₁.length
    · have hk1 : k - 1 < s₁.length := by omega
      have hpos : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        exact hneq hk1 hk rfl
      have hsplit₁ : s₁ = s₁.take k ++ s₁.drop k := (List.take_append_drop k s₁).symm
      have hsplit₂ : s₂ = s₂.take k ++ s₂.drop k := (List.take_append_drop k s₂).symm
      let pivot := s₁[k]
      let ltPivot : Row → Bool := fun r => compareRows r pivot keys == .lt
      have htp := compareRows_totalPreorderOn hc
      have hkey_lt : ∀ (s : Table),
          (∀ r ∈ s, r ∈ s₁) →
          s.Pairwise (fun a b => compareRows a b keys ≠ .gt) →
          s.map (keyTuple keys) = s₁.map (keyTuple keys) →
          s.take k = s.filter ltPivot := by
        intro s hmem hs hmap
        have hlen_s : s.length = s₁.length := by
          have := congrArg List.length hmap; simpa using this
        have hlt_s : k < s.length := hlen_s ▸ hk
        have hlt_s1 : k - 1 < s.length := by omega
        have hget_key : ∀ i (hi : i < s.length), keyTuple keys s[i] = keyTuple keys (s₁[i]'(hlen_s ▸ hi)) := by
          intro i hi
          have := congrArg (fun l => l[i]?) hmap
          simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen_s ▸ hi)] at this
          exact this
        have hsplit_s : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
        conv_rhs => rw [hsplit_s, List.filter_append]
        have htake_all : (s.take k).filter ltPivot = s.take k := by
          rw [List.filter_eq_self]
          intro r hr
          rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
          simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_s)] at hi
          have his : i < s.length := by omega
          simp only [List.getElem_take, ltPivot, beq_iff_eq]
          have hle_k1 : compareRows s[i] s[k - 1] keys ≠ .gt := by
            by_cases hlt_i : i < k - 1
            · exact List.pairwise_iff_getElem.mp hs i (k - 1) his hlt_s1 hlt_i
            · have hieq : i = k - 1 := by omega
              subst hieq; simp [compareRows_self]
          have hle_k : compareRows s[k - 1] s[k] keys ≠ .gt :=
            List.pairwise_iff_getElem.mp hs (k - 1) k hlt_s1 hlt_s (by omega)
          have hne_k : compareRows s[k - 1] s[k] keys ≠ .eq := by
            intro heq
            have hkt := (compareRows_eq_iff_keyTuple_eq hc
              (hmem _ (List.getElem_mem hlt_s1)) (hmem _ (List.getElem_mem hlt_s))).mp heq
            rw [hget_key (k - 1) hlt_s1, hget_key k hlt_s] at hkt
            exact hneq hk1 hk hkt
          have hlt_k : compareRows s[k - 1] s[k] keys = .lt := by
            cases hord_k : compareRows s[k - 1] s[k] keys with
            | lt => rfl
            | eq => exact absurd hord_k hne_k
            | gt => exact absurd hord_k hle_k
          have hlt_sk : compareRows s[i] s[k] keys = .lt :=
            htp.lt_of_le_of_lt (hmem _ (List.getElem_mem his))
              (hmem _ (List.getElem_mem hlt_s1)) (hmem _ (List.getElem_mem hlt_s)) hle_k1 hlt_k
          have heq_piv : compareRows s[k] pivot keys = .eq :=
            (compareRows_eq_iff_keyTuple_eq hc
              (hmem _ (List.getElem_mem hlt_s)) (List.getElem_mem hk)).mpr (hget_key k hlt_s)
          exact htp.lt_of_lt_of_le (hmem _ (List.getElem_mem his))
            (hmem _ (List.getElem_mem hlt_s)) (List.getElem_mem hk) hlt_sk (by simp [heq_piv])
        have hdrop_none : (s.drop k).filter ltPivot = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr
          rcases List.mem_iff_getElem.mp hr with ⟨j, hj, rfl⟩
          simp only [List.length_drop] at hj
          have hkj : k + j < s.length := by omega
          simp only [List.getElem_drop, ltPivot, beq_iff_eq]
          have hle_kj : compareRows s[k] s[k + j] keys ≠ .gt := by
            cases j with
            | zero => simp [compareRows_self]
            | succ j' => exact List.pairwise_iff_getElem.mp hs k (k + (j' + 1)) hlt_s hkj (by omega)
          have heq_piv : compareRows pivot s[k] keys = .eq :=
            (compareRows_eq_iff_keyTuple_eq hc
              (List.getElem_mem hk) (hmem _ (List.getElem_mem hlt_s))).mpr (hget_key k hlt_s).symm
          have hle_piv : compareRows pivot s[k + j] keys ≠ .gt :=
            htp.trans pivot s[k] s[k + j] (List.getElem_mem hk)
              (hmem _ (List.getElem_mem hlt_s)) (hmem _ (List.getElem_mem hkj))
              (by simp [heq_piv]) hle_kj
          intro hlt
          exact hle_piv ((htp.gt_iff_lt (List.getElem_mem hk) (hmem _ (List.getElem_mem hkj))).mpr hlt)
        rw [htake_all, hdrop_none, List.append_nil]
      rw [hkey_lt s₁ (fun _ h => h) hs₁ rfl,
          hkey_lt s₂ (fun r hr => (hord.1.mem_iff r).mpr hr) hs₂ hord.2.symm]
      exact BagEq.filter ltPivot hord.1
    · have hle : s₁.length ≤ k := Nat.le_of_not_lt hk
      rw [List.take_of_length_le hle, List.take_of_length_le (hlen ▸ hle)]
      exact hord.1

/-- Sufficient boundary-local tie condition for preserving the **bag** of a Top-K / `OFFSET`+`LIMIT`
    slice even when ties exist strictly inside the slice! -/
theorem sortSlice_bag_of_boundaryTies {keys : List SortKey} (offset : Nat) (fetch : Option Nat)
    {t₁ t₂ : Table} (hc : KeysComparable (· ∈ t₁) keys) (hp : BagEq t₁ t₂)
    (hoff : NoTieAtBoundary keys (orderRows keys t₁) offset)
    (hend : ∀ n, fetch = some n → NoTieAtBoundary keys (orderRows keys t₁) (offset + n)) :
    BagEq (limitRows fetch ((orderRows keys t₁).drop offset))
          (limitRows fetch ((orderRows keys t₂).drop offset)) := by
  have hord := orderRows_bag_to_orderModuloTies hc hp
  have hs₁ := orderRows_sorted hc
  have hs₂ := orderRows_sorted (hc.of_perm hp)
  have hc₁ : KeysComparable (· ∈ orderRows keys t₁) keys :=
    hc.of_perm (orderRows_perm keys t₁).symm
  have htake_off : BagEq ((orderRows keys t₁).take offset) ((orderRows keys t₂).take offset) :=
    take_bag_of_orderModuloTies_noTie hc₁ hs₁ hs₂ hord offset hoff
  cases fetch with
  | none =>
    simp only [limitRows]
    have h1 := (List.take_append_drop offset (orderRows keys t₁)).symm
    have h2 := (List.take_append_drop offset (orderRows keys t₂)).symm
    have hperm : ((orderRows keys t₁).take offset ++ (orderRows keys t₁).drop offset).Perm
        ((orderRows keys t₂).take offset ++ (orderRows keys t₂).drop offset) := by
      rw [← h1, ← h2]; exact hord.1
    exact (List.perm_append_left_iff _).mp (hperm.trans (htake_off.symm.append_right _))
  | some n =>
    simp only [limitRows]
    have htake_end : BagEq ((orderRows keys t₁).take (offset + n)) ((orderRows keys t₂).take (offset + n)) :=
      take_bag_of_orderModuloTies_noTie hc₁ hs₁ hs₂ hord (offset + n) (hend n rfl)
    have hdecomp : ∀ s : Table, s.take (offset + n) = s.take offset ++ (s.drop offset).take n := by
      intro s
      rw [List.take_add]
    rw [hdecomp, hdecomp] at htake_end
    exact (List.perm_append_left_iff _).mp (htake_end.trans (htake_off.symm.append_right _))

/-! ## Failed weakenings (counterexamples) -/

/-- Counterexample: dropping `KeysComparable` (mixing number and text cells in a sort column)
    breaks transitivity of `compareRows`. -/
theorem compareRows_not_transitive_untyped :
    ∃ (k : SortKey) (a b c : Row),
      compareRows a b [k] ≠ .gt ∧
      compareRows b c [k] ≠ .gt ∧
      compareRows a c [k] = .gt := by
  refine ⟨{col := 0}, [1], [.scalar (.text "x")], [0], ?_, ?_, ?_⟩ <;> decide

/-- Counterexample: dropping `NoTieAtBoundary` (a tie straddles `OFFSET 1`) breaks even `SetEq`
    of `ORDER BY col 0 OFFSET 1 LIMIT 1` under `BagEq` inputs. -/
theorem sortSlice_offset_boundary_tie_counterexample :
    ∃ (keys : List SortKey) (t₁ t₂ : Table),
      KeysComparable (· ∈ t₁) keys ∧
      BagEq t₁ t₂ ∧
      ¬ SetEq (limitRows (some 1) ((orderRows keys t₁).drop 1))
              (limitRows (some 1) ((orderRows keys t₂).drop 1)) := by
  refine ⟨[{col := 0}], [[1, 10], [1, 20]], [[1, 20], [1, 10]], ?_,
    List.Perm.swap [1, 20] [1, 10] [], ?_⟩
  · intro k hk a b ha hb _ _
    simp only [List.mem_singleton] at hk; subst hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · intro hset
    have h1 : limitRows (some 1) ((orderRows [{col := 0}] [[1, 10], [1, 20]]).drop 1) = [[1, 20]] := by
      simp [orderRows, limitRows, List.mergeSort, compareRows, SortKey.compareRows, Row.atCol]
    have h2 : limitRows (some 1) ((orderRows [{col := 0}] [[1, 20], [1, 10]]).drop 1) = [[1, 10]] := by
      simp [orderRows, limitRows, List.mergeSort, compareRows, SortKey.compareRows, Row.atCol]
    rw [h1, h2] at hset
    have hmem : ([1, 20] : Row) ∈ ([[1, 10]] : Table) := (hset [1, 20]).mp (by simp)
    revert hmem; decide

end SummonDB
