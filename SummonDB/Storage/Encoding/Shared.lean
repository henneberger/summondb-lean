import SummonDB.Semantics.Observation
import SummonDB.Storage.Access

namespace SummonDB.Storage

def DictColumn.joinCodes (left right : DictColumn) : Table :=
  left.codes.flatMap fun a =>
    (right.codes.filter (· == a)).map fun _ =>
      let value := left.codec.decodeOpt a
      [value, value]

theorem DictColumn.joinCodes_correct (left right : DictColumn) (hl : left.ValidCodes)
    (hr : right.ValidCodes) (same : left.codec = right.codec) (hinj : left.codec.Injective) :
    left.joinCodes right =
      joinRows .inner (.notDistinct (.col 0) (.col 1))
        (unaryRows left.decodeAll) (unaryRows right.decodeAll) := by
  simp only [joinCodes, joinRows, unaryRows, decodeAll, List.filter_flatMap,
    List.flatMap_map, List.map_map, Function.comp_def, List.cons_append, List.nil_append,
    List.filter_map]
  apply List.flatMap_congr
  intro a ha
  have he : ∀ b ∈ right.codes,
      test (.notDistinct (.col 0) (.col 1)) [left.codec.decodeOpt a, right.codec.decodeOpt b] =
        (b == a) := by
    intro b hb
    apply Bool.eq_iff_iff.mpr
    rw [test_notDistinct_iff, beq_iff_eq]
    change left.codec.decodeOpt a = right.codec.decodeOpt b ↔ b = a
    have hv := hr _ hb
    rw [← same] at hv ⊢
    exact (DictCodec.decodeOpt_eq_iff hinj (hl _ ha) hv).trans eq_comm
  rw [List.filter_congr he]
  apply List.map_congr_left
  intro b hb
  have hba := eq_of_beq (List.mem_filter.mp hb).2
  rw [hba, same]

def sharedJoin (encoded : (t : Table) → Option (FilterAccess t)) (left right : Table) :
    Option { t : Table // t = joinRows .inner (.notDistinct (.col 0) (.col 1)) left right } := do
  let .dictionary l hl h1 ← encoded left | none
  let .dictionary r hr h2 ← encoded right | none
  if h : l.codec = r.codec then
    if h' : l.codec.entries.Nodup ∧ Cell.null ∉ l.codec.entries then
      return ⟨l.joinCodes r, by rw [l.joinCodes_correct r hl hr h h', h1, h2]⟩
    else none
  else none

def DictColumn.key (dc : DictColumn) (c : Option Nat) : Row := [dc.codec.decodeOpt c]

theorem DictColumn.key_eq (dc : DictColumn) (valid : dc.ValidCodes) (inj : dc.codec.Injective)
    (a : Option Nat) (ha : a ∈ dc.codes) (b : Option Nat) (hb : b ∈ dc.codes) :
    dc.key a = dc.key b ↔ a = b := by
  simp only [key, List.cons.injEq, and_true]
  exact DictCodec.decodeOpt_eq_iff inj (valid _ ha) (valid _ hb)

theorem DictColumn.keys_distinct (dc : DictColumn) (valid : dc.ValidCodes)
    (inj : dc.codec.Injective) :
    (dc.codes.map dc.key).eraseDups = dc.codes.eraseDups.map dc.key := by
  suffices h : ∀ (xs acc : List (Option Nat)), xs ⊆ dc.codes → acc ⊆ dc.codes →
      List.eraseDups.loop (xs.map dc.key) (acc.map dc.key) =
      (List.eraseDups.loop xs acc).map dc.key from h dc.codes [] (by simp) (by simp)
  intro xs
  induction xs with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    intro acc hx ha
    have hm : (acc.map dc.key).elem (dc.key a) = acc.elem a := by
      change (acc.map dc.key).contains (dc.key a) = acc.contains a
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map]
      constructor
      · rintro ⟨b,hb,h⟩
        rw [← (dc.key_eq valid inj b (ha hb) a (hx (by simp))).mp h]
        exact hb
      · exact fun h => ⟨_, h, rfl⟩
    simp only [List.map_cons, List.eraseDups.loop, hm]
    have ht : xs ⊆ dc.codes := fun _ h => hx (List.mem_cons_of_mem _ h)
    split
    · exact ih acc ht ha
    · exact ih (a :: acc) ht (by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|h
        · exact hx (by simp)
        · exact ha h)

private def slot : Option Nat → Nat
  | none => 0
  | some n => n+1

private theorem slot_eq (a b : Option Nat) : slot a = slot b ↔ a = b := by
  cases a <;> cases b <;> simp [slot]

private def tally (init : Array Nat) (codes : List (Option Nat)) :=
  codes.foldl (fun arr c => arr.modify (slot c) (· + 1)) init

private theorem tally_eq (codes : List (Option Nat)) (a : Option Nat)
    (init : Array Nat) (k : Nat) (hk : init[slot a]? = some k) :
    (tally init codes)[slot a]? = some (k + codes.countP (· == a)) := by
  induction codes generalizing init k with
  | nil => exact hk
  | cons b bs ih =>
    change (tally (init.modify (slot b) (· + 1)) bs)[slot a]? = _
    rw [List.countP_cons]
    by_cases h : b = a
    · rw [ih _ (k+1) (by simp [Array.getElem?_modify, h, hk])]
      simp [h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · rw [ih _ k (by simp [Array.getElem?_modify, slot_eq, h, hk])]
      simp [h]

def DictColumn.frequencies (dc : DictColumn) :=
  tally (Array.replicate (dc.codec.entries.length+1) 0) dc.codes

theorem DictColumn.frequency_eq (dc : DictColumn) (valid : dc.ValidCodes)
    (a : Option Nat) (ha : a ∈ dc.codes) :
    dc.frequencies[slot a]?.getD 0 = dc.codes.countP (· == a) := by
  have h : slot a < dc.codec.entries.length+1 := by
    cases a with
    | none => simp [slot]
    | some i => exact Nat.succ_lt_succ (valid _ ha i rfl)
  unfold frequencies
  rw [tally_eq _ _ _ 0 (by simp [Array.getElem?_replicate, h])]
  simp

def DictColumn.groupCodes (dc : DictColumn) (counts : Bool) : Table :=
  let freq := if counts then dc.frequencies else #[]
  dc.codes.eraseDups.map fun c =>
    if counts then dc.key c ++ [.num (freq[slot c]?.getD 0)] else dc.key c

def byCode (counts : Bool) : Grouping :=
  { keys := [.col 0], calls := if counts then [{fn := .count}] else [] }

theorem DictColumn.groups_correct (dc : DictColumn) (valid : dc.ValidCodes)
    (inj : dc.codec.Injective) (counts : Bool) :
    dc.groupCodes counts = (byCode counts).run (unaryRows dc.decodeAll) := by
  have hk : (unaryRows dc.decodeAll).map (fun r => [Row.atCol r 0]) = dc.codes.map dc.key := by
    simp [unaryRows, decodeAll, Function.comp_def, key, Row.atCol]
  simp [byCode, Grouping.run, project, Expr.eval, hk, groupCodes, dc.keys_distinct valid inj]
  intro a ha
  have ha' := SetEq.mem_eraseDups.mp ha
  have hn : (dc.codes.countP (· == a)) =
      ((unaryRows dc.decodeAll).filter (fun r => [r.atCol 0] == dc.key a)).length := by
    rw [← List.countP_eq_length_filter, unaryRows, decodeAll, List.countP_map, List.countP_map]
    apply List.countP_congr
    intro b hb
    change (b == a) = true ↔ (dc.key b == dc.key a) = true
    simp only [beq_iff_eq, dc.key_eq valid inj b hb a ha']
  cases counts <;> simp [AggCall.run, orderRows, test, Pred.eval, Truth.accept, Aggregate.eval, count, dc.frequency_eq valid a ha', hn]

def dictGroup (encoded : (t : Table) → Option (FilterAccess t)) (spec : Grouping)
    (rows : Table) : Option { t : Table // t = spec.run rows } := do
  let counts := !spec.calls.isEmpty
  if hg : spec = byCode counts then
    let .dictionary dc valid covers ← encoded rows | none
    if inj : dc.codec.entries.Nodup ∧ Cell.null ∉ dc.codec.entries then
      return ⟨dc.groupCodes counts, by rw [dc.groups_correct valid inj, covers, ← hg]⟩
    else none
  else none

def projectCodes (encoded : (t : Table) → Option (FilterAccess t)) (es : List Expr) (t : Table) :
    Option { result : Table // result = t.map (project es) } := do
  let .dictionary dc valid covers ← encoded t | none
  return ⟨dc.mapCodes (fun c => project es [c]), by
    rw [dc.mapCodes_eq_map _ valid, ← covers]
    simp [unaryRows, Function.comp_def]⟩

end SummonDB.Storage
