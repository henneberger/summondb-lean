import SummonDB.IR.Types.Schema
import SummonDB.Semantics.Evaluation
import SummonDB.Semantics.Equivalence.Global

namespace SummonDB

/-!
# Semantic Type Conformance

Defines `Table.Conforms` and `DB.Conforms` against `IR/Types/Schema` and establishes
reusable row, cell, `Option` `mapM`, and table-level conformance transport laws.
-/

/-- Every row in `rows` is accepted by schema `s`. Empty tables conform to any schema. -/
def Table.Conforms (rows : Table) (s : Schema) : Prop :=
  rows.all s.accepts = true

/-- Every table declared in `sources` conforms to its declared schema in `db`. -/
def DB.Conforms (db : DB) (sources : Schemas) : Prop :=
  ∀ name s, sources name = some s → Table.Conforms (db name) s

/-! ## Scalar and DataType acceptance lemmas -/

@[simp] theorem ScalarType.accepts_null (k : ScalarType) :
    k.accepts .null = true := by
  simp [ScalarType.accepts]

@[simp] theorem ScalarType.accepts_self (a : Atom) :
    a.kind.accepts a = true := by
  simp [ScalarType.accepts]

@[simp] theorem DataType.accepts_null (t : DataType) :
    t.accepts .null = true := by
  simp [DataType.accepts]

@[simp] theorem DataType.accepts_num (q : ℚ) :
    DataType.number.accepts (.num q) = true := by
  simp [DataType.accepts, DataType.number, Cell.num, ScalarType.accepts, Atom.kind]

theorem DataType.accepts_scalar_self (a : Atom) :
    (DataType.scalar a.kind).accepts (.scalar a) = true := by
  simp [DataType.accepts]

/-! ## Row-level `Schema.accepts` lemmas -/

@[simp] theorem Schema.accepts_nil :
    Schema.accepts [] [] = true := rfl

theorem Schema.accepts_cons (t : DataType) (s : Schema) (x : Cell) (r : Row) :
    Schema.accepts (t :: s) (x :: r) = (t.accepts x && s.accepts r) := by
  simp [Schema.accepts, Bool.and_left_comm, Bool.and_assoc]

theorem Schema.accepts_iff {s : Schema} {r : Row} :
    s.accepts r = true ↔
      s.length = r.length ∧ ∀ (i : Nat) (hs : i < s.length) (hr : i < r.length),
        s[i].accepts r[i] = true := by
  constructor
  · intro h
    simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨h.1, fun i hs hr => ?_⟩
    have hmem : (s[i], r[i]) ∈ s.zip r := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hs, hr], by simp⟩
    exact h.2 (s[i], r[i]) hmem
  · rintro ⟨hlen, hall⟩
    simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨hlen, fun p hp => ?_⟩
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    simp only [List.length_zip, Nat.lt_min] at hi
    simpa using hall i hi.1 hi.2

theorem Schema.accepts_length {s : Schema} {r : Row} (h : s.accepts r = true) :
    r.length = s.length :=
  ((Schema.accepts_iff.mp h).1).symm

theorem Schema.accepts_getElem {s : Schema} {r : Row} (h : s.accepts r = true)
    (i : Nat) (hs : i < s.length) (hr : i < r.length) :
    s[i].accepts r[i] = true :=
  (Schema.accepts_iff.mp h).2 i hs hr

theorem Schema.accepts_getElem? {s : Schema} {r : Row} (h : s.accepts r = true)
    {i : Nat} {t : DataType} (hi : s[i]? = some t) :
    ∃ x, r[i]? = some x ∧ t.accepts x = true := by
  have hlt : i < s.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
    cases hi
  have hrlt : i < r.length := (Schema.accepts_length h).symm ▸ hlt
  have ht : s[i] = t := by
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hi
    exact hi
  refine ⟨r[i], List.getElem?_eq_getElem hrlt, ?_⟩
  rw [← ht]
  exact Schema.accepts_getElem h i hlt hrlt

theorem Schema.accepts_atCol {s : Schema} {r : Row} (h : s.accepts r = true)
    {i : Nat} {t : DataType} (hi : s[i]? = some t) :
    t.accepts (Row.atCol r i) = true := by
  rcases Schema.accepts_getElem? h hi with ⟨x, hrx, hacc⟩
  simpa [Row.atCol, hrx] using hacc

theorem Schema.accepts_append {s₁ s₂ : Schema} {r₁ r₂ : Row}
    (h₁ : s₁.accepts r₁ = true) (h₂ : s₂.accepts r₂ = true) :
    (s₁ ++ s₂).accepts (r₁ ++ r₂) = true := by
  simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h₁ h₂ ⊢
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  rw [List.zip_append h₁.1]
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact h₁.2 p hp1
  · exact h₂.2 p hp2

theorem Schema.accepts_replicate_null (s : Schema) :
    s.accepts (List.replicate s.length Cell.null) = true := by
  rw [Schema.accepts_iff]
  refine ⟨by simp, fun i hs hr => ?_⟩
  simp

theorem Schema.accepts_replicate_of_all {t : DataType} {r : Row}
    (h : ∀ x ∈ r, t.accepts x = true) :
    Schema.accepts (List.replicate r.length t) r = true := by
  rw [Schema.accepts_iff]
  refine ⟨by simp, fun i hs hr => ?_⟩
  simp only [List.getElem_replicate]
  exact h r[i] (List.getElem_mem hr)

theorem Schema.accepts_flatten_replicate {s : Schema} :
    ∀ {rows : Table}, (∀ r ∈ rows, s.accepts r = true) →
      Schema.accepts (List.replicate rows.length s).flatten rows.flatten = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [List.length_cons, List.replicate_succ, List.flatten_cons]
    exact Schema.accepts_append (h r (by simp))
      (Schema.accepts_flatten_replicate (fun x hx => h x (by simp [hx])))

/-- Masking arbitrary positions of an accepted row to `Cell.null` preserves schema acceptance. -/
theorem Schema.accepts_mask_null {s : Schema} {r : Row} (h : s.accepts r = true)
    (keep : Nat → Bool) :
    s.accepts (r.zipIdx.map fun (x, i) => if keep i then x else Cell.null) = true := by
  rw [Schema.accepts_iff]
  have hlen : r.length = s.length := Schema.accepts_length h
  refine ⟨by simp [hlen], fun i hs hr => ?_⟩
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  split
  · exact Schema.accepts_getElem h i hs (by omega)
  · exact DataType.accepts_null _

/-! ## Generic `Option` `mapM` / `List.map` / `List.Forall₂` transport -/

/-- General pairing of a successful `Option` `mapM` with a runtime `List.map`. -/
theorem List.forall₂_map_left_of_mapM {α β γ : Type} {f : α → Option β} {g : α → γ}
    {R : γ → β → Prop}
    (hrel : ∀ a b, f a = some b → R (g a) b) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      List.Forall₂ R (xs.map g) ys
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some rest =>
        rw [hx, hxs] at h
        cases h
        exact .cons (hrel x y hx) (List.forall₂_map_left_of_mapM hrel hxs)

/-- Row conformance from `List.Forall₂` between types and cells. -/
theorem Schema.accepts_of_forall₂ {s : Schema} {r : Row}
    (h : List.Forall₂ (fun x t => t.accepts x = true) r s) :
    s.accepts r = true := by
  induction h with
  | nil => rfl
  | @cons x t r s hxt _ ih =>
    rw [Schema.accepts_cons, hxt, ih]
    rfl

/-- General transport pairing a successful `Option` `mapM` schema inference with a runtime `List.map`. -/
theorem Schema.accepts_map_of_mapM {α : Type} {infer : α → Option DataType} {eval : α → Cell}
    (hsound : ∀ a t, infer a = some t → t.accepts (eval a) = true)
    {xs : List α} {s : Schema} (h : xs.mapM infer = some s) :
    s.accepts (xs.map eval) = true :=
  Schema.accepts_of_forall₂ (List.forall₂_map_left_of_mapM hsound h)

/-! ## Table-level `Table.Conforms` transport -/

namespace Table.Conforms

theorem iff_forall {rows : Table} {s : Schema} :
    rows.Conforms s ↔ ∀ r ∈ rows, s.accepts r = true := by
  simp [Table.Conforms, List.all_eq_true]

theorem of_forall {rows : Table} {s : Schema} (h : ∀ r ∈ rows, s.accepts r = true) :
    rows.Conforms s :=
  iff_forall.mpr h

theorem mem {rows : Table} {s : Schema} (h : rows.Conforms s) {r : Row} (hr : r ∈ rows) :
    s.accepts r = true :=
  iff_forall.mp h r hr

@[simp] theorem nil (s : Schema) : Table.Conforms [] s := rfl

theorem cons {r : Row} {rows : Table} {s : Schema}
    (hr : s.accepts r = true) (hrows : rows.Conforms s) :
    Table.Conforms (r :: rows) s :=
  of_forall fun x hx => by
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hr
    · exact hrows.mem htl

theorem of_subset {t₁ t₂ : Table} {s : Schema}
    (hsub : ∀ r ∈ t₁, r ∈ t₂) (h : t₂.Conforms s) :
    t₁.Conforms s :=
  of_forall fun r hr => h.mem (hsub r hr)

theorem of_perm {t₁ t₂ : Table} {s : Schema}
    (hp : t₁.Perm t₂) (h : t₂.Conforms s) :
    t₁.Conforms s :=
  of_subset (fun _ hr => hp.subset hr) h

theorem append {t₁ t₂ : Table} {s : Schema}
    (h₁ : t₁.Conforms s) (h₂ : t₂.Conforms s) :
    (t₁ ++ t₂).Conforms s :=
  of_forall fun r hr => by
    rcases List.mem_append.mp hr with h | h
    · exact h₁.mem h
    · exact h₂.mem h

theorem filter (p : Row → Bool) {t : Table} {s : Schema} (h : t.Conforms s) :
    Table.Conforms (t.filter p) s :=
  of_subset (fun _ hr => (List.mem_filter.mp hr).1) h

theorem orderRows (keys : List SortKey) {t : Table} {s : Schema} (h : t.Conforms s) :
    Table.Conforms (SummonDB.orderRows keys t) s :=
  of_perm (orderRows_perm keys t) h

theorem drop (offset : Nat) {t : Table} {s : Schema} (h : t.Conforms s) :
    Table.Conforms (t.drop offset) s :=
  of_subset (fun _ hr => List.mem_of_mem_drop hr) h

theorem limitRows (fetch : Option Nat) {t : Table} {s : Schema} (h : t.Conforms s) :
    Table.Conforms (SummonDB.limitRows fetch t) s := by
  cases fetch with
  | none => exact h
  | some _ => exact of_subset (fun _ hr => List.mem_of_mem_take hr) h

theorem eraseDups {t : Table} {s : Schema} (h : t.Conforms s) :
    Table.Conforms t.eraseDups s :=
  of_subset (fun _ hr => SetEq.mem_eraseDups.mp hr) h

theorem setRows (all : Bool) {t : Table} {s : Schema} (h : t.Conforms s) :
    Table.Conforms (SummonDB.setRows all t) s := by
  cases all
  · exact h.eraseDups
  · exact h

theorem mem_matchBag_left (keep : Bool) :
    ∀ (l r : Table) {x : Row}, x ∈ SummonDB.matchBag keep l r → x ∈ l
  | [], _, _, h => by cases h
  | a :: as, r, x, h => by
    unfold SummonDB.matchBag at h
    dsimp only at h
    split at h
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (mem_matchBag_left keep as _ htl)
    · exact List.mem_cons_of_mem a (mem_matchBag_left keep as _ h)

theorem matchBag (keep : Bool) {l r : Table} {s : Schema} (hl : l.Conforms s) :
    (SummonDB.matchBag keep l r).Conforms s :=
  of_subset (fun _ hx => mem_matchBag_left keep l r hx) hl

theorem flatMap {α : Type} {xs : List α} {f : α → Table} {s : Schema}
    (h : ∀ x ∈ xs, (f x).Conforms s) :
    Table.Conforms (xs.flatMap f) s :=
  of_forall fun r hr => by
    rcases List.mem_flatMap.mp hr with ⟨x, hx, hr'⟩
    exact (h x hx).mem hr'

theorem map {α : Type} {xs : List α} {f : α → Row} {s : Schema}
    (h : ∀ x ∈ xs, s.accepts (f x) = true) :
    Table.Conforms (xs.map f) s :=
  of_forall fun r hr => by
    rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
    exact h x hx

end Table.Conforms

end SummonDB
