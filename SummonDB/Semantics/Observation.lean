import Mathlib.Data.List.Perm.Basic
import SummonDB.Semantics.Ordering

namespace SummonDB

/-!
# Relational Observation and Equivalence Hierarchy

Defines reusable table-level observation relations:
- `ExactEq`: exact sequence equality (`t₁ = t₂`)
- `OrderModuloTies keys`: same bag and identical sort-key projection sequence
- `BagEq`: multiset / permutation equality (`t₁.Perm t₂`)
- `SetEq`: set membership equality (`∀ r, r ∈ t₁ ↔ r ∈ t₂`)

Also defines `Observation`, its refinement preorder `Observation.Refines`, and
assumption-conditioned equivalence `RelUnder P obs f g` for passes justified by
database invariants or constraints.
-/

def ExactEq (t₁ t₂ : Table) : Prop := t₁ = t₂

def BagEq (t₁ t₂ : Table) : Prop := t₁.Perm t₂

def SetEq (t₁ t₂ : Table) : Prop := ∀ r, r ∈ t₁ ↔ r ∈ t₂

def keyTuple (keys : List SortKey) (r : Row) : Row :=
  keys.map fun k => Row.atCol r k.col

def OrderModuloTies (keys : List SortKey) (t₁ t₂ : Table) : Prop :=
  BagEq t₁ t₂ ∧ t₁.map (keyTuple keys) = t₂.map (keyTuple keys)

inductive Observation where
  | exact
  | orderModuloTies (keys : List SortKey)
  | bag
  | set
  deriving Repr, DecidableEq

def Observation.Rel : Observation → Table → Table → Prop
  | .exact => ExactEq
  | .orderModuloTies keys => OrderModuloTies keys
  | .bag => BagEq
  | .set => SetEq

def Observation.Refines (strong weak : Observation) : Prop :=
  ∀ t₁ t₂, strong.Rel t₁ t₂ → weak.Rel t₁ t₂

/-- Equivalence of two database-indexed table denotations under explicit DB assumptions `P`. -/
def RelUnder (P : DB → Prop) (obs : Observation) (f g : DB → Table) : Prop :=
  ∀ db, P db → obs.Rel (f db) (g db)

/-! ## Equivalence properties -/

namespace ExactEq

theorem refl (t : Table) : ExactEq t t := rfl
theorem symm {t₁ t₂ : Table} (h : ExactEq t₁ t₂) : ExactEq t₂ t₁ := Eq.symm h
theorem trans {t₁ t₂ t₃ : Table} (h₁ : ExactEq t₁ t₂) (h₂ : ExactEq t₂ t₃) : ExactEq t₁ t₃ :=
  Eq.trans h₁ h₂

theorem equivalence : Equivalence ExactEq :=
  ⟨refl, symm, trans⟩

end ExactEq

namespace BagEq

theorem refl (t : Table) : BagEq t t := List.Perm.refl t
theorem symm {t₁ t₂ : Table} (h : BagEq t₁ t₂) : BagEq t₂ t₁ := List.Perm.symm h
theorem trans {t₁ t₂ t₃ : Table} (h₁ : BagEq t₁ t₂) (h₂ : BagEq t₂ t₃) : BagEq t₁ t₃ :=
  List.Perm.trans h₁ h₂

theorem equivalence : Equivalence BagEq :=
  ⟨refl, symm, trans⟩

theorem iff_count {t₁ t₂ : Table} : BagEq t₁ t₂ ↔ ∀ r, t₁.count r = t₂.count r := by
  have hcount : ∀ (t : Table) (r : Row),
      t.count r = @List.count Row instBEqOfDecidableEq r t := by
    intro t r
    induction t with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.count_cons, ih]
      by_cases h : x = r
      · subst h; simp
      · have h1 : (x == r) = false := beq_false_of_ne h
        have h2 : (@BEq.beq Row instBEqOfDecidableEq x r) = false := by
          simp [BEq.beq, h]
        rw [h1, h2]
  simpa only [hcount] using (List.perm_iff_count (l₁ := t₁) (l₂ := t₂))

theorem length_eq {t₁ t₂ : Table} (h : BagEq t₁ t₂) : t₁.length = t₂.length :=
  List.Perm.length_eq h

theorem mem_iff {t₁ t₂ : Table} (h : BagEq t₁ t₂) (r : Row) : r ∈ t₁ ↔ r ∈ t₂ :=
  List.Perm.mem_iff h

theorem nil_iff {t₁ t₂ : Table} (h : BagEq t₁ t₂) : t₁ = [] ↔ t₂ = [] :=
  ⟨fun h₁ => by subst h₁; exact (List.Perm.nil_eq h).symm,
   fun h₂ => by subst h₂; exact (List.Perm.nil_eq h.symm).symm⟩

theorem isEmpty_eq {t₁ t₂ : Table} (h : BagEq t₁ t₂) : t₁.isEmpty = t₂.isEmpty := by
  cases t₁ with
  | nil =>
    have h₂ : t₂ = [] := (nil_iff h).mp rfl
    subst h₂; rfl
  | cons a as =>
    cases t₂ with
    | nil =>
      have h₁ : a :: as = [] := (nil_iff h).mpr rfl
      cases h₁
    | cons _ _ => rfl

theorem contains_eq {t₁ t₂ : Table} (h : BagEq t₁ t₂) (r : Row) :
    t₁.contains r = t₂.contains r := by
  simp [List.contains_iff_mem, h.mem_iff]

theorem erase {t₁ t₂ : Table} (h : BagEq t₁ t₂) (r : Row) :
    BagEq (t₁.erase r) (t₂.erase r) := by
  have herase : ∀ (t : Table), t.erase r = @List.erase Row instBEqOfDecidableEq t r := by
    intro t
    induction t with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.erase_cons]
      by_cases hxr : x = r
      · subst hxr; simp
      · have h1 : (x == r) = false := beq_false_of_ne hxr
        have h2 : (@BEq.beq Row instBEqOfDecidableEq x r) = false := by
          simp [BEq.beq, hxr]
        rw [h1, h2]
        simp [ih]
  rw [herase t₁, herase t₂]
  exact List.Perm.erase r h

theorem map (f : Row → Row) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (t₁.map f) (t₂.map f) :=
  List.Perm.map f h

theorem filter (p : Row → Bool) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (t₁.filter p) (t₂.filter p) :=
  List.Perm.filter p h

theorem filterMap {α : Type} (f : Row → Option α) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    (t₁.filterMap f).Perm (t₂.filterMap f) :=
  List.Perm.filterMap f h

theorem append {l₁ l₂ r₁ r₂ : Table} (hl : BagEq l₁ l₂) (hr : BagEq r₁ r₂) :
    BagEq (l₁ ++ r₁) (l₂ ++ r₂) :=
  List.Perm.append hl hr

theorem flatMap_left (f : Row → Table) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (t₁.flatMap f) (t₂.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact List.Perm.append (List.Perm.refl (f x)) ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (List.Perm.refl _)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem flatMap_right {f g : Row → Table} (t : Table)
    (hfg : ∀ r ∈ t, BagEq (f r) (g r)) :
    BagEq (t.flatMap f) (t.flatMap g) := by
  induction t with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append (hfg x (by simp)) (ih fun r hr => hfg r (by simp [hr]))

theorem flatMap_congr {f g : Row → Table} {t₁ t₂ : Table}
    (ht : BagEq t₁ t₂) (hfg : ∀ r ∈ t₁, BagEq (f r) (g r)) :
    BagEq (t₁.flatMap f) (t₂.flatMap g) :=
  (flatMap_right t₁ hfg).trans (flatMap_left g ht)

end BagEq

namespace SetEq

theorem refl (t : Table) : SetEq t t := fun _ => Iff.rfl
theorem symm {t₁ t₂ : Table} (h : SetEq t₁ t₂) : SetEq t₂ t₁ := fun r => (h r).symm
theorem trans {t₁ t₂ t₃ : Table} (h₁ : SetEq t₁ t₂) (h₂ : SetEq t₂ t₃) : SetEq t₁ t₃ :=
  fun r => (h₁ r).trans (h₂ r)

theorem equivalence : Equivalence SetEq :=
  ⟨refl, symm, trans⟩

theorem nil_iff {t₁ t₂ : Table} (h : SetEq t₁ t₂) : t₁ = [] ↔ t₂ = [] := by
  constructor
  · intro h₁
    subst h₁
    cases t₂ with
    | nil => rfl
    | cons x _ =>
      have : x ∈ ([] : Table) := (h x).mpr (by simp)
      cases this
  · intro h₂
    subst h₂
    cases t₁ with
    | nil => rfl
    | cons x _ =>
      have : x ∈ ([] : Table) := (h x).mp (by simp)
      cases this

theorem isEmpty_eq {t₁ t₂ : Table} (h : SetEq t₁ t₂) : t₁.isEmpty = t₂.isEmpty := by
  cases t₁ with
  | nil =>
    have h₂ : t₂ = [] := (nil_iff h).mp rfl
    subst h₂; rfl
  | cons a as =>
    cases t₂ with
    | nil =>
      have h₁ : a :: as = [] := (nil_iff h).mpr rfl
      cases h₁
    | cons _ _ => rfl

theorem contains_eq {t₁ t₂ : Table} (h : SetEq t₁ t₂) (r : Row) :
    t₁.contains r = t₂.contains r := by
  simp [List.contains_iff_mem, h r]

theorem any_eq (p : Row → Bool) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    t₁.any p = t₂.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨r, hr, hp⟩ => ⟨r, (h r).mp hr, hp⟩, fun ⟨r, hr, hp⟩ => ⟨r, (h r).mpr hr, hp⟩⟩

theorem all_eq (p : Row → Bool) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    t₁.all p = t₂.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hp r hr => hp r ((h r).mpr hr), fun hp r hr => hp r ((h r).mp hr)⟩

theorem map (f : Row → Row) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (t₁.map f) (t₂.map f) := by
  intro r
  simp only [List.mem_map]
  exact ⟨fun ⟨x, hx, hfx⟩ => ⟨x, (h x).mp hx, hfx⟩, fun ⟨x, hx, hfx⟩ => ⟨x, (h x).mpr hx, hfx⟩⟩

theorem filter (p : Row → Bool) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (t₁.filter p) (t₂.filter p) := by
  intro r
  simp only [List.mem_filter, h r]

theorem append {l₁ l₂ r₁ r₂ : Table} (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    SetEq (l₁ ++ r₁) (l₂ ++ r₂) := by
  intro r
  simp only [List.mem_append, hl r, hr r]

theorem flatMap_congr {f g : Row → Table} {t₁ t₂ : Table}
    (ht : SetEq t₁ t₂) (hfg : ∀ r ∈ t₁, SetEq (f r) (g r)) :
    SetEq (t₁.flatMap f) (t₂.flatMap g) := by
  intro y
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, (ht x).mp hx, (hfg x hx y).mp hy⟩
  · rintro ⟨x, hx, hy⟩
    have hx₁ : x ∈ t₁ := (ht x).mpr hx
    exact ⟨x, hx₁, (hfg x hx₁ y).mpr hy⟩

private theorem mem_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] (xs acc : List α) (x : α) :
    x ∈ List.eraseDups.loop xs acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil =>
    simp [List.eraseDups.loop]
  | cons a as ih =>
    unfold List.eraseDups.loop
    split
    · rename_i hmem
      have ha : a ∈ acc := by
        simpa [List.elem_iff] using hmem
      rw [ih acc]
      constructor
      · rintro (h | h)
        · exact Or.inl (List.mem_cons_of_mem a h)
        · exact Or.inr h
      · rintro (h | h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr ha
          · exact Or.inl h'
        · exact Or.inr h
    · rw [ih (a :: acc)]
      simp only [List.mem_cons]
      tauto

private theorem nodup_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α]
    (xs acc : List α) (hacc : acc.Nodup) :
    (List.eraseDups.loop xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    simpa [List.eraseDups.loop] using (List.Perm.nodup_iff (List.reverse_perm acc)).mpr hacc
  | cons a as ih =>
    unfold List.eraseDups.loop
    split
    · exact ih acc hacc
    · rename_i hmem
      have hnot : a ∉ acc := by
        intro ha
        have helem : List.elem a acc = true := by simpa [List.elem_iff] using ha
        rw [helem] at hmem
        cases hmem
      exact ih (a :: acc) (List.nodup_cons.mpr ⟨hnot, hacc⟩)

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDups_loop xs [] List.nodup_nil

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α} :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  simpa [List.eraseDups] using mem_eraseDups_loop xs [] x

theorem eraseDups_self (t : Table) : SetEq t.eraseDups t :=
  fun _ => mem_eraseDups

theorem eraseDups_congr {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq t₁.eraseDups t₂.eraseDups :=
  fun r => (mem_eraseDups.trans (h r)).trans mem_eraseDups.symm

/-- Duplicate elimination upgrades `SetEq` inputs to `BagEq` outputs! -/
theorem toBagEq_eraseDups {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    BagEq t₁.eraseDups t₂.eraseDups := by
  exact (List.perm_ext_iff_of_nodup (nodup_eraseDups t₁) (nodup_eraseDups t₂)).mpr
    (eraseDups_congr h)

end SetEq

/-! ## OrderModuloTies laws -/

namespace OrderModuloTies

theorem refl (keys : List SortKey) (t : Table) : OrderModuloTies keys t t :=
  ⟨BagEq.refl t, rfl⟩

theorem symm {keys : List SortKey} {t₁ t₂ : Table}
    (h : OrderModuloTies keys t₁ t₂) : OrderModuloTies keys t₂ t₁ :=
  ⟨h.1.symm, h.2.symm⟩

theorem trans {keys : List SortKey} {t₁ t₂ t₃ : Table}
    (h₁ : OrderModuloTies keys t₁ t₂) (h₂ : OrderModuloTies keys t₂ t₃) :
    OrderModuloTies keys t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem equivalence (keys : List SortKey) : Equivalence (OrderModuloTies keys) :=
  ⟨refl keys, symm, trans⟩

theorem length_eq {keys : List SortKey} {t₁ t₂ : Table}
    (h : OrderModuloTies keys t₁ t₂) : t₁.length = t₂.length :=
  h.1.length_eq

theorem nil_iff_BagEq {t₁ t₂ : Table} : OrderModuloTies [] t₁ t₂ ↔ BagEq t₁ t₂ := by
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    have hlen : t₁.length = t₂.length := h.length_eq
    have hmap : ∀ t : Table, t.map (keyTuple []) = List.replicate t.length [] := by
      intro t
      induction t with
      | nil => rfl
      | cons _ xs ih => simp [keyTuple, ih, List.replicate_succ]
    rw [hmap, hmap, hlen]

private theorem compareRows_eq_of_keyTuple_eq {keys : List SortKey} {a b : Row}
    (h : keyTuple keys a = keyTuple keys b) : compareRows a b keys = .eq := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [keyTuple, List.map_cons, List.cons.injEq] at h
    simp only [compareRows, SortKey.compareRows, h.1, ↓reduceIte]
    exact ih h.2

/-- Every position in two `OrderModuloTies keys`-equivalent tables compares `.eq` on `keys`. -/
theorem compareRows_at {keys : List SortKey} {t₁ t₂ : Table}
    (h : OrderModuloTies keys t₁ t₂) (i : Nat)
    (h₁ : i < t₁.length) (h₂ : i < t₂.length) :
    compareRows t₁[i] t₂[i] keys = .eq := by
  apply compareRows_eq_of_keyTuple_eq
  have hget := congrArg (fun l => l[i]?) h.2
  simp [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at hget
  exact hget

/-- A filter whose predicate depends only on `keyTuple keys` preserves `OrderModuloTies keys`. -/
theorem filter_of_keyDetermined {keys : List SortKey} {p : Row → Bool}
    (hp : ∀ a b, keyTuple keys a = keyTuple keys b → p a = p b)
    {t₁ t₂ : Table} (h : OrderModuloTies keys t₁ t₂) :
    OrderModuloTies keys (t₁.filter p) (t₂.filter p) := by
  refine ⟨BagEq.filter p h.1, ?_⟩
  have hmap := h.2
  clear h
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | cons _ _ => simp at hmap
  | cons x xs ih =>
    cases t₂ with
    | nil => simp at hmap
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hpxy : p x = p y := hp x y hmap.1
      simp only [List.filter_cons, hpxy]
      cases hpy : p y
      · exact ih hmap.2
      · simp [hmap.1, ih hmap.2]

end OrderModuloTies

/-! ## Observation hierarchy and refinement laws -/

theorem ExactEq.toOrderModuloTies {keys : List SortKey} {t₁ t₂ : Table}
    (h : ExactEq t₁ t₂) : OrderModuloTies keys t₁ t₂ := by
  subst h; exact OrderModuloTies.refl keys t₁

theorem OrderModuloTies.toBagEq {keys : List SortKey} {t₁ t₂ : Table}
    (h : OrderModuloTies keys t₁ t₂) : BagEq t₁ t₂ := h.1

theorem BagEq.toSetEq {t₁ t₂ : Table} (h : BagEq t₁ t₂) : SetEq t₁ t₂ :=
  fun r => h.mem_iff r

theorem ExactEq.toBagEq {t₁ t₂ : Table} (h : ExactEq t₁ t₂) : BagEq t₁ t₂ := by
  subst h; exact BagEq.refl t₁

theorem ExactEq.toSetEq {t₁ t₂ : Table} (h : ExactEq t₁ t₂) : SetEq t₁ t₂ := by
  subst h; exact SetEq.refl t₁

theorem BagEq.eraseDups {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq t₁.eraseDups t₂.eraseDups :=
  SetEq.toBagEq_eraseDups h.toSetEq

namespace Observation

theorem rel_equivalence (obs : Observation) : Equivalence obs.Rel := by
  cases obs with
  | exact => exact ExactEq.equivalence
  | orderModuloTies keys => exact OrderModuloTies.equivalence keys
  | bag => exact BagEq.equivalence
  | set => exact SetEq.equivalence

theorem Refines.refl (obs : Observation) : obs.Refines obs :=
  fun _ _ h => h

theorem Refines.trans {a b c : Observation}
    (hab : a.Refines b) (hbc : b.Refines c) : a.Refines c :=
  fun t₁ t₂ h => hbc t₁ t₂ (hab t₁ t₂ h)

theorem exact_refines (obs : Observation) : Observation.exact.Refines obs := by
  intro t₁ t₂ h
  cases obs with
  | exact => exact h
  | orderModuloTies _ => exact h.toOrderModuloTies
  | bag => exact h.toBagEq
  | set => exact h.toSetEq

theorem orderModuloTies_refines_bag (keys : List SortKey) :
    (Observation.orderModuloTies keys).Refines .bag :=
  fun _ _ h => h.toBagEq

theorem bag_refines_set : Observation.bag.Refines .set :=
  fun _ _ h => h.toSetEq

theorem orderModuloTies_refines_set (keys : List SortKey) :
    (Observation.orderModuloTies keys).Refines .set :=
  (orderModuloTies_refines_bag keys).trans bag_refines_set

end Observation

namespace RelUnder

theorem refl (P : DB → Prop) (obs : Observation) (f : DB → Table) :
    RelUnder P obs f f :=
  fun db _ => (obs.rel_equivalence).refl (f db)

theorem symm {P : DB → Prop} {obs : Observation} {f g : DB → Table}
    (h : RelUnder P obs f g) : RelUnder P obs g f :=
  fun db hp => (obs.rel_equivalence).symm (h db hp)

theorem trans {P : DB → Prop} {obs : Observation} {f g k : DB → Table}
    (h₁ : RelUnder P obs f g) (h₂ : RelUnder P obs g k) : RelUnder P obs f k :=
  fun db hp => (obs.rel_equivalence).trans (h₁ db hp) (h₂ db hp)

theorem weaken_obs {P : DB → Prop} {strong weak : Observation}
    (href : strong.Refines weak) {f g : DB → Table}
    (h : RelUnder P strong f g) : RelUnder P weak f g :=
  fun db hp => href _ _ (h db hp)

theorem weaken_assumption {P Q : DB → Prop} {obs : Observation}
    (himp : ∀ db, Q db → P db) {f g : DB → Table}
    (h : RelUnder P obs f g) : RelUnder Q obs f g :=
  fun db hq => h db (himp db hq)

end RelUnder

/-! ## Strict separation witnesses between observation levels -/

theorem BagEq_not_implies_ExactEq :
    ∃ t₁ t₂ : Table, BagEq t₁ t₂ ∧ ¬ ExactEq t₁ t₂ := by
  refine ⟨[[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  unfold ExactEq; decide

theorem SetEq_not_implies_BagEq :
    ∃ t₁ t₂ : Table, SetEq t₁ t₂ ∧ ¬ BagEq t₁ t₂ := by
  refine ⟨[[1], [1]], [[1]], ?_, ?_⟩
  · intro r; simp
  · intro h
    have hlen := h.length_eq
    simp at hlen

theorem OrderModuloTies_not_implies_ExactEq :
    ∃ (keys : List SortKey) (t₁ t₂ : Table),
      OrderModuloTies keys t₁ t₂ ∧ ¬ ExactEq t₁ t₂ := by
  refine ⟨[{col := 0}], [[1, 10], [1, 20]], [[1, 20], [1, 10]], ?_, ?_⟩
  · exact ⟨List.Perm.swap [1, 20] [1, 10] [], by decide⟩
  · unfold ExactEq; decide

theorem BagEq_not_implies_OrderModuloTies :
    ∃ (keys : List SortKey) (t₁ t₂ : Table),
      BagEq t₁ t₂ ∧ ¬ OrderModuloTies keys t₁ t₂ := by
  refine ⟨[{col := 0}], [[1], [2]], [[2], [1]], List.Perm.swap [2] [1] [], ?_⟩
  intro ⟨_, hmap⟩
  revert hmap
  decide

/-- An arbitrary filter (not key-determined) does not preserve `OrderModuloTies` on
    non-contiguous interleaved rows. -/
theorem OrderModuloTies_filter_not_preserved_general :
    ∃ (keys : List SortKey) (p : Row → Bool) (t₁ t₂ : Table),
      OrderModuloTies keys t₁ t₂ ∧ ¬ OrderModuloTies keys (t₁.filter p) (t₂.filter p) := by
  refine ⟨[{col := 0}], fun r => Row.atCol r 1 == 10,
    [[1, 10], [2, 10], [1, 20]], [[1, 20], [2, 10], [1, 10]], ?_, ?_⟩
  · refine ⟨?_, by decide⟩
    have h1 : ([[1, 10], [2, 10], [1, 20]] : Table).Perm [[2, 10], [1, 10], [1, 20]] :=
      List.Perm.swap [2, 10] [1, 10] [[1, 20]]
    have h2 : ([[2, 10], [1, 10], [1, 20]] : Table).Perm [[2, 10], [1, 20], [1, 10]] :=
      List.Perm.cons [2, 10] (List.Perm.swap [1, 20] [1, 10] [])
    have h3 : ([[2, 10], [1, 20], [1, 10]] : Table).Perm [[1, 20], [2, 10], [1, 10]] :=
      List.Perm.swap [1, 20] [2, 10] [[1, 10]]
    exact h1.trans (h2.trans h3)
  · intro ⟨_, hmap⟩
    revert hmap
    decide

end SummonDB
