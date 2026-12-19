import SummonDB.DAG.MultiRoot
import SummonDB.DAG.Reachability
import SummonDB.DAG.References
import SummonDB.Semantics.Refinement

namespace SummonDB.DAG

/-! ## 1. Per-Output Denotation and Uniform Multi-Root Refinement -/

/-- Evaluate the `k`-th ordered output of a `MultiRoot` (default empty table if out of bounds). -/
def MultiRoot.output (m : MultiRoot) (k : Nat) (db : DB) : Table :=
  read (m.eval db) k

theorem MultiRoot.eval_length (db : DB) (m : MultiRoot) :
    (m.eval db).length = m.roots.length :=
  evalRoots_length db m.graph m.roots

theorem MultiRoot.output_eq_read_root (m : MultiRoot) {k : Nat} (hk : k < m.roots.length) (db : DB) :
    m.output k db = read (tables db m.graph) m.roots[k] := by
  unfold MultiRoot.output read MultiRoot.eval
  rw [evalRoots_getElem?, List.getElem?_eq_getElem hk]
  rfl

theorem MultiRoot.output_eq_getElem (m : MultiRoot) {k : Nat} (hk : k < m.roots.length) (db : DB) :
    m.output k db = (m.eval db)[k]'(by simpa [MultiRoot.eval_length] using hk) := by
  unfold MultiRoot.output read
  have hlt : k < (m.eval db).length := by simpa [MultiRoot.eval_length] using hk
  rw [List.getElem?_eq_getElem hlt]
  rfl

theorem MultiRoot.output_eq_default_of_ge (m : MultiRoot) {k : Nat} (hk : m.roots.length ≤ k) (db : DB) :
    m.output k db = default := by
  unfold MultiRoot.output read
  have hge : (m.eval db).length ≤ k := by simpa [MultiRoot.eval_length] using hk
  rw [List.getElem?_eq_none hge]
  rfl

theorem MultiRoot.output_single_zero (g : Graph) (db : DB) :
    (MultiRoot.single g).output 0 db = DAG.eval db g := rfl

theorem MultiRoot.output_addRoot_lt (m : MultiRoot) (r : Nat) {k : Nat}
    (hk : k < m.roots.length) (db : DB) :
    (m.addRoot r).output k db = m.output k db := by
  have hk' : k < (m.addRoot r).roots.length := by
    simp only [MultiRoot.addRoot, List.length_append, List.length_singleton]
    omega
  rw [MultiRoot.output_eq_read_root (m.addRoot r) hk', MultiRoot.output_eq_read_root m hk]
  simp [MultiRoot.addRoot, List.getElem_append_left hk]

theorem MultiRoot.output_addRoot_last (m : MultiRoot) (r : Nat) (db : DB) :
    (m.addRoot r).output m.roots.length db = read (tables db m.graph) r := by
  have hk' : m.roots.length < (m.addRoot r).roots.length := by
    simp [MultiRoot.addRoot]
  rw [MultiRoot.output_eq_read_root (m.addRoot r) hk']
  simp [MultiRoot.addRoot]

/-- Ordered multi-root semantic refinement under DB precondition `P` and observation level `obs`:
`a` and `b` expose the same number of outputs, and every output index `k` satisfies
`RelUnder P obs` pointwise. -/
def Refines (P : DB → Prop) (obs : Observation) (a b : MultiRoot) : Prop :=
  a.roots.length = b.roots.length ∧
    ∀ k, k < a.roots.length → RelUnder P obs (a.output k) (b.output k)

namespace Refines

theorem roots_length_eq {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) : a.roots.length = b.roots.length :=
  h.1

theorem output_rel {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) {k : Nat} (hk : k < a.roots.length) :
    RelUnder P obs (a.output k) (b.output k) :=
  h.2 k hk

theorem output_rel_all {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) (k : Nat) :
    RelUnder P obs (a.output k) (b.output k) := by
  by_cases hk : k < a.roots.length
  · exact h.2 k hk
  · intro db _
    have hge₁ : a.roots.length ≤ k := Nat.le_of_not_lt hk
    have hge₂ : b.roots.length ≤ k := h.1 ▸ hge₁
    rw [a.output_eq_default_of_ge hge₁ db, b.output_eq_default_of_ge hge₂ db]
    exact obs.rel_equivalence.refl default

theorem root_rel {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) {k : Nat} (ha : k < a.roots.length) (hb : k < b.roots.length) :
    RelUnder P obs
      (fun db => read (tables db a.graph) a.roots[k])
      (fun db => read (tables db b.graph) b.roots[k]) := by
  intro db hp
  have hrel := h.2 k ha db hp
  rwa [a.output_eq_read_root ha db, b.output_eq_read_root hb db] at hrel

theorem of_roots_rel {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (hlen : a.roots.length = b.roots.length)
    (hroots : ∀ k (ha : k < a.roots.length) (hb : k < b.roots.length),
      RelUnder P obs
        (fun db => read (tables db a.graph) a.roots[k])
        (fun db => read (tables db b.graph) b.roots[k])) :
    Refines P obs a b := by
  refine ⟨hlen, fun k ha db hp => ?_⟩
  have hb : k < b.roots.length := hlen ▸ ha
  rw [a.output_eq_read_root ha db, b.output_eq_read_root hb db]
  exact hroots k ha hb db hp

theorem refl (P : DB → Prop) (obs : Observation) (a : MultiRoot) :
    Refines P obs a a :=
  ⟨rfl, fun k _ => RelUnder.refl P obs (a.output k)⟩

theorem symm {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) : Refines P obs b a :=
  ⟨h.1.symm, fun k hk => RelUnder.symm (h.2 k (h.1.symm ▸ hk))⟩

theorem trans {P obs a b c} (h : Refines P obs a b) (k : Refines P obs b c) :
    Refines P obs a c :=
  ⟨h.1.trans k.1, fun i hi => RelUnder.trans (h.2 i hi) (k.2 i (h.1 ▸ hi))⟩

theorem equivalence (P : DB → Prop) (obs : Observation) :
    Equivalence (Refines P obs) :=
  ⟨refl P obs, symm, trans⟩

theorem of_equivalent {P obs a b} (h : MultiRoot.Equivalent a b) :
    Refines P obs a b := by
  have hlen : a.roots.length = b.roots.length := by
    have heq := congrArg List.length (h (fun _ => []))
    simpa [MultiRoot.eval_length] using heq
  refine ⟨hlen, fun k _ db _ => ?_⟩
  have hout : a.output k db = b.output k db := by
    unfold MultiRoot.output
    rw [h db]
  exact Observation.exact_refines obs _ _ hout

theorem exact_iff {a b : MultiRoot} :
    Refines (fun _ => True) .exact a b ↔ MultiRoot.Equivalent a b := by
  constructor
  · intro ⟨hlen, hout⟩ db
    apply List.ext_getElem
    · simp [MultiRoot.eval_length, hlen]
    · intro k hk₁ hk₂
      have hk : k < a.roots.length := by simpa [MultiRoot.eval_length] using hk₁
      have hrel := hout k hk db trivial
      change a.output k db = b.output k db at hrel
      rwa [a.output_eq_getElem hk db, b.output_eq_getElem (hlen ▸ hk) db] at hrel
  · exact of_equivalent

theorem conditional_exact_iff {P : DB → Prop} {a b : MultiRoot} :
    Refines P .exact a b ↔ a.roots.length = b.roots.length ∧ ∀ db, P db → a.eval db = b.eval db := by
  constructor
  · intro ⟨hlen, hout⟩
    refine ⟨hlen, fun db hp => ?_⟩
    apply List.ext_getElem
    · simp [MultiRoot.eval_length, hlen]
    · intro k hk₁ hk₂
      have hk : k < a.roots.length := by simpa [MultiRoot.eval_length] using hk₁
      have hrel := hout k hk db hp
      change a.output k db = b.output k db at hrel
      rwa [a.output_eq_getElem hk db, b.output_eq_getElem (hlen ▸ hk) db] at hrel
  · rintro ⟨hlen, heval⟩
    refine ⟨hlen, fun k _ db hp => ?_⟩
    change read (a.eval db) k = read (b.eval db) k
    rw [heval db hp]

private theorem forall₂_iff_getElem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} :
    List.Forall₂ R xs ys ↔
      xs.length = ys.length ∧ ∀ i (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      simp only [List.forall₂_cons, ih, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨hab, hlen, hrest⟩
        refine ⟨hlen, fun i hx hy => ?_⟩
        cases i with
        | zero => exact hab
        | succ i => exact hrest i (by omega) (by omega)
      · rintro ⟨hlen, hall⟩
        refine ⟨hall 0 (by omega) (by omega), hlen, fun i hx hy => ?_⟩
        exact hall (i + 1) (by omega) (by omega)

theorem iff_forall₂ {P : DB → Prop} {obs : Observation} {a b : MultiRoot} :
    Refines P obs a b ↔
      a.roots.length = b.roots.length ∧ ∀ db, P db → List.Forall₂ obs.Rel (a.eval db) (b.eval db) := by
  constructor
  · intro ⟨hlen, hout⟩
    refine ⟨hlen, fun db hp => forall₂_iff_getElem.mpr ⟨?_, ?_⟩⟩
    · simp [MultiRoot.eval_length, hlen]
    · intro k hk₁ hk₂
      have hk : k < a.roots.length := by simpa [MultiRoot.eval_length] using hk₁
      have hrel := hout k hk db hp
      rwa [a.output_eq_getElem hk db, b.output_eq_getElem (hlen ▸ hk) db] at hrel
  · rintro ⟨hlen, hfa⟩
    refine ⟨hlen, fun k hk db hp => ?_⟩
    have ⟨_, hget⟩ := forall₂_iff_getElem.mp (hfa db hp)
    rw [a.output_eq_getElem hk db, b.output_eq_getElem (hlen ▸ hk) db]
    exact hget k (by simpa [MultiRoot.eval_length] using hk)
      (by simpa [MultiRoot.eval_length, hlen] using hk)

theorem single_iff {P : DB → Prop} {obs : Observation} {g u : Graph} :
    Refines P obs (.single g) (.single u) ↔
      RelUnder P obs (fun db => DAG.eval db g) (fun db => DAG.eval db u) := by
  constructor
  · intro h db hp
    exact h.2 0 (by simp [MultiRoot.single]) db hp
  · intro h
    refine ⟨rfl, fun k hk => ?_⟩
    simp only [MultiRoot.single, List.length_singleton] at hk
    have : k = 0 := by omega
    subst this
    exact h

theorem empty (P : DB → Prop) (obs : Observation) :
    Refines P obs .empty .empty :=
  refl P obs .empty

/-! ### Weakening Laws -/

theorem weaken_obs {P : DB → Prop} {strong weak : Observation}
    (href : strong.Refines weak) {a b : MultiRoot}
    (h : Refines P strong a b) : Refines P weak a b :=
  ⟨h.1, fun k hk => RelUnder.weaken_obs href (h.2 k hk)⟩

theorem weaken_assumption {P Q : DB → Prop} {obs : Observation}
    (himp : ∀ db, Q db → P db) {a b : MultiRoot}
    (h : Refines P obs a b) : Refines Q obs a b :=
  ⟨h.1, fun k hk => RelUnder.weaken_assumption himp (h.2 k hk)⟩

theorem weaken {P Q : DB → Prop} {strong weak : Observation}
    (himp : ∀ db, Q db → P db) (href : strong.Refines weak) {a b : MultiRoot}
    (h : Refines P strong a b) : Refines Q weak a b :=
  weaken_assumption himp (weaken_obs href h)

theorem of_exact {P : DB → Prop} (obs : Observation) {a b : MultiRoot}
    (h : Refines P .exact a b) : Refines P obs a b :=
  weaken_obs (Observation.exact_refines obs) h

theorem to_bag_of_orderModuloTies {P : DB → Prop} {keys : List SortKey} {a b : MultiRoot}
    (h : Refines P (.orderModuloTies keys) a b) : Refines P .bag a b :=
  weaken_obs (Observation.orderModuloTies_refines_bag keys) h

theorem to_set_of_bag {P : DB → Prop} {a b : MultiRoot}
    (h : Refines P .bag a b) : Refines P .set a b :=
  weaken_obs Observation.bag_refines_set h

theorem to_set_of_orderModuloTies {P : DB → Prop} {keys : List SortKey} {a b : MultiRoot}
    (h : Refines P (.orderModuloTies keys) a b) : Refines P .set a b :=
  weaken_obs (Observation.orderModuloTies_refines_set keys) h

/-! ### Structural MultiRoot Combinators -/

theorem addRoot {P : DB → Prop} {obs : Observation} {a b : MultiRoot} {r₁ r₂ : Nat}
    (h : Refines P obs a b)
    (hr : RelUnder P obs (fun db => read (tables db a.graph) r₁)
                         (fun db => read (tables db b.graph) r₂)) :
    Refines P obs (a.addRoot r₁) (b.addRoot r₂) := by
  have hlen : (a.addRoot r₁).roots.length = (b.addRoot r₂).roots.length := by
    simp [MultiRoot.addRoot, h.1]
  refine ⟨hlen, fun k hk db hp => ?_⟩
  simp only [MultiRoot.addRoot, List.length_append, List.length_singleton] at hk
  by_cases hlt : k < a.roots.length
  · rw [a.output_addRoot_lt r₁ hlt db, b.output_addRoot_lt r₂ (h.1 ▸ hlt) db]
    exact h.2 k hlt db hp
  · have heq : k = a.roots.length := by omega
    subst heq
    rw [a.output_addRoot_last r₁ db, h.1, b.output_addRoot_last r₂ db]
    exact hr db hp

theorem append_roots {P : DB → Prop} {obs : Observation} {g₁ g₂ : Graph}
    {rs₁ rs₂ ts₁ ts₂ : List Nat}
    (h₁ : Refines P obs ⟨g₁, rs₁⟩ ⟨g₂, rs₂⟩)
    (h₂ : Refines P obs ⟨g₁, ts₁⟩ ⟨g₂, ts₂⟩) :
    Refines P obs ⟨g₁, rs₁ ++ ts₁⟩ ⟨g₂, rs₂ ++ ts₂⟩ := by
  apply of_roots_rel
  · simp [h₁.1, h₂.1]
  · intro k ha hb db hp
    by_cases hlt : k < rs₁.length
    · have hlt₂ : k < rs₂.length := h₁.1 ▸ hlt
      simpa [List.getElem_append_left hlt, List.getElem_append_left hlt₂] using
        h₁.root_rel hlt hlt₂ db hp
    · have hge₁ : rs₁.length ≤ k := Nat.le_of_not_lt hlt
      have hge₂ : rs₂.length ≤ k := h₁.1 ▸ hge₁
      have hsub₁ : k - rs₁.length < ts₁.length := by
        simp only [List.length_append] at ha; omega
      have hrel := h₂.root_rel hsub₁ (h₂.1 ▸ hsub₁) db hp
      simpa [List.getElem_append_right hge₁, List.getElem_append_right hge₂, h₁.1] using hrel

/-- Select, reorder, or duplicate outputs of a `MultiRoot` by output-slot indices. -/
def selectOutputs (m : MultiRoot) (idxs : List Nat) : MultiRoot :=
  ⟨m.graph, idxs.map (fun idx => m.roots.getD idx 0)⟩

theorem selectOutputs_refines {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) (idxs : List Nat)
    (hvalid : ∀ idx ∈ idxs, idx < a.roots.length) :
    Refines P obs (selectOutputs a idxs) (selectOutputs b idxs) := by
  apply of_roots_rel
  · simp [selectOutputs]
  · intro k ha hb db hp
    simp only [selectOutputs, List.length_map] at ha hb
    have hidx : idxs[k] < a.roots.length := hvalid idxs[k] (List.getElem_mem ha)
    have hidxb : idxs[k] < b.roots.length := h.1 ▸ hidx
    simp only [selectOutputs, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidxb, Option.getD_some]
    exact h.root_rel hidx hidxb db hp

theorem appendNodes_left (P : DB → Prop) (obs : Observation) (m : MultiRoot) (xs : Graph) :
    Refines P obs (m.appendNodes xs) m :=
  of_equivalent (fun db => m.appendNodes_eval db xs)

theorem appendNodes_right (P : DB → Prop) (obs : Observation) (m : MultiRoot) (xs : Graph) :
    Refines P obs m (m.appendNodes xs) :=
  (appendNodes_left P obs m xs).symm

theorem prune_left (P : DB → Prop) (obs : Observation) (m : MultiRoot) :
    Refines P obs m.prune m :=
  of_equivalent (fun db => m.prune_correct db)

theorem prune_right (P : DB → Prop) (obs : Observation) (m : MultiRoot) :
    Refines P obs m m.prune :=
  (prune_left P obs m).symm

theorem prune_congr {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) : Refines P obs a.prune b.prune :=
  (prune_left P obs a).trans (h.trans (prune_right P obs b))

theorem rebuild_left (P : DB → Prop) (obs : Observation) (r : Expansion) (atId : Option Nat) (m : MultiRoot) :
    Refines P obs (m.rebuild r atId) m :=
  of_equivalent (fun db => m.rebuild_correct r atId db)

theorem rebuild_right (P : DB → Prop) (obs : Observation) (r : Expansion) (atId : Option Nat) (m : MultiRoot) :
    Refines P obs m (m.rebuild r atId) :=
  (rebuild_left P obs r atId m).symm

end Refines

end SummonDB.DAG
