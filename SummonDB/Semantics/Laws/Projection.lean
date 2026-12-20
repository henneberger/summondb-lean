import SummonDB.Semantics.Laws.Order

namespace SummonDB

theorem Pred.test_mapExpr (p : Pred) (f : Expr → Expr) (transform : Row → Row)
    (h : ∀ r e, (f e).eval r = e.eval (transform r)) :
    test (p.mapExpr f) = test p ∘ transform :=
  funext fun r => congrArg Truth.accept (Pred.map_eval _ _ _ (h r) p)

/-!
# Compositional Projection, Multiplicity, and Ordered-Slice Laws

Establishes:
1. Projection composition, identity, and multiplicity laws (total count and injective per-row counts).
2. Exact commutation of `project` through `drop`, `take`, `limitRows`, `orderRows`, and
   `sort keys offset fetch` when sort keys remap cleanly across `project`.
3. Key-determined projection upgrades `OrderModuloTies` through an ordered slice to `ExactEq`,
   even when non-key columns have ties.
4. Failed weakening counterexample when a projection exposes a non-key column across a tied slice.
-/

namespace ProjectionLaws

/-! ## 1. Composition, identity, and multiplicity laws -/

theorem project_comp (es₁ es₂ : List Expr) (t : Table) :
    (t.map (project es₁)).map (project es₂) =
    t.map (project (es₂.map (Expr.substCols es₁))) := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    unfold project
    rw [List.map_map]
    apply List.map_congr_left
    intro e _
    exact (Expr.subst_eval es₁ r e).symm

theorem project_id_row {r : Row} {w : Nat} (hw : r.length = w) :
    project ((List.range w).map Expr.col) r = r := by
  unfold project
  rw [List.map_map]
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_def, Expr.eval, Row.atCol,
      List.getElem?_eq_getElem h2, Option.getD_some]

theorem project_id_of_width {t : Table} {w : Nat} (hw : ∀ r ∈ t, r.length = w) :
    t.map (project ((List.range w).map Expr.col)) = t := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, project_id_row (hw r (by simp)),
      ih (fun x hx => hw x (by simp [hx]))]

theorem project_length (es : List Expr) (t : Table) :
    (t.map (project es)).length = t.length :=
  List.length_map _

/-- When `project es` is injective on `t`, per-row multiplicity is preserved exactly. -/
theorem project_count_of_inj (es : List Expr) {t : Table}
    (hinj : ∀ a ∈ t, ∀ b ∈ t, project es a = project es b → a = b)
    {r : Row} (hr : r ∈ t) :
    (t.map (project es)).count (project es r) = t.count r := by
  induction t with
  | nil => cases hr
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons]
    have hxs_inj : ∀ a ∈ xs, ∀ b ∈ xs, project es a = project es b → a = b :=
      fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])
    by_cases hxr : x = r
    · subst hxr
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hmem : x ∈ xs
      · rw [ih hxs_inj hmem]
      · have hnot : project es x ∉ xs.map (project es) := by
          intro hm
          rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
          have hxy : y = x := hinj y (by simp [hy]) x (by simp) hyx
          subst hxy; exact hmem hy
        rw [List.count_eq_zero.mpr hmem, List.count_eq_zero.mpr hnot]
    · have hne_proj : project es x ≠ project es r := fun heq =>
        hxr (hinj x (by simp) r hr heq)
      have hbeq1 : (x == r) = false := beq_false_of_ne hxr
      have hbeq2 : (project es x == project es r) = false := beq_false_of_ne hne_proj
      have hr_xs : r ∈ xs := by
        rcases List.mem_cons.mp hr with rfl | h
        · exact absurd rfl hxr
        · exact h
      simp only [hbeq1, hbeq2, Bool.false_eq_true, ↓reduceIte]
      exact ih hxs_inj hr_xs

/-! ## 2. Exact commutation through slices and `orderRows` -/

theorem project_drop (es : List Expr) (offset : Nat) (t : Table) :
    (t.drop offset).map (project es) = (t.map (project es)).drop offset :=
  List.map_drop

theorem project_take (es : List Expr) (n : Nat) (t : Table) :
    (t.take n).map (project es) = (t.map (project es)).take n :=
  List.map_take

theorem project_limitRows (es : List Expr) (fetch : Option Nat) (t : Table) :
    (limitRows fetch t).map (project es) = limitRows fetch (t.map (project es)) := by
  cases fetch with
  | none => rfl
  | some n => exact project_take es n t

theorem project_slice (es : List Expr) (offset : Nat) (fetch : Option Nat) (t : Table) :
    (limitRows fetch (t.drop offset)).map (project es) =
    limitRows fetch ((t.map (project es)).drop offset) := by
  rw [project_limitRows, project_drop]

/-- Remap a sort key backwards through a column-forwarding projection `es`. -/
def remapSortKey (es : List Expr) (k : SortKey) : Option SortKey :=
  match es[k.col]? with
  | some (.col j) => some { k with col := j }
  | _ => none

/-- Remap a list of sort keys backwards through a column-forwarding projection `es`. -/
def remapSortKeys (es : List Expr) : List SortKey → Option (List SortKey)
  | [] => some []
  | k :: ks => do
    let k' ← remapSortKey es k
    let ks' ← remapSortKeys es ks
    pure (k' :: ks')

theorem remapSortKey_atCol {es : List Expr} {k k' : SortKey}
    (h : remapSortKey es k = some k') (r : Row) :
    Row.atCol (project es r) k.col = Row.atCol r k'.col ∧
    k'.descending = k.descending ∧ k'.nullsFirst = k.nullsFirst := by
  unfold remapSortKey at h
  cases hget : es[k.col]? with
  | none => simp [hget] at h
  | some e =>
    cases e with
    | col j =>
      simp only [hget, Option.some.injEq] at h
      subst h
      refine ⟨?_, rfl, rfl⟩
      simp [Row.atCol, project, hget, Expr.eval]
    | abs _ | lit _ | add _ _ | mul _ _ | call _ _ _ => simp [hget] at h

theorem remapSortKeys_compareRows {es : List Expr} {keys keys' : List SortKey}
    (h : remapSortKeys es keys = some keys') (a b : Row) :
    compareRows (project es a) (project es b) keys = compareRows a b keys' := by
  induction keys generalizing keys' with
  | nil =>
    simp only [remapSortKeys, Option.some.injEq] at h
    subst h; rfl
  | cons k ks ih =>
    unfold remapSortKeys at h
    cases hk : remapSortKey es k with
    | none => simp [hk] at h
    | some k' =>
      cases hks : remapSortKeys es ks with
      | none => simp [hk, hks] at h
      | some ks' =>
        simp [hk, hks] at h
        subst h
        obtain ⟨ha, hdesc, hnf⟩ := remapSortKey_atCol hk a
        obtain ⟨hb, _, _⟩ := remapSortKey_atCol hk b
        have hcmp : k.compareRows (project es a) (project es b) = k'.compareRows a b := by
          simp only [SortKey.compareRows, ha, hb, hdesc, hnf]
        simp only [compareRows, hcmp, ih hks]

theorem remapSortKeys_isEmpty {es : List Expr} {keys keys' : List SortKey}
    (h : remapSortKeys es keys = some keys') :
    keys.isEmpty = keys'.isEmpty := by
  cases keys with
  | nil =>
    simp only [remapSortKeys, Option.some.injEq] at h
    subst h; rfl
  | cons k ks =>
    unfold remapSortKeys at h
    cases hk : remapSortKey es k with
    | none => simp [hk] at h
    | some k' =>
      cases hks : remapSortKeys es ks with
      | none => simp [hk, hks] at h
      | some ks' =>
        simp [hk, hks] at h
        subst h; rfl

/-- Exact commutation of `project es` with `orderRows` whenever `compareRows` commutes
    (e.g. via `remapSortKeys`). -/
theorem project_orderRows_comm (es : List Expr) (keys keys' : List SortKey)
    (hemp : keys.isEmpty = keys'.isEmpty)
    (hcmp : ∀ a b, compareRows (project es a) (project es b) keys = compareRows a b keys')
    (t : Table) :
    (orderRows keys' t).map (project es) = orderRows keys (t.map (project es)) := by
  unfold orderRows
  rw [← hemp]
  split
  · rfl
  · exact List.mergeSort_map_comm (project es)
      (fun a b => compareRows a b keys' != .gt)
      (fun a b => compareRows a b keys != .gt)
      (fun a b => by dsimp only; rw [hcmp a b]) t

/-- Exact commutation of `project es` through a full `SORT ... OFFSET ... LIMIT` slice
    when sort keys remap cleanly through `es`. -/
theorem project_sortSlice_comm (es : List Expr) (keys keys' : List SortKey)
    (hremap : remapSortKeys es keys = some keys')
    (offset : Nat) (fetch : Option Nat) (t : Table) :
    (limitRows fetch ((orderRows keys' t).drop offset)).map (project es) =
    limitRows fetch ((orderRows keys (t.map (project es))).drop offset) := by
  rw [project_slice,
      project_orderRows_comm es keys keys' (remapSortKeys_isEmpty hremap)
        (remapSortKeys_compareRows hremap) t]

/-! ## 3. OrderModuloTies preservation and key-determined exactness -/

/-- A projection whose output keys are determined by input keys preserves `OrderModuloTies`. -/
theorem project_preserves_orderModuloTies (es : List Expr) (keys keys' : List SortKey)
    (hdet : ∀ a b, keyTuple keys' a = keyTuple keys' b →
      keyTuple keys (project es a) = keyTuple keys (project es b))
    {t₁ t₂ : Table} (h : OrderModuloTies keys' t₁ t₂) :
    OrderModuloTies keys (t₁.map (project es)) (t₂.map (project es)) := by
  refine ⟨BagEq.map (project es) h.1, ?_⟩
  have hmap := h.2
  clear h
  induction t₁ generalizing t₂ with
  | nil => cases t₂ <;> simp_all
  | cons x xs ih =>
    cases t₂ with
    | nil => simp at hmap
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hmap ⊢
      exact ⟨hdet x y hmap.1, ih hmap.2⟩

/-- Key-determined projection upgrades `OrderModuloTies` through ANY `OFFSET` / `LIMIT` slice
    to `ExactEq`, even when non-key columns contain ties! -/
theorem project_slice_exact_of_keyDetermined (es : List Expr) (keys : List SortKey)
    (offset : Nat) (fetch : Option Nat)
    (hdet : ∀ a b, keyTuple keys a = keyTuple keys b → project es a = project es b)
    {t₁ t₂ : Table} (h : OrderModuloTies keys t₁ t₂) :
    ExactEq ((limitRows fetch (t₁.drop offset)).map (project es))
            ((limitRows fetch (t₂.drop offset)).map (project es)) := by
  have hproj_eq : t₁.map (project es) = t₂.map (project es) := by
    have hmap := h.2
    clear h
    induction t₁ generalizing t₂ with
    | nil => cases t₂ <;> simp_all
    | cons x xs ih =>
      cases t₂ with
      | nil => simp at hmap
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at hmap ⊢
        exact ⟨hdet x y hmap.1, ih hmap.2⟩
  rw [project_slice, project_slice, hproj_eq]
  rfl

/-- Composed Top-K + key-determined projection law: `BagEq` input + `KeysComparable` +
    key-determined `project es` yields `ExactEq` after `SORT ... OFFSET ... LIMIT` + `PROJECT`! -/
theorem project_sortSlice_exact_of_bag_keyDetermined (es : List Expr) (keys : List SortKey)
    (offset : Nat) (fetch : Option Nat)
    {t₁ t₂ : Table} (hc : KeysComparable (· ∈ t₁) keys) (hp : BagEq t₁ t₂)
    (hdet : ∀ a b, keyTuple keys a = keyTuple keys b → project es a = project es b) :
    ExactEq ((limitRows fetch ((orderRows keys t₁).drop offset)).map (project es))
            ((limitRows fetch ((orderRows keys t₂).drop offset)).map (project es)) :=
  project_slice_exact_of_keyDetermined es keys offset fetch hdet
    (orderRows_bag_to_orderModuloTies hc hp)

/-- Failed weakening: projecting a non-key column after a tied `SORT ... LIMIT 1`
    breaks even `SetEq` under `BagEq` inputs. -/
theorem project_sortSlice_nonkey_counterexample :
    ∃ (keys : List SortKey) (es : List Expr) (t₁ t₂ : Table),
      KeysComparable (· ∈ t₁) keys ∧
      BagEq t₁ t₂ ∧
      ¬ SetEq ((limitRows (some 1) ((orderRows keys t₁).drop 0)).map (project es))
              ((limitRows (some 1) ((orderRows keys t₂).drop 0)).map (project es)) := by
  refine ⟨[{col := 0}], [.col 1], [[1, 10], [1, 20]], [[1, 20], [1, 10]], ?_,
    List.Perm.swap [1, 20] [1, 10] [], ?_⟩
  · intro k hk a b ha hb _ _
    simp only [List.mem_singleton] at hk; subst hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · intro hset
    have h1 : (limitRows (some 1) ((orderRows [{col := 0}] [[1, 10], [1, 20]]).drop 0)).map
        (project [.col 1]) = [[10]] := by
      simp [orderRows, limitRows, List.mergeSort, compareRows, SortKey.compareRows, Row.atCol,
        project, Expr.eval]
    have h2 : (limitRows (some 1) ((orderRows [{col := 0}] [[1, 20], [1, 10]]).drop 0)).map
        (project [.col 1]) = [[20]] := by
      simp [orderRows, limitRows, List.mergeSort, compareRows, SortKey.compareRows, Row.atCol,
        project, Expr.eval]
    rw [h1, h2] at hset
    have hmem : ([10] : Row) ∈ ([[20]] : Table) := (hset [10]).mp (by simp)
    revert hmem; decide

end ProjectionLaws

end SummonDB
