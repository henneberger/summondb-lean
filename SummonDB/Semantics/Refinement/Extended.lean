import SummonDB.Semantics.Refinement
import SummonDB.Semantics.Equivalence.Global
import SummonDB.Semantics.Laws.Order
import SummonDB.Semantics.Laws.Projection
import SummonDB.Semantics.Laws.Window
import SummonDB.Semantics.Laws.Width

namespace SummonDB

/-!
# Extended Congruence Laws Across Joins, Correlations, Sets, AsOf, and Aggregates

Supplies weakest-premise congruence and upgrade laws for metadata (02), rewrites (06),
and join transformations (09):
1. Semijoin / antijoin `ExactEq` left + `SetEq` right → `ExactEq`, plus positive-fetch
   correlate collapse for semi/anti and `SetEq` left congruence for bounded correlate.
2. Commutativity and `Nodup`-left exactness for `matchBag` and `setRows`.
3. `AsOf.run` left `BagEq`/`SetEq` congruence and unique-timestamp right `ExactEq`.
4. Set-invariant aggregates (`DISTINCT`, `MIN`, `MAX`) upgrading `SetEq` to `BagEq`
   (and to `ExactEq` for global aggregates).
5. Minimal counterexample: a duplicate row that changes `COUNT` (breaking `SetEq`).
-/

/-! ## 1. Weakest-premise join and correlate laws -/

private theorem hits_isEmpty_eq' (p : Pred) {r₁ r₂ : Table} (hr : SetEq r₁ r₂) (a : Row) :
    (r₁.filter (fun b => test p (a ++ b))).isEmpty =
    (r₂.filter (fun b => test p (a ++ b))).isEmpty :=
  (SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq

/-- Semijoin upgrades `ExactEq` left + `SetEq` right to `ExactEq` output. -/
theorem joinRows_semi_exact_left_set_right (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : ExactEq l₁ l₂) (hr : SetEq r₁ r₂) :
    ExactEq (joinRows .semi p l₁ r₁ none) (joinRows .semi p l₂ r₂ none) := by
  subst hl
  simp only [ExactEq, joinRows, limitRows, hits_isEmpty_eq' p hr]

/-- Antijoin upgrades `ExactEq` left + `SetEq` right to `ExactEq` output. -/
theorem joinRows_anti_exact_left_set_right (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : ExactEq l₁ l₂) (hr : SetEq r₁ r₂) :
    ExactEq (joinRows .anti p l₁ r₁ none) (joinRows .anti p l₂ r₂ none) := by
  subst hl
  simp only [ExactEq, joinRows, limitRows, hits_isEmpty_eq' p hr]

private theorem take_succ_isEmpty {α : Type} (n : Nat) (xs : List α) :
    (xs.take (n + 1)).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

/-- Bounded semijoin correlate with `fetch = some (n + 1)` is identical to unbounded semijoin. -/
theorem correlate_semi_fetch_pos (p : Pred) (l r : Table) (n : Nat) :
    joinRows .semi p l r (some (n + 1)) = joinRows .semi p l r none := by
  simp only [joinRows, limitRows, take_succ_isEmpty]

/-- Bounded antijoin correlate with `fetch = some (n + 1)` is identical to unbounded antijoin. -/
theorem correlate_anti_fetch_pos (p : Pred) (l r : Table) (n : Nat) :
    joinRows .anti p l r (some (n + 1)) = joinRows .anti p l r none := by
  simp only [joinRows, limitRows, take_succ_isEmpty]

/-- Bounded correlate preserves `SetEq` on the outer (left) input for every `JoinKind` and `fetch`. -/
theorem correlate_left_set_congr (k : JoinKind) (p : Pred) (fetch : Option Nat)
    {l₁ l₂ : Table} (r : Table) (hl : SetEq l₁ l₂) :
    SetEq (joinRows k p l₁ r fetch) (joinRows k p l₂ r fetch) := by
  have hunmatched :
      (fun b => !(l₁.any fun a => test p (a ++ b))) =
      (fun b => !(l₂.any fun a => test p (a ++ b))) := by
    funext b; rw [SetEq.any_eq _ hl]
  cases k with
  | inner =>
    cases fetch with
    | none => exact joinRows_set_congr .inner p hl (SetEq.refl r)
    | some n =>
      simp only [joinRows]
      exact SetEq.flatMap_congr hl (fun _ _ => SetEq.refl _)
  | semi =>
    simp only [joinRows]
    exact SetEq.filter _ hl
  | anti =>
    simp only [joinRows]
    exact SetEq.filter _ hl
  | left w =>
    simp only [joinRows]
    exact SetEq.flatMap_congr hl (fun _ _ => SetEq.refl _)
  | right w =>
    simp only [joinRows]
    apply SetEq.append
    · exact SetEq.flatMap_congr hl (fun _ _ => SetEq.refl _)
    · apply SetEq.map
      rw [hunmatched]
      exact SetEq.refl _
  | full u v =>
    simp only [joinRows]
    apply SetEq.append
    · exact SetEq.flatMap_congr hl (fun _ _ => SetEq.refl _)
    · apply SetEq.map
      rw [hunmatched]
      exact SetEq.refl _

/-! ## 2. Set-operation commutativity and `Nodup`-left exactness -/

theorem matchBag_true_comm_bag (l r : Table) :
    BagEq (matchBag true l r) (matchBag true r l) := by
  rw [BagEq.iff_count]
  intro x
  rw [count_matchBag_true, count_matchBag_true, Nat.min_comm]

theorem union_all_comm_bag (l r : Table) :
    BagEq (l ++ r) (r ++ l) :=
  List.perm_append_comm

theorem union_distinct_comm_bag (l r : Table) :
    BagEq (setRows false (l ++ r)) (setRows false (r ++ l)) :=
  setRows_bag_congr false List.perm_append_comm

private theorem matchBag_nodup_left_eq (keep : Bool) :
    ∀ {l : Table}, l.Nodup → ∀ (r : Table),
      matchBag keep l r = l.filter (fun x => r.contains x == keep)
  | [], _, _ => rfl
  | a :: as, hnd, r => by
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    unfold matchBag
    simp only [List.filter_cons]
    have herase_contains : ∀ x ∈ as, (r.erase a).contains x = r.contains x := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      constructor
      · exact List.mem_of_mem_erase
      · intro hxr
        have hpos : 0 < (r.erase a).count x := by
          have hcnt : (r.erase a).count x = r.count x := by
            have h1 : ∀ t : Table, (t.erase a).count x = if x = a then t.count x - 1 else t.count x := by
              intro t
              induction t with
              | nil => by_cases h : x = a <;> simp [h]
              | cons y ys ih =>
                simp only [List.erase_cons]
                by_cases hya : y = a
                · subst hya
                  simp only [beq_self_eq_true, ↓reduceIte]
                  by_cases hxy : x = y
                  · subst hxy; simp [List.count_cons]
                  · simp [hxy, List.count_cons, beq_false_of_ne (Ne.symm hxy)]
                · have hbeq : (y == a) = false := beq_false_of_ne hya
                  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.count_cons, ih]
                  by_cases hxy : x = y
                  · subst hxy; simp [hya]
                  · simp [beq_false_of_ne (Ne.symm hxy)]
            rw [h1 r]; simp [hne]
          rw [hcnt]
          exact List.count_pos_iff.mpr hxr
        exact List.count_pos_iff.mp hpos
    have hfilt_eq : as.filter (fun x => (r.erase a).contains x == keep) =
        as.filter (fun x => r.contains x == keep) := by
      apply List.filter_congr
      intro x hx
      rw [herase_contains x hx]
    rw [matchBag_nodup_left_eq keep has (r.erase a), hfilt_eq]

/-- When the left table is duplicate-free, `matchBag keep` preserves `ExactEq` under `SetEq` on the right! -/
theorem matchBag_right_set_exact_of_nodup (keep : Bool) {l r₁ r₂ : Table}
    (hnd : l.Nodup) (hr : SetEq r₁ r₂) :
    ExactEq (matchBag keep l r₁) (matchBag keep l r₂) := by
  unfold ExactEq
  rw [matchBag_nodup_left_eq keep hnd r₁, matchBag_nodup_left_eq keep hnd r₂]
  apply List.filter_congr
  intro x _
  rw [hr.contains_eq x]

/-! ## 3. AsOfJoin congruence laws -/

/-- `AsOf.run` preserves `BagEq` on its left input. -/
theorem AsOf.run_left_bag_congr (spec : AsOf) {l₁ l₂ : Table} (r : Table) (hl : BagEq l₁ l₂) :
    BagEq (spec.run l₁ r) (spec.run l₂ r) :=
  BagEq.flatMap_left _ hl

/-- `AsOf.run` preserves `SetEq` on its left input. -/
theorem AsOf.run_left_set_congr (spec : AsOf) {l₁ l₂ : Table} (r : Table) (hl : SetEq l₁ l₂) :
    SetEq (spec.run l₁ r) (spec.run l₂ r) :=
  SetEq.flatMap_congr hl (fun _ _ => SetEq.refl _)

/-- When right timestamps are comparable and uniquely identify right rows, `AsOf.run` upgrades
    `BagEq` on the right input to `ExactEq` output. -/
theorem AsOf.run_right_exact_of_uniqueTime (spec : AsOf) (l : Table) {r₁ r₂ : Table}
    (hc : KeysComparable (· ∈ r₁) [{col := spec.rightTime, descending := true}])
    (huniq : KeyUniqueOn [{col := spec.rightTime, descending := true}] r₁)
    (hr : BagEq r₁ r₂) :
    ExactEq (spec.run l r₁) (spec.run l r₂) := by
  unfold ExactEq AsOf.run
  rw [orderRows_bag_to_exact_of_keyUnique hc huniq hr]

/-! ## 4. Set-invariant aggregates (`MIN`, `MAX`, and `DISTINCT`) -/

private theorem foldl_min_spec (xs : List ℚ) (acc : ℚ) :
    (xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs) ∧
    xs.foldl min acc ≤ acc ∧ ∀ x ∈ xs, xs.foldl min acc ≤ x := by
  induction xs generalizing acc with
  | nil => exact ⟨Or.inl rfl, le_refl _, fun _ h => by cases h⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    obtain ⟨hmem, hacc, hall⟩ := ih (min acc a)
    refine ⟨?_, le_trans hacc (min_le_left _ _), fun x hx => ?_⟩
    · rcases hmem with heq | hm
      · rcases min_choice acc a with h | h
        · exact Or.inl (heq.trans h)
        · exact Or.inr (by rw [heq, h]; simp)
      · exact Or.inr (List.mem_cons_of_mem a hm)
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact le_trans hacc (min_le_right _ _)
      · exact hall x htl

private theorem foldl_max_spec (xs : List ℚ) (acc : ℚ) :
    (xs.foldl max acc = acc ∨ xs.foldl max acc ∈ xs) ∧
    acc ≤ xs.foldl max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => exact ⟨Or.inl rfl, le_refl _, fun _ h => by cases h⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    obtain ⟨hmem, hacc, hall⟩ := ih (max acc a)
    refine ⟨?_, le_trans (le_max_left _ _) hacc, fun x hx => ?_⟩
    · rcases hmem with heq | hm
      · rcases max_choice acc a with h | h
        · exact Or.inl (heq.trans h)
        · exact Or.inr (by rw [heq, h]; simp)
      · exact Or.inr (List.mem_cons_of_mem a hm)
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact le_trans (le_max_right _ _) hacc
      · exact hall x htl

private theorem min?_eq_of_mem_iff {l₁ l₂ : List ℚ} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.min? = l₂.min? := by
  have hle_of_eq : ∀ {l : List ℚ} {m : ℚ}, l.min? = some m → m ∈ l ∧ ∀ x ∈ l, m ≤ x := by
    intro l m hm
    cases l with
    | nil => simp at hm
    | cons a as =>
      rw [List.min?_cons', Option.some.injEq] at hm
      subst hm
      obtain ⟨hmem, hacc, hall⟩ := foldl_min_spec as a
      refine ⟨?_, fun x hx => ?_⟩
      · rcases hmem with heq | hm
        · rw [heq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a hm
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact hacc
        · exact hall x htl
  cases h1 : l₁.min? with
  | none =>
    have hnil1 : l₁ = [] := List.min?_eq_none_iff.mp h1
    have hnil2 : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons a _ =>
        have : a ∈ l₁ := (h a).mpr (by simp)
        rw [hnil1] at this; cases this
    rw [hnil2]; rfl
  | some m₁ =>
    obtain ⟨hm₁_mem, hm₁_le⟩ := hle_of_eq h1
    cases h2 : l₂.min? with
    | none =>
      have hnil2 : l₂ = [] := List.min?_eq_none_iff.mp h2
      have : m₁ ∈ l₂ := (h m₁).mp hm₁_mem
      rw [hnil2] at this; cases this
    | some m₂ =>
      obtain ⟨hm₂_mem, hm₂_le⟩ := hle_of_eq h2
      have hle1 : m₁ ≤ m₂ := hm₁_le m₂ ((h m₂).mpr hm₂_mem)
      have hle2 : m₂ ≤ m₁ := hm₂_le m₁ ((h m₁).mp hm₁_mem)
      exact congrArg some (le_antisymm hle1 hle2)

private theorem max?_eq_of_mem_iff {l₁ l₂ : List ℚ} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.max? = l₂.max? := by
  have hle_of_eq : ∀ {l : List ℚ} {m : ℚ}, l.max? = some m → m ∈ l ∧ ∀ x ∈ l, x ≤ m := by
    intro l m hm
    cases l with
    | nil => simp at hm
    | cons a as =>
      rw [List.max?_cons', Option.some.injEq] at hm
      subst hm
      obtain ⟨hmem, hacc, hall⟩ := foldl_max_spec as a
      refine ⟨?_, fun x hx => ?_⟩
      · rcases hmem with heq | hm
        · rw [heq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a hm
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact hacc
        · exact hall x htl
  cases h1 : l₁.max? with
  | none =>
    have hnil1 : l₁ = [] := List.max?_eq_none_iff.mp h1
    have hnil2 : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons a _ =>
        have : a ∈ l₁ := (h a).mpr (by simp)
        rw [hnil1] at this; cases this
    rw [hnil2]; rfl
  | some m₁ =>
    obtain ⟨hm₁_mem, hm₁_ge⟩ := hle_of_eq h1
    cases h2 : l₂.max? with
    | none =>
      have hnil2 : l₂ = [] := List.max?_eq_none_iff.mp h2
      have : m₁ ∈ l₂ := (h m₁).mp hm₁_mem
      rw [hnil2] at this; cases this
    | some m₂ =>
      obtain ⟨hm₂_mem, hm₂_ge⟩ := hle_of_eq h2
      have hle1 : m₂ ≤ m₁ := hm₁_ge m₂ ((h m₂).mpr hm₂_mem)
      have hle2 : m₁ ≤ m₂ := hm₂_ge m₁ ((h m₁).mp hm₁_mem)
      exact congrArg some (le_antisymm hle2 hle1)

theorem Aggregate.min_set_congr (e : Expr) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    (Aggregate.min e).eval t₁ = (Aggregate.min e).eval t₂ := by
  apply min?_eq_of_mem_iff
  intro q
  simp only [numbers, List.mem_filterMap]
  exact ⟨fun ⟨r, hr, hq⟩ => ⟨r, (h r).mp hr, hq⟩, fun ⟨r, hr, hq⟩ => ⟨r, (h r).mpr hr, hq⟩⟩

theorem Aggregate.max_set_congr (e : Expr) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    (Aggregate.max e).eval t₁ = (Aggregate.max e).eval t₂ := by
  apply max?_eq_of_mem_iff
  intro q
  simp only [numbers, List.mem_filterMap]
  exact ⟨fun ⟨r, hr, hq⟩ => ⟨r, (h r).mp hr, hq⟩, fun ⟨r, hr, hq⟩ => ⟨r, (h r).mpr hr, hq⟩⟩

/-- Executable classifier for aggregate calls invariant under `SetEq` (`DISTINCT`, `MIN`, `MAX`). -/
def AggCall.isSetInvariant (call : AggCall) : Bool :=
  call.distinct || match call.fn with
    | .min _ | .max _ => true
    | _ => false

theorem AggCall.run_setInvariant_congr (call : AggCall) (hsi : call.isSetInvariant = true)
    {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    call.run t₁ = call.run t₂ := by
  cases hd : call.distinct with
  | true => exact AggCall.run_distinct_set_congr call hd h
  | false =>
    unfold AggCall.run
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hrows : SetEq (orderRows call.order (t₁.filter (test call.filter)))
                       (orderRows call.order (t₂.filter (test call.filter))) :=
      (BagEq.toSetEq (orderRows_perm _ _)).trans
        ((SetEq.filter (test call.filter) h).trans (BagEq.toSetEq (orderRows_perm _ _)).symm)
    cases hfn : call.fn with
    | min e => rw [Aggregate.min_set_congr e hrows]
    | max e => rw [Aggregate.max_set_congr e hrows]
    | count | countExpr _ | sum _ | avg _ =>
      simp [AggCall.isSetInvariant, hd, hfn] at hsi

/-- A grouping whose aggregate calls are all set-invariant upgrades `SetEq` inputs to `BagEq` output. -/
theorem Grouping.run_setInvariant_bag_congr (spec : Grouping)
    (hsi : spec.calls.all AggCall.isSetInvariant = true)
    {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    BagEq (spec.run t₁) (spec.run t₂) := by
  unfold Grouping.run
  dsimp only
  have hall := List.all_eq_true.mp hsi
  have hflat : ∀ (sets : List (List Nat)),
      BagEq
        (sets.flatMap fun indices =>
          let key := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
            if indices.contains i then x else Cell.null
          let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                        else (t₁.map key).eraseDups
          groups.map fun k =>
            k ++ spec.calls.map (fun a => a.run (t₁.filter fun r => key r == k)))
        (sets.flatMap fun indices =>
          let key := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
            if indices.contains i then x else Cell.null
          let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                        else (t₂.map key).eraseDups
          groups.map fun k =>
            k ++ spec.calls.map (fun a => a.run (t₂.filter fun r => key r == k))) := by
    intro sets
    induction sets with
    | nil => exact .nil
    | cons indices rest ih =>
      simp only [List.flatMap_cons]
      apply BagEq.append _ ih
      let key : Row → Row := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
        if indices.contains i then x else Cell.null
      have hgroups : BagEq
          (if indices.isEmpty then [List.replicate spec.keys.length Cell.null] else (t₁.map key).eraseDups)
          (if indices.isEmpty then [List.replicate spec.keys.length Cell.null] else (t₂.map key).eraseDups) := by
        split
        · exact BagEq.refl _
        · exact SetEq.toBagEq_eraseDups (SetEq.map key h)
      have hcalls : ∀ k,
          spec.calls.map (fun a => a.run (t₁.filter fun r => key r == k)) =
          spec.calls.map (fun a => a.run (t₂.filter fun r => key r == k)) := by
        intro k
        apply List.map_congr_left
        intro a ha
        exact AggCall.run_setInvariant_congr a (hall a ha) (SetEq.filter _ h)
      have hfn :
          (fun k => k ++ spec.calls.map (fun a => a.run (t₁.filter fun r => key r == k))) =
          (fun k => k ++ spec.calls.map (fun a => a.run (t₂.filter fun r => key r == k))) := by
        funext k; rw [hcalls k]
      rw [hfn]
      exact BagEq.map _ hgroups
  exact hflat _

/-- A global set-invariant aggregate (`MIN`, `MAX`, `DISTINCT`) upgrades `SetEq` directly to `ExactEq`! -/
theorem Grouping.run_setInvariant_global_exact (spec : Grouping)
    (hg : spec.isGlobal = true)
    (hsi : spec.calls.all AggCall.isSetInvariant = true)
    {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    ExactEq (spec.run t₁) (spec.run t₂) := by
  unfold ExactEq Grouping.run
  dsimp only
  simp only [Grouping.isGlobal, List.all_eq_true] at hg
  have hall := List.all_eq_true.mp hsi
  apply List.flatMap_congr
  intro indices hidx
  have hemp : indices.isEmpty = true := hg indices hidx
  simp only [hemp, ↓reduceIte, List.map_cons, List.map_nil]
  congr 1; congr 1
  apply List.map_congr_left
  intro a ha
  exact AggCall.run_setInvariant_congr a (hall a ha) (SetEq.filter _ h)

/-! ## 5. Counterexample: duplicate row changes `COUNT` -/

/-- Counterexample: a duplicate row changes `COUNT(*)` (`[[2]]` vs `[[1]]`), breaking even `SetEq`
    on `SetEq` inputs. -/
theorem aggregate_count_duplicate_not_set_congr :
    ∃ (t₁ t₂ : Table),
      SetEq t₁ t₂ ∧
      ¬ SetEq (Grouping.run {calls := [{fn := .count}]} t₁)
              (Grouping.run {calls := [{fn := .count}]} t₂) := by
  refine ⟨[[1], [1]], [[1]], fun r => by simp, ?_⟩
  intro hset
  have h1 : Grouping.run {calls := [{fn := .count}]} [[1], [1]] = [[2]] := by
    simp [Grouping.run, AggCall.run, Aggregate.eval, SummonDB.count, orderRows]
    rfl
  have h2 : Grouping.run {calls := [{fn := .count}]} [[1]] = [[1]] := by
    simp [Grouping.run, AggCall.run, Aggregate.eval, SummonDB.count, orderRows]
    rfl
  rw [h1, h2] at hset
  have hmem : ([2] : Row) ∈ ([[1]] : Table) := (hset [2]).mp (by simp)
  revert hmem; decide

end SummonDB
