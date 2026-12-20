import SummonDB.Semantics.Evaluation.Windows
import SummonDB.Semantics.Refinement.Aggregates
import SummonDB.Semantics.Laws.Order

namespace SummonDB

/-!
# Window Function Tie, Partition, and Peer-Invariance Laws

Derives weakest sufficient conditions for preserving `Window.run` under `BagEq`:
1. `PartitionKeyUniqueOn w t`: equal partition+order keys force equal rows — preserves
   `BagEq` for ALL window functions (`rowNumber`, `lag`, `lead`, `rows` frames, etc.), and
   upgrades to `ExactEq` when `w.partitionBy = []`.
2. `Window.isPeerInvariant w`: `rank`, `denseRank`, and `range` aggregate frames preserve
   `BagEq` under `KeysComparable` WITHOUT any tie-uniqueness requirement.
3. Failed weakenings: counterexamples when dropping `partitionBy = []` (breaks `ExactEq`)
   or dropping uniqueness on tied `rows` frames (breaks `SetEq`).
-/

/-- Partition-local tie-uniqueness: within each partition of `t`, equal sort keys force equal rows. -/
def PartitionKeyUniqueOn (w : Window) (t : Table) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t,
    w.partitionBy.map (Row.atCol a) = w.partitionBy.map (Row.atCol b) →
    keyTuple w.order a = keyTuple w.order b → a = b

/-- Executable classifier for window functions that depend only on key peer-groups,
    not on arbitrary tie-breaking order within a peer group. -/
def WindowFn.isPeerInvariant : WindowFn → Bool
  | .rank => true
  | .denseRank => true
  | .aggregate _ (.range _ _) => true
  | .rowNumber | .lead _ _ _ | .lag _ _ _ | .aggregate _ (.rows _ _) => false

def Window.isPeerInvariant (w : Window) : Bool :=
  w.functions.all WindowFn.isPeerInvariant

/-! ## 1. Partition-unique window laws -/

/-- Under `KeysComparable` and `PartitionKeyUniqueOn`, `Window.run` preserves `BagEq` for ALL
    window functions (`rowNumber`, `lag`, `lead`, `rows`/`range` frames). -/
theorem Window.run_bag_congr_of_keyUnique (w : Window) {t₁ t₂ : Table}
    (hc : KeysComparable (· ∈ t₁) w.order)
    (huniq : PartitionKeyUniqueOn w t₁)
    (hp : BagEq t₁ t₂) :
    BagEq (w.run t₁) (w.run t₂) := by
  unfold Window.run
  dsimp only
  let pkey : Row → Row := fun r => w.partitionBy.map (Row.atCol r)
  have hparts : BagEq (t₁.map pkey).eraseDups (t₂.map pkey).eraseDups :=
    (BagEq.map pkey hp).eraseDups
  have hpart_eq : ∀ k,
      orderRows w.order (t₁.filter fun r => pkey r == k) =
      orderRows w.order (t₂.filter fun r => pkey r == k) := by
    intro k
    apply orderRows_bag_to_exact_of_keyUnique
    · exact hc.mono (fun r hr => (List.mem_filter.mp hr).1)
    · intro a ha b hb hkt
      have ha' := List.mem_filter.mp ha
      have hb' := List.mem_filter.mp hb
      have hpa : pkey a = k := eq_of_beq ha'.2
      have hpb : pkey b = k := eq_of_beq hb'.2
      exact huniq a ha'.1 b hb'.1 (hpa.trans hpb.symm) hkt
    · exact BagEq.filter _ hp
  have hfn :
      (fun k =>
        let rows := orderRows w.order (t₁.filter fun r => pkey r == k)
        rows.zipIdx.map fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows r i)) =
      (fun k =>
        let rows := orderRows w.order (t₂.filter fun r => pkey r == k)
        rows.zipIdx.map fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows r i)) := by
    funext k
    simp only [hpart_eq k]
  rw [hfn]
  exact BagEq.flatMap_left _ hparts

/-- When `w.partitionBy = []`, `KeysComparable` + `KeyUniqueOn` upgrades `BagEq` to `ExactEq`. -/
theorem Window.run_exact_of_noPartition_keyUnique (w : Window)
    (hnp : w.partitionBy = []) {t₁ t₂ : Table}
    (hc : KeysComparable (· ∈ t₁) w.order)
    (huniq : KeyUniqueOn w.order t₁)
    (hp : BagEq t₁ t₂) :
    ExactEq (w.run t₁) (w.run t₂) := by
  unfold Window.run
  dsimp only
  simp only [hnp, List.map_nil]
  have hkeys : (t₁.map (fun _ => ([] : Row))).eraseDups = (t₂.map (fun _ => ([] : Row))).eraseDups := by
    have hmap_nil : ∀ t : Table, (t.map (fun _ => ([] : Row))).eraseDups = if t.isEmpty then [] else [[]] := by
      intro t
      cases t with
      | nil => rfl
      | cons x xs =>
        have hperm := SetEq.toBagEq_eraseDups (t₁ := (x :: xs).map (fun _ => ([] : Row))) (t₂ := [[]]) (by
          intro r; simp)
        have hlen := hperm.length_eq
        have hmem : ([] : Row) ∈ ((x :: xs).map (fun _ => ([] : Row))).eraseDups :=
          SetEq.mem_eraseDups.mpr (by simp)
        cases hlist : ((x :: xs).map (fun _ => ([] : Row))).eraseDups with
        | nil => rw [hlist] at hmem; cases hmem
        | cons y ys =>
          rw [hlist] at hlen hmem
          have herase : ([[]] : Table).eraseDups = [[]] := by
            simp [List.eraseDups, List.eraseDups.loop]
          rw [herase] at hlen
          simp only [List.length_cons, List.length_nil, Nat.add_right_cancel_iff] at hlen
          have hys : ys = [] := List.eq_nil_of_length_eq_zero hlen
          subst hys
          simp only [List.mem_singleton] at hmem
          subst hmem
          rfl
    rw [hmap_nil t₁, hmap_nil t₂, hp.isEmpty_eq]
  rw [hkeys]
  have hpart_eq : ∀ k,
      orderRows w.order (t₁.filter fun _ => ([] : Row) == k) =
      orderRows w.order (t₂.filter fun _ => ([] : Row) == k) := by
    intro k
    exact orderRows_bag_to_exact_of_keyUnique
      (hc.mono (fun r hr => (List.mem_filter.mp hr).1))
      (fun a ha b hb => huniq a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
      (BagEq.filter _ hp)
  have hfn :
      (fun k =>
        let rows := orderRows w.order (t₁.filter fun _ => ([] : Row) == k)
        rows.zipIdx.map fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows r i)) =
      (fun k =>
        let rows := orderRows w.order (t₂.filter fun _ => ([] : Row) == k)
        rows.zipIdx.map fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows r i)) := by
    funext k
    simp only [hpart_eq k]
  rw [hfn]
  rfl

/-! ## 2. Peer-invariant window functions (`rank`, `denseRank`, `range` frames) -/

private theorem takeWhile_lt_eq_filter {keys : List SortKey} {rows : Table} {r : Row}
    (hc : KeysComparable (· ∈ rows) keys)
    (hr : r ∈ rows)
    (hs : rows.Pairwise (fun a b => compareRows a b keys ≠ .gt)) :
    rows.takeWhile (fun a => compareRows a r keys == .lt) =
    rows.filter (fun a => compareRows a r keys == .lt) := by
  have htp := compareRows_totalPreorderOn hc
  have hgo : ∀ (l : Table),
      (∀ x ∈ l, x ∈ rows) →
      l.Pairwise (fun a b => compareRows a b keys ≠ .gt) →
      l.takeWhile (fun a => compareRows a r keys == .lt) =
      l.filter (fun a => compareRows a r keys == .lt) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro hmem hpw
      rcases List.pairwise_cons.mp hpw with ⟨hx_xs, hxs⟩
      simp only [List.takeWhile_cons, List.filter_cons]
      cases hxr : (compareRows x r keys == .lt) with
      | true =>
        simp only [↓reduceIte]
        exact congrArg (x :: ·) (ih (fun y hy => hmem y (by simp [hy])) hxs)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [beq_iff_eq]
        intro hyr
        have hx_not_lt : compareRows x r keys ≠ .lt := by
          intro hlt; rw [hlt] at hxr; cases hxr
        have hxy : compareRows x y keys ≠ .gt := hx_xs y hy
        have hlt_xr : compareRows x r keys = .lt :=
          htp.lt_of_le_of_lt (hmem x (by simp)) (hmem y (by simp [hy])) hr hxy hyr
        exact hx_not_lt hlt_xr
  exact hgo rows (fun _ h => h) hs

private theorem distinctBy_compareRows_length_eq {keys : List SortKey} {t : Table}
    (hc : KeysComparable (· ∈ t) keys) :
    ∀ (l : Table), (∀ x ∈ l, x ∈ t) →
      (distinctBy (fun a b => compareRows a b keys == .eq) l).length =
      (l.map (keyTuple keys)).eraseDups.length := by
  intro l hl
  have hkey_eq : ∀ a ∈ t, ∀ b ∈ t,
      (compareRows a b keys == .eq) = (keyTuple keys a == keyTuple keys b) := by
    intro a ha b hb
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact compareRows_eq_iff_keyTuple_eq hc ha hb
  have hfold : ∀ (xs acc : Table),
      (∀ x ∈ xs, x ∈ t) → (∀ x ∈ acc, x ∈ t) →
      (xs.foldl (fun seen r => if seen.any (fun s => compareRows r s keys == .eq) then seen else seen ++ [r]) acc).map (keyTuple keys) =
      (xs.foldl (fun seen r => if seen.any (fun s => keyTuple keys r == keyTuple keys s) then seen else seen ++ [r]) acc).map (keyTuple keys) := by
    intro xs
    induction xs with
    | nil => intro acc _ _; rfl
    | cons x xs ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      have hany : acc.any (fun s => compareRows x s keys == .eq) =
          acc.any (fun s => keyTuple keys x == keyTuple keys s) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨s, hs, hcmp⟩
          exact ⟨s, hs, by rw [← hkey_eq x (hxs x (by simp)) s (hacc s hs)]; exact hcmp⟩
        · rintro ⟨s, hs, hkt⟩
          exact ⟨s, hs, by rw [hkey_eq x (hxs x (by simp)) s (hacc s hs)]; exact hkt⟩
      rw [hany]
      split
      · exact ih acc (fun y hy => hxs y (by simp [hy])) hacc
      · exact ih (acc ++ [x]) (fun y hy => hxs y (by simp [hy])) (fun y hy => by
          rcases List.mem_append.mp hy with ha | hx
          · exact hacc y ha
          · simp only [List.mem_singleton] at hx; subst hx; exact hxs y (by simp))
  have hlen1 : (distinctBy (fun a b => compareRows a b keys == .eq) l).length =
      ((distinctBy (fun a b => keyTuple keys a == keyTuple keys b) l).map (keyTuple keys)).length := by
    rw [← List.length_map (f := keyTuple keys)]
    exact congrArg List.length (hfold l [] hl (fun _ h => by cases h))
  rw [hlen1]
  have hperm_nodup :
      ((distinctBy (fun a b => keyTuple keys a == keyTuple keys b) l).map (keyTuple keys)).Perm
        (l.map (keyTuple keys)).eraseDups := by
    have hfold_spec : ∀ (xs acc : Table),
        (∀ x, x ∈ (xs.foldl (fun seen r => if seen.any (fun s => keyTuple keys r == keyTuple keys s) then seen else seen ++ [r]) acc).map (keyTuple keys) ↔
              x ∈ xs.map (keyTuple keys) ∨ x ∈ acc.map (keyTuple keys)) ∧
        ((acc.map (keyTuple keys)).Nodup →
          ((xs.foldl (fun seen r => if seen.any (fun s => keyTuple keys r == keyTuple keys s) then seen else seen ++ [r]) acc).map (keyTuple keys)).Nodup) := by
      intro xs
      induction xs with
      | nil => intro acc; exact ⟨fun _ => by simp, fun h => h⟩
      | cons r rs ih =>
        intro acc
        simp only [List.foldl_cons]
        split
        · rename_i hany
          have hkr : keyTuple keys r ∈ acc.map (keyTuple keys) := by
            rw [List.any_eq_true] at hany
            rcases hany with ⟨s, hs, heq⟩
            exact List.mem_map.mpr ⟨s, hs, (eq_of_beq heq).symm⟩
          rcases ih acc with ⟨hm, hnd⟩
          refine ⟨fun x => ?_, hnd⟩
          rw [hm x]
          simp only [List.map_cons, List.mem_cons]
          constructor
          · rintro (h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          · rintro ((rfl | h) | h)
            · exact Or.inr hkr
            · exact Or.inl h
            · exact Or.inr h
        · rename_i hnot
          have hkr_not : keyTuple keys r ∉ acc.map (keyTuple keys) := by
            intro hm
            rcases List.mem_map.mp hm with ⟨s, hs, hkeq⟩
            apply hnot
            rw [List.any_eq_true]
            exact ⟨s, hs, by simp [hkeq]⟩
          rcases ih (acc ++ [r]) with ⟨hm, hnd⟩
          refine ⟨fun x => ?_, fun hacc => hnd ?_⟩
          · rw [hm x]
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false]
            tauto
          · rw [List.map_append, List.map_cons, List.map_nil]
            rw [List.nodup_append]
            refine ⟨hacc, List.nodup_singleton _, fun a ha hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb
            exact hkr_not ha
    rcases hfold_spec l [] with ⟨hm, hnd⟩
    apply (List.perm_ext_iff_of_nodup (hnd List.nodup_nil) (SetEq.nodup_eraseDups _)).mpr
    intro x
    rw [hm x, SetEq.mem_eraseDups]
    simp
  exact hperm_nodup.length_eq

/-- Every peer-invariant `WindowFn` produces the exact same cell for row `r` regardless of
    tie-breaking order or index position across sorted `BagEq` partition tables. -/
theorem WindowFn.run_peerInvariant_bag_congr (fn : WindowFn) (hpi : fn.isPeerInvariant = true)
    (keys : List SortKey) {rows₁ rows₂ : Table}
    (hc : KeysComparable (· ∈ rows₁) keys)
    (hs₁ : rows₁.Pairwise (fun a b => compareRows a b keys ≠ .gt))
    (hs₂ : rows₂.Pairwise (fun a b => compareRows a b keys ≠ .gt))
    (hp : BagEq rows₁ rows₂) {r : Row} (hr : r ∈ rows₁) (i j : Nat) :
    fn.run keys rows₁ r i = fn.run keys rows₂ r j := by
  have hr₂ : r ∈ rows₂ := (hp.mem_iff r).mp hr
  have hc₂ : KeysComparable (· ∈ rows₂) keys := hc.of_perm hp
  cases fn with
  | rowNumber | lead _ _ _ | lag _ _ _ => simp [WindowFn.isPeerInvariant] at hpi
  | rank =>
    simp only [WindowFn.run]
    rw [takeWhile_lt_eq_filter hc hr hs₁, takeWhile_lt_eq_filter hc₂ hr₂ hs₂]
    have hfilt := BagEq.filter (fun a => compareRows a r keys == .lt) hp
    rw [hfilt.length_eq]
  | denseRank =>
    simp only [WindowFn.run]
    rw [takeWhile_lt_eq_filter hc hr hs₁, takeWhile_lt_eq_filter hc₂ hr₂ hs₂]
    rw [distinctBy_compareRows_length_eq hc _ (fun x hx => (List.mem_filter.mp hx).1),
        distinctBy_compareRows_length_eq hc₂ _ (fun x hx => (List.mem_filter.mp hx).1)]
    have hfilt := BagEq.filter (fun a => compareRows a r keys == .lt) hp
    rw [((BagEq.map (keyTuple keys) hfilt).eraseDups).length_eq]
  | aggregate call frame =>
    cases frame with
    | rows _ _ => simp [WindowFn.isPeerInvariant] at hpi
    | range lo hi =>
      simp only [WindowFn.run, Frame.rowsAt]
      exact AggCall.run_bag_congr call (BagEq.filter _ hp)

private theorem zipIdx_map_const_idx {α β : Type} (f : α → β) (xs : List α) (k : Nat) :
    (xs.zipIdx k).map (fun (r, _) => f r) = xs.map f := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx, ih]

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ {xs : List α} {r : α} {i k : Nat}, (r, i) ∈ xs.zipIdx k → r ∈ xs
  | [], _, _, _, h => by cases h
  | x :: xs, r, i, k, h => by
    simp only [List.zipIdx, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x (mem_of_mem_zipIdx htl)

/-- Peer-invariant windows (`rank`, `denseRank`, `range` frames) preserve `BagEq` under
    `KeysComparable` WITHOUT requiring tie-uniqueness! -/
theorem Window.run_bag_congr_of_peerInvariant (w : Window) (hpi : w.isPeerInvariant = true)
    {t₁ t₂ : Table} (hc : KeysComparable (· ∈ t₁) w.order) (hp : BagEq t₁ t₂) :
    BagEq (w.run t₁) (w.run t₂) := by
  unfold Window.run
  dsimp only
  let pkey : Row → Row := fun r => w.partitionBy.map (Row.atCol r)
  have hparts : BagEq (t₁.map pkey).eraseDups (t₂.map pkey).eraseDups :=
    (BagEq.map pkey hp).eraseDups
  apply BagEq.flatMap_congr hparts
  intro k _
  let p₁ := t₁.filter fun r => pkey r == k
  let p₂ := t₂.filter fun r => pkey r == k
  let rows₁ := orderRows w.order p₁
  let rows₂ := orderRows w.order p₂
  have hpb : BagEq p₁ p₂ := BagEq.filter _ hp
  have hrb : BagEq rows₁ rows₂ :=
    (orderRows_perm w.order p₁).trans (hpb.trans (orderRows_perm w.order p₂).symm)
  have hcp₁ : KeysComparable (· ∈ p₁) w.order := hc.mono (fun r hr => (List.mem_filter.mp hr).1)
  have hcr₁ : KeysComparable (· ∈ rows₁) w.order := hcp₁.of_perm (orderRows_perm w.order p₁).symm
  have hs₁ := orderRows_sorted hcp₁
  have hs₂ := orderRows_sorted (hcp₁.of_perm hpb)
  have hpi_all := List.all_eq_true.mp hpi
  have hmap₁ :
      rows₁.zipIdx.map (fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows₁ r i)) =
      rows₁.map (fun r => r ++ w.functions.map (WindowFn.run w.order rows₁ r 0)) := by
    rw [← zipIdx_map_const_idx (fun r => r ++ w.functions.map (WindowFn.run w.order rows₁ r 0)) rows₁ 0]
    apply List.map_congr_left
    intro ⟨r, i⟩ hmem
    have hr : r ∈ rows₁ := mem_of_mem_zipIdx hmem
    dsimp only
    congr 1
    apply List.map_congr_left
    intro fn hfn
    exact WindowFn.run_peerInvariant_bag_congr fn (hpi_all fn hfn) w.order hcr₁ hs₁ hs₁ (BagEq.refl _) hr i 0
  have hmap₂ :
      rows₂.zipIdx.map (fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows₂ r i)) =
      rows₂.map (fun r => r ++ w.functions.map (WindowFn.run w.order rows₁ r 0)) := by
    rw [← zipIdx_map_const_idx (fun r => r ++ w.functions.map (WindowFn.run w.order rows₁ r 0)) rows₂ 0]
    apply List.map_congr_left
    intro ⟨r, i⟩ hmem
    have hr₂ : r ∈ rows₂ := mem_of_mem_zipIdx hmem
    have hr₁ : r ∈ rows₁ := (hrb.mem_iff r).mpr hr₂
    dsimp only
    congr 1
    apply List.map_congr_left
    intro fn hfn
    exact (WindowFn.run_peerInvariant_bag_congr fn (hpi_all fn hfn) w.order hcr₁ hs₁ hs₂ hrb hr₁ 0 i).symm
  show BagEq
    (rows₁.zipIdx.map fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows₁ r i))
    (rows₂.zipIdx.map fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows₂ r i))
  rw [hmap₁, hmap₂]
  exact BagEq.map _ hrb

/-! ## 3. Failed weakenings (counterexamples) -/

/-- Counterexample: even with unique keys, a partitioned window does NOT preserve `ExactEq`
    under `BagEq` because partition discovery order follows the input list. -/
theorem window_partitioned_not_exact_even_keyUnique :
    ∃ (w : Window) (t₁ t₂ : Table),
      KeysComparable (· ∈ t₁) w.order ∧
      PartitionKeyUniqueOn w t₁ ∧
      BagEq t₁ t₂ ∧
      ¬ ExactEq (w.run t₁) (w.run t₂) := by
  refine ⟨{partitionBy := [0], order := [{col := 0}], functions := [.rowNumber]},
    [[1], [2]], [[2], [1]], ?_, ?_, List.Perm.swap [2] [1] [], ?_⟩
  · intro k hk a b ha hb _ _
    simp only [List.mem_singleton] at hk; subst hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · intro a ha b hb hpart _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [Row.atCol]
  · intro heq
    have h1 : (Window.run {partitionBy := [0], order := [{col := 0}], functions := [.rowNumber]}
        [[1], [2]]).head? = some [1, 1] := by
      unfold Window.run
      simp only [List.map_cons, List.map_nil]
      have he : ([[Row.atCol [1] 0], [Row.atCol [2] 0]] : Table).eraseDups = [[1], [2]] := by decide
      rw [he, List.flatMap_cons]
      have hf : ([[1], [2]] : Table).filter (fun r => [Row.atCol r 0] == [1]) = [[1]] := by decide
      rw [hf]
      simp [orderRows, List.mergeSort.eq_2, WindowFn.run]; rfl
    have h2 : (Window.run {partitionBy := [0], order := [{col := 0}], functions := [.rowNumber]}
        [[2], [1]]).head? = some [2, 1] := by
      unfold Window.run
      simp only [List.map_cons, List.map_nil]
      have he : ([[Row.atCol [2] 0], [Row.atCol [1] 0]] : Table).eraseDups = [[2], [1]] := by decide
      rw [he, List.flatMap_cons]
      have hf : ([[2], [1]] : Table).filter (fun r => [Row.atCol r 0] == [2]) = [[2]] := by decide
      rw [hf]
      simp [orderRows, List.mergeSort.eq_2, WindowFn.run]; rfl
    have h := congrArg List.head? heq
    rw [h1, h2] at h
    cases h

/-- Counterexample: dropping tie-uniqueness on a `.rows` aggregate frame with tied order keys
    breaks even `SetEq` under `BagEq`. -/
theorem window_rowsFrame_tied_not_set_congr :
    ∃ (w : Window) (t₁ t₂ : Table),
      KeysComparable (· ∈ t₁) w.order ∧
      BagEq t₁ t₂ ∧
      ¬ SetEq (w.run t₁) (w.run t₂) := by
  let w : Window :=
    { order := [{col := 0}]
      functions := [.aggregate {fn := .sum (.col 1)} (.rows none (some 0))] }
  refine ⟨w, [[1, 10], [1, 20]], [[1, 20], [1, 10]], ?_,
    List.Perm.swap [1, 20] [1, 10] [], ?_⟩
  · intro k hk a b ha hb _ _
    simp only [w, List.mem_singleton] at hk; subst hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · intro hset
    have hord1 : orderRows [{col := 0}] [[1, 10], [1, 20]] = [[1, 10], [1, 20]] := by
      simp [orderRows, List.mergeSort.eq_3, List.mergeSort.eq_2, List.MergeSort.Internal.splitInTwo_fst,
        List.MergeSort.Internal.splitInTwo_snd, List.merge, compareRows, SortKey.compareRows, Row.atCol]
    have hord2 : orderRows [{col := 0}] [[1, 20], [1, 10]] = [[1, 20], [1, 10]] := by
      simp [orderRows, List.mergeSort.eq_3, List.mergeSort.eq_2, List.MergeSort.Internal.splitInTwo_fst,
        List.MergeSort.Internal.splitInTwo_snd, List.merge, compareRows, SortKey.compareRows, Row.atCol]
    have h1 : w.run [[1, 10], [1, 20]] = [[1, 10, 10], [1, 20, 30]] := by
      unfold Window.run
      dsimp only [w]
      simp only [List.map_cons, List.map_nil]
      have he : ([[], []] : Table).eraseDups = [[]] := by decide
      rw [he]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hf : ([[1, 10], [1, 20]] : Table).filter (fun _ => ([] : Row) == []) = [[1, 10], [1, 20]] := by decide
      rw [hf, hord1]
      have hf0 : Frame.rowsAt [{col := 0}] [[1, 10], [1, 20]] [1, 10] 0 (.rows none (some 0)) =
          [[1, 10]] := by decide
      have hf1 : Frame.rowsAt [{col := 0}] [[1, 10], [1, 20]] [1, 20] 1 (.rows none (some 0)) =
          [[1, 10], [1, 20]] := by decide
      have h10 : Cell.number? (10 : Cell) = some 10 := rfl
      have h20 : Cell.number? (20 : Cell) = some 20 := rfl
      simp only [List.zipIdx, List.map_cons, List.map_nil, WindowFn.run, hf0, hf1,
        AggCall.run, orderRows, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true,
        List.filter_cons, List.filter_nil, test, Pred.eval, Truth.accept_some,
        Aggregate.eval, finishSum, numbers, List.filterMap_cons, List.filterMap_nil,
        Expr.eval, Row.atCol, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, h10, h20, List.length_cons, List.length_nil,
        List.sum_cons, List.sum_nil, Option.map_some, List.cons_append, List.nil_append,
        add_zero, OfNat.ofNat_ne_zero, Nat.add_eq_zero_iff, and_false, one_ne_zero]
      exact congrArg (fun x => [[1, 10, 10], [1, 20, Cell.num x]])
        (show (10 : ℚ) + 20 = 30 by
          rw [← Nat.cast_ofNat (n := 10), ← Nat.cast_ofNat (n := 20), ← Nat.cast_add]; rfl)
    have h2 : w.run [[1, 20], [1, 10]] = [[1, 20, 20], [1, 10, 30]] := by
      unfold Window.run
      dsimp only [w]
      simp only [List.map_cons, List.map_nil]
      have he : ([[], []] : Table).eraseDups = [[]] := by decide
      rw [he]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hf : ([[1, 20], [1, 10]] : Table).filter (fun _ => ([] : Row) == []) = [[1, 20], [1, 10]] := by decide
      rw [hf, hord2]
      have hf0 : Frame.rowsAt [{col := 0}] [[1, 20], [1, 10]] [1, 20] 0 (.rows none (some 0)) =
          [[1, 20]] := by decide
      have hf1 : Frame.rowsAt [{col := 0}] [[1, 20], [1, 10]] [1, 10] 1 (.rows none (some 0)) =
          [[1, 20], [1, 10]] := by decide
      have h10 : Cell.number? (10 : Cell) = some 10 := rfl
      have h20 : Cell.number? (20 : Cell) = some 20 := rfl
      simp only [List.zipIdx, List.map_cons, List.map_nil, WindowFn.run, hf0, hf1,
        AggCall.run, orderRows, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true,
        List.filter_cons, List.filter_nil, test, Pred.eval, Truth.accept_some,
        Aggregate.eval, finishSum, numbers, List.filterMap_cons, List.filterMap_nil,
        Expr.eval, Row.atCol, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, h10, h20, List.length_cons, List.length_nil,
        List.sum_cons, List.sum_nil, Option.map_some, List.cons_append, List.nil_append,
        add_zero, OfNat.ofNat_ne_zero, Nat.add_eq_zero_iff, and_false, one_ne_zero]
      exact congrArg (fun x => [[1, 20, 20], [1, 10, Cell.num x]])
        (show (20 : ℚ) + 10 = 30 by
          rw [← Nat.cast_ofNat (n := 20), ← Nat.cast_ofNat (n := 10), ← Nat.cast_add]; rfl)
    rw [h1, h2] at hset
    have hmem : ([1, 10, 10] : Row) ∈ ([[1, 20, 20], [1, 10, 30]] : Table) :=
      (hset [1, 10, 10]).mp (by simp)
    revert hmem; decide

end SummonDB
