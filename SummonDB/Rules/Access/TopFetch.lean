import SummonDB.DAG.Inputs
import SummonDB.Rewrite.Registry.Core
import SummonDB.Semantics.Laws.Order

namespace SummonDB

namespace TopFetch

/-!
## Verified Bounded Top-K Without Full Sort (Exact Stable Ties)

Maintains a sorted buffer of at most `k` rows via left-to-right bounded insertion,
avoiding full sorting while proving exact equality with `(xs.mergeSort le).take k`
including exact stable tie preservation on any total preorder.
-/

/-- Insert `x` into a sorted list `ys`, keeping earlier equal-key elements ahead of `x`. -/
def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if le y x then y :: insertSorted le x ys
    else x :: y :: ys

/-- Left-to-right stable insertion sort (proof specification). -/
def stableInsertionSort {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => insertSorted le x acc) []

/-- Bounded insertion maintaining at most `k` smallest elements in exact stable order. -/
def insertTopK {α : Type} (le : α → α → Bool) : Nat → α → List α → List α
  | 0, _, _ => []
  | _ + 1, x, [] => [x]
  | k + 1, x, y :: ys =>
    if le y x then y :: insertTopK le k x ys
    else x :: (y :: ys).take k

/-- Single-pass bounded top-K scan maintaining at most `k` elements without full sort. -/
def boundedTopK {α : Type} (le : α → α → Bool) (k : Nat) (xs : List α) : List α :=
  xs.foldl (fun acc x => insertTopK le k x acc) []

/-- Equivalence predicate induced by a total preorder comparator `le`. -/
def eqv {α : Type} (le : α → α → Bool) (p x : α) : Bool :=
  le p x && le x p

theorem insertTopK_length_le {α : Type} (le : α → α → Bool) (k : Nat) (x : α) (acc : List α) :
    (insertTopK le k x acc).length ≤ k := by
  induction k generalizing acc with
  | zero => simp [insertTopK]
  | succ k ih =>
    cases acc with
    | nil => simp [insertTopK]
    | cons y ys =>
      unfold insertTopK
      split
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih ys)
      · simp only [List.length_cons, List.length_take]
        omega

theorem boundedTopK_length_le {α : Type} (le : α → α → Bool) (k : Nat) (xs : List α) :
    (boundedTopK le k xs).length ≤ k := by
  have h : ∀ (xs acc : List α), acc.length ≤ k →
      (xs.foldl (fun a x => insertTopK le k x a) acc).length ≤ k := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc _
      exact ih (insertTopK le k x acc) (insertTopK_length_le le k x acc)
  exact h xs [] (Nat.zero_le k)

private theorem take_cons_take {α : Type} (k : Nat) (y : α) (ys : List α) :
    (y :: ys.take k).take k = (y :: ys).take k := by
  cases k with
  | zero => rfl
  | succ m =>
    simp [List.take_take, Nat.min_eq_right (Nat.le_succ m)]

theorem insertTopK_take {α : Type} (le : α → α → Bool) (k : Nat) (x : α) (ys : List α) :
    insertTopK le k x (ys.take k) = (insertSorted le x ys).take k := by
  induction k generalizing ys with
  | zero => simp [insertTopK]
  | succ k ih =>
    cases ys with
    | nil => simp [insertTopK, insertSorted]
    | cons y ys =>
      simp only [List.take_succ_cons, insertTopK, insertSorted]
      split
      · simp only [List.take_succ_cons, ih ys]
      · simp only [List.take_succ_cons, take_cons_take]

theorem boundedTopK_eq_take_stableInsertionSort {α : Type} (le : α → α → Bool)
    (k : Nat) (xs : List α) :
    boundedTopK le k xs = (stableInsertionSort le xs).take k := by
  have h : ∀ (xs acc : List α),
      xs.foldl (fun a x => insertTopK le k x a) (acc.take k) =
      (xs.foldl (fun a x => insertSorted le x a) acc).take k := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, insertTopK_take, ih]
  simpa [boundedTopK, stableInsertionSort] using h xs []

theorem insertTopK_map {α β : Type} (f : α → β)
    (le₁ : α → α → Bool) (le₂ : β → β → Bool)
    (hcomm : ∀ a b, le₂ (f a) (f b) = le₁ a b)
    (k : Nat) (x : α) (acc : List α) :
    (insertTopK le₁ k x acc).map f = insertTopK le₂ k (f x) (acc.map f) := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    cases acc with
    | nil => rfl
    | cons y ys =>
      simp only [insertTopK, List.map_cons, hcomm y x]
      split
      · simp only [List.map_cons, ih ys]
      · simp only [List.map_cons, List.map_take]

theorem boundedTopK_map {α β : Type} (f : α → β)
    (le₁ : α → α → Bool) (le₂ : β → β → Bool)
    (hcomm : ∀ a b, le₂ (f a) (f b) = le₁ a b)
    (k : Nat) (xs : List α) :
    (boundedTopK le₁ k xs).map f = boundedTopK le₂ k (xs.map f) := by
  have h : ∀ (xs acc : List α),
      (xs.foldl (fun a x => insertTopK le₁ k x a) acc).map f =
      (xs.map f).foldl (fun a x => insertTopK le₂ k x a) (acc.map f) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, ih, insertTopK_map f le₁ le₂ hcomm]
  simpa [boundedTopK] using h xs []

private theorem le_refl_of_total {α : Type} {le : α → α → Bool}
    (htotal : ∀ a b, (le a b || le b a) = true) (a : α) : le a a = true := by
  have h := htotal a a
  simpa using h

private theorem le_of_not_le {α : Type} {le : α → α → Bool}
    (htotal : ∀ a b, (le a b || le b a) = true) {a b : α} (h : le a b = false) :
    le b a = true := by
  have ht := htotal a b
  rw [h] at ht
  simpa using ht

private theorem insertSorted_perm {α : Type} (le : α → α → Bool) (x : α) (ys : List α) :
    (insertSorted le x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertSorted
    split
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
    · exact .refl _

private theorem stableInsertionSort_perm {α : Type} (le : α → α → Bool) (xs : List α) :
    (stableInsertionSort le xs).Perm xs := by
  have h : ∀ (xs acc : List α),
      (xs.foldl (fun a x => insertSorted le x a) acc).Perm (xs ++ acc) := by
    intro xs
    induction xs with
    | nil => intro acc; exact .refl _
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.cons_append]
      exact (ih (insertSorted le x acc)).trans
        ((List.Perm.append_left xs (insertSorted_perm le x acc)).trans
          List.perm_middle)
  simpa [stableInsertionSort] using h xs []

private theorem insertSorted_sorted {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (x : α) {ys : List α} (hys : ys.Pairwise (fun a b => le a b = true)) :
    (insertSorted le x ys).Pairwise (fun a b => le a b = true) := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hys
    rcases hys with ⟨hy_all, hys_pw⟩
    unfold insertSorted
    cases hle : le y x with
    | true =>
      simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨?_, ih hys_pw⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insertSorted_perm le x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzy
      · exact hle
      · exact hy_all z hzy
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      have hxy : le x y = true := le_of_not_le htotal hle
      refine ⟨?_, hy_all, hys_pw⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact htrans x y z hxy (hy_all z hzy)

private theorem stableInsertionSort_sorted {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (xs : List α) :
    (stableInsertionSort le xs).Pairwise (fun a b => le a b = true) := by
  have h : ∀ (xs acc : List α),
      acc.Pairwise (fun a b => le a b = true) →
      (xs.foldl (fun a x => insertSorted le x a) acc).Pairwise (fun a b => le a b = true) := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      exact ih (insertSorted le x acc) (insertSorted_sorted htrans htotal x hacc)
  exact h xs [] .nil

private theorem filter_eqv_nil_of_gt {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    {p x y : α} {ys : List α}
    (hle : le y x = false)
    (heqv : eqv le p x = true)
    (hys : (y :: ys).Pairwise (fun a b => le a b = true)) :
    (y :: ys).filter (eqv le p) = [] := by
  rw [List.filter_eq_nil_iff]
  intro w hw
  simp only [eqv, Bool.and_eq_true] at heqv ⊢
  intro hpw
  have hyw : le y w = true := by
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact le_refl_of_total htotal _
    · exact (List.pairwise_cons.mp hys).1 w hmem
  have hwx : le w x = true := htrans w p x hpw.2 heqv.1
  have hyx : le y x = true := htrans y w x hyw hwx
  rw [hle] at hyx
  cases hyx

private theorem insertSorted_filter_eqv {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (p x : α) {ys : List α} (hys : ys.Pairwise (fun a b => le a b = true)) :
    (insertSorted le x ys).filter (eqv le p) = ys.filter (eqv le p) ++ [x].filter (eqv le p) := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hys' := (List.pairwise_cons.mp hys).2
    unfold insertSorted
    cases hle : le y x with
    | true =>
      simp only [↓reduceIte]
      rw [List.filter_cons, List.filter_cons, ih hys']
      split <;> simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases heqv : eqv le p x with
      | false => simp [List.filter_cons, heqv]
      | true =>
        have hnil := filter_eqv_nil_of_gt htrans htotal hle heqv hys
        rw [List.filter_cons, heqv]
        simp [hnil, heqv]

private theorem stableInsertionSort_filter_eqv {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (p : α) (xs : List α) :
    (stableInsertionSort le xs).filter (eqv le p) = xs.filter (eqv le p) := by
  have h : ∀ (xs acc : List α),
      acc.Pairwise (fun a b => le a b = true) →
      (xs.foldl (fun a x => insertSorted le x a) acc).filter (eqv le p) =
      acc.filter (eqv le p) ++ xs.filter (eqv le p) := by
    intro xs
    induction xs with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      rw [ih (insertSorted le x acc) (insertSorted_sorted htrans htotal x hacc),
        insertSorted_filter_eqv htrans htotal p x hacc, List.append_assoc]
      congr 1
      simp only [List.filter_cons]
      split <;> simp
  simpa [stableInsertionSort] using h xs [] .nil

private theorem merge_filter_eqv {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (p : α) :
    ∀ {xs ys : List α},
      xs.Pairwise (fun a b => le a b = true) →
      ys.Pairwise (fun a b => le a b = true) →
      (List.merge xs ys le).filter (eqv le p) = xs.filter (eqv le p) ++ ys.filter (eqv le p)
  | [], ys, _, _ => by simp [List.merge]
  | x :: xs, [], _, _ => by simp [List.merge]
  | x :: xs, y :: ys, hxs, hys => by
    simp only [List.merge]
    cases hle : le x y with
    | true =>
      simp only [↓reduceIte]
      have hxs' := (List.pairwise_cons.mp hxs).2
      rw [List.filter_cons, List.filter_cons, merge_filter_eqv htrans htotal p hxs' hys]
      split <;> simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hys' := (List.pairwise_cons.mp hys).2
      rw [List.filter_cons, merge_filter_eqv htrans htotal p hxs hys']
      cases heqv : eqv le p y with
      | false =>
        simp [List.filter_cons, heqv]
      | true =>
        have hnil := filter_eqv_nil_of_gt htrans htotal hle heqv hxs
        rw [hnil, List.filter_cons, heqv]
        simp

private theorem mergeSort_filter_eqv {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (p : α) (xs : List α) :
    (xs.mergeSort le).filter (eqv le p) = xs.filter (eqv le p) := by
  have hgo : ∀ (n : Nat) (l : List α), l.length ≤ n →
      (l.mergeSort le).filter (eqv le p) = l.filter (eqv le p) := by
    intro n
    induction n with
    | zero =>
      intro l hle
      cases l with
      | nil => simp [List.mergeSort]
      | cons _ _ => simp at hle
    | succ n ih =>
      intro l hle
      match l with
      | [] => simp [List.mergeSort.eq_1]
      | [a] => simp [List.mergeSort.eq_2]
      | a :: b :: rest =>
        rw [List.mergeSort.eq_3]
        simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd,
          List.length_cons]
        let m := (rest.length + 1 + 1 + 1) / 2
        have h1len : ((a :: b :: rest).take m).length ≤ n := by
          simp only [List.length_take, List.length_cons] at hle ⊢; omega
        have h2len : ((a :: b :: rest).drop m).length ≤ n := by
          simp only [List.length_drop, List.length_cons] at hle ⊢; omega
        have hpw1 := List.sorted_mergeSort htrans htotal ((a :: b :: rest).take m)
        have hpw2 := List.sorted_mergeSort htrans htotal ((a :: b :: rest).drop m)
        rw [merge_filter_eqv htrans htotal p hpw1 hpw2,
          ih _ h1len, ih _ h2len, ← List.filter_append, List.take_append_drop]
  exact hgo xs.length xs (Nat.le_refl _)

private theorem eq_of_sorted_perm_filter_eqv {α : Type} {le : α → α → Bool}
    (htotal : ∀ a b, (le a b || le b a) = true) :
    ∀ {l₁ l₂ : List α},
      l₁.Pairwise (fun a b => le a b = true) →
      l₂.Pairwise (fun a b => le a b = true) →
      l₁.Perm l₂ →
      (∀ p, l₁.filter (eqv le p) = l₂.filter (eqv le p)) →
      l₁ = l₂
  | [], l₂, _, _, hp, _ => hp.nil_eq
  | a :: as, [], _, _, hp, _ => by cases hp.symm.nil_eq
  | a :: as, b :: bs, h₁, h₂, hp, hfilt => by
    have hab : le a b = true := by
      have hbmem : b ∈ a :: as := hp.symm.subset (by simp)
      rcases List.mem_cons.mp hbmem with rfl | hmem
      · exact le_refl_of_total htotal _
      · exact (List.pairwise_cons.mp h₁).1 b hmem
    have hba : le b a = true := by
      have hamem : a ∈ b :: bs := hp.subset (by simp)
      rcases List.mem_cons.mp hamem with rfl | hmem
      · exact le_refl_of_total htotal _
      · exact (List.pairwise_cons.mp h₂).1 a hmem
    have haa : eqv le a a = true := by
      simp [eqv, le_refl_of_total htotal a]
    have hab_eqv : eqv le a b = true := by
      simp [eqv, hab, hba]
    have hfa := hfilt a
    simp only [List.filter_cons, haa, hab_eqv, ↓reduceIte, List.cons.injEq] at hfa
    rcases hfa with ⟨rfl, _⟩
    congr 1
    apply eq_of_sorted_perm_filter_eqv htotal
      (List.pairwise_cons.mp h₁).2
      (List.pairwise_cons.mp h₂).2
      hp.cons_inv
    intro p
    have hfp := hfilt p
    simp only [List.filter_cons] at hfp
    split at hfp
    · exact (List.cons.inj hfp).2
    · exact hfp

/-- Exact equality between stable insertion sort and `List.mergeSort` on a total preorder. -/
theorem stableInsertionSort_eq_mergeSort {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (xs : List α) :
    stableInsertionSort le xs = xs.mergeSort le := by
  apply eq_of_sorted_perm_filter_eqv htotal
    (stableInsertionSort_sorted htrans htotal xs)
    (List.sorted_mergeSort htrans htotal xs)
    ((stableInsertionSort_perm le xs).trans (List.mergeSort_perm xs le).symm)
  intro p
  rw [stableInsertionSort_filter_eqv htrans htotal p xs,
      mergeSort_filter_eqv htrans htotal p xs]

/-- Bounded top-K scan equals `(xs.mergeSort le).take k` with exact stable tie order. -/
theorem boundedTopK_eq_take_mergeSort {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (k : Nat) (xs : List α) :
    boundedTopK le k xs = (xs.mergeSort le).take k := by
  rw [boundedTopK_eq_take_stableInsertionSort, stableInsertionSort_eq_mergeSort htrans htotal]

end TopFetch

/-- Execute an ordered `OFFSET offset FETCH fetch` slice via bounded top-K without full sort. -/
def topKSlice (keys : List SortKey) (offset fetch : Nat) (rows : Table) : Table :=
  if fetch == 0 then []
  else
    (TopFetch.boundedTopK (fun a b => compareRows a b keys != .gt) (offset + fetch) rows).drop offset

theorem topKSlice_length_le (keys : List SortKey) (offset fetch : Nat) (rows : Table) :
    (topKSlice keys offset fetch rows).length ≤ fetch := by
  unfold topKSlice
  split
  · simp
  · simp only [List.length_drop]
    have h := TopFetch.boundedTopK_length_le
      (fun a b => compareRows a b keys != .gt) (offset + fetch) rows
    omega

theorem boundedTopK_orderRows_eq {keys : List SortKey} (hkeys : keys ≠ [])
    (k : Nat) (rows : Table) (hc : KeysComparable (· ∈ rows) keys) :
    TopFetch.boundedTopK (fun a b => compareRows a b keys != .gt) k rows =
      (orderRows keys rows).take k := by
  have hemp : keys.isEmpty = false := by
    cases keys with
    | nil => exact absurd rfl hkeys
    | cons _ _ => rfl
  simp only [orderRows, hemp, Bool.false_eq_true, ↓reduceIte]
  let Sub := { r : Row // r ∈ rows }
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
  have hattach : rows.attach.map Subtype.val = rows := by
    rw [List.map_attach_eq_pmap]
    simp
  have h1 : (TopFetch.boundedTopK leSub k rows.attach).map Subtype.val =
      TopFetch.boundedTopK leRow k rows := by
    rw [TopFetch.boundedTopK_map Subtype.val leSub leRow (fun _ _ => rfl), hattach]
  have h2 : (rows.attach.mergeSort leSub).map Subtype.val = rows.mergeSort leRow := by
    rw [List.mergeSort_map_comm Subtype.val leSub leRow (fun _ _ => rfl), hattach]
  rw [← h1, TopFetch.boundedTopK_eq_take_mergeSort htrans htotal k rows.attach,
      List.map_take, h2]

theorem topKSlice_eq_sort_slice {keys : List SortKey} (hkeys : keys ≠ [])
    (offset fetch : Nat) (rows : Table) (hc : KeysComparable (· ∈ rows) keys) :
    topKSlice keys offset fetch rows =
      limitRows (some fetch) ((orderRows keys rows).drop offset) := by
  unfold topKSlice
  cases fetch with
  | zero => simp [limitRows]
  | succ m =>
    simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, limitRows]
    rw [boundedTopK_orderRows_eq hkeys (offset + (m + 1)) rows hc,
        List.drop_take, Nat.add_sub_cancel_left]

theorem keysComparable_of_sortable_accepts (s : Schema) (keys : List SortKey) (rows : Table)
    (hsort : s.sortable keys = true) (hacc : rows.all s.accepts = true) :
    KeysComparable (· ∈ rows) keys := by
  have hord : ∀ k ∈ keys, (s[k.col]?.all DataType.ordered) = true := by
    intro k hk
    have hany := (List.all_eq_true.mp hsort) k hk
    cases hcol : s[k.col]? with
    | none => simp [hcol] at hany
    | some dt => simpa [hcol] using hany
  exact (Schema.accepts_keysComparable s keys hord).mono
    (fun r hr => List.all_eq_true.mp hacc r hr)

namespace DAG

/-- Certified `Expansion` pushing an ordered top-N slice (`.sort (k :: ks) offset (some fetch)`)
    onto an immediate literal source (`.values s rows`) via verified bounded top-K without full
    sort, preserving exact stable ties (`access.topn-pushdown`). -/
def topFetchExpansion : Expansion where
  apply g n := match n with
    | .sort (k :: ks) offset (some fetch) i =>
      match prior g i with
      | .values s rows =>
        if s.sortable (k :: ks) && rows.all s.accepts then
          .keep (.values s (topKSlice (k :: ks) offset fetch rows))
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | sort keys offset fetch i =>
      cases keys with
      | nil => rfl
      | cons k ks =>
        cases fetch with
        | none => rfl
        | some count =>
          dsimp only
          cases hpr : prior g i with
          | values s rows =>
            dsimp only
            split
            · next hok =>
              simp only [Bool.and_eq_true] at hok
              have hchild : read (tables db g) i = rows := by
                have := prior_exec db g i
                rw [hpr] at this
                exact this.symm
              have hc : KeysComparable (· ∈ rows) (k :: ks) :=
                keysComparable_of_sortable_accepts s (k :: ks) rows hok.1 hok.2
              change topKSlice (k :: ks) offset count rows =
                limitRows (some count) ((orderRows (k :: ks) (read (tables db g) i)).drop offset)
              rw [hchild]
              exact topKSlice_eq_sort_slice (List.cons_ne_nil k ks) offset count rows hc
            · rfl
          | _ => rfl
    | _ => rfl

/-- Certified `Rule` for `access.topn-pushdown`: pushes an ordered bounded top-N slice onto a
    literal `VALUES` source using a verified bounded top-K scan without full sort. -/
def TopFetchTopicRule : Rule :=
  .ofExpansion
    ⟨"access.topn-pushdown", "access", [.explore], 45,
      fun | .sort (_ :: _) _ (some _) _ => true | _ => false⟩
    topFetchExpansion

end DAG
end SummonDB
