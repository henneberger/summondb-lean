import SummonDB.Metadata.Cardinality.Bounds

namespace SummonDB.CardinalityLemmas

/-! ## Helper List Lemmas -/

theorem length_eraseDups_loop_le {α : Type} [BEq α] :
    ∀ (as bs : List α), (List.eraseDups.loop as bs).length ≤ as.length + bs.length
  | [], bs => by simp [List.eraseDups.loop]
  | a :: as, bs => by
    simp only [List.eraseDups.loop]
    cases List.elem a bs
    · simp only
      have ih := length_eraseDups_loop_le as (a :: bs)
      simp only [List.length_cons] at ih ⊢
      omega
    · simp only
      have ih := length_eraseDups_loop_le as bs
      simp only [List.length_cons]
      omega

theorem le_length_eraseDups_loop {α : Type} [BEq α] :
    ∀ (as bs : List α), bs.length ≤ (List.eraseDups.loop as bs).length
  | [], bs => by simp [List.eraseDups.loop]
  | a :: as, bs => by
    simp only [List.eraseDups.loop]
    cases List.elem a bs
    · simp only
      have ih := le_length_eraseDups_loop as (a :: bs)
      simp only [List.length_cons] at ih
      omega
    · simp only
      exact le_length_eraseDups_loop as bs

theorem mem_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (as bs : List α) (x : α), x ∈ List.eraseDups.loop as bs ↔ x ∈ as ∨ x ∈ bs
  | [], bs, x => by simp [List.eraseDups.loop]
  | a :: as, bs, x => by
    simp only [List.eraseDups.loop]
    cases h : List.elem a bs
    · simp only
      rw [mem_eraseDups_loop as (a :: bs) x]
      simp only [List.mem_cons]
      tauto
    · simp only
      rw [mem_eraseDups_loop as bs x]
      have ha : a ∈ bs := List.elem_iff.mp h
      simp only [List.mem_cons]
      constructor
      · intro hx; rcases hx with hx | hx; exact Or.inl (Or.inr hx); exact Or.inr hx
      · intro hx; rcases hx with (rfl | hx) | hx
        · exact Or.inr ha
        · exact Or.inl hx
        · exact Or.inr hx

theorem nodup_append_singleton {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (ha : a ∉ xs) : (xs ++ [a]).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxa : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have hxs : a ∉ xs := fun h => ha (List.mem_cons_of_mem x h)
    refine List.nodup_cons.mpr ⟨?_, ih hnd.2 hxs⟩
    intro hmem
    rcases List.mem_append.mp hmem with hx | hx
    · exact hnd.1 hx
    · simp at hx; exact hxa hx

theorem nodup_reverse_of_nodup {α : Type} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact nodup_append_singleton (nodup_reverse_of_nodup h.2) (by simpa using h.1)

theorem nodup_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (as bs : List α), bs.Nodup → (List.eraseDups.loop as bs).Nodup
  | [], bs, h => by simpa [List.eraseDups.loop] using nodup_reverse_of_nodup h
  | a :: as, bs, h => by
    simp only [List.eraseDups.loop]
    cases hcont : List.elem a bs
    · simp only
      apply nodup_eraseDups_loop as (a :: bs)
      refine List.nodup_cons.mpr ⟨?_, h⟩
      intro ha
      have : List.elem a bs = true := List.elem_iff.mpr ha
      rw [hcont] at this
      cases this
    · exact nodup_eraseDups_loop as bs h

theorem length_eraseDups_le {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  simpa [List.eraseDups] using length_eraseDups_loop_le xs []

theorem min_one_le_length_eraseDups {α : Type} [BEq α] (xs : List α) :
    min 1 xs.length ≤ xs.eraseDups.length := by
  cases xs with
  | nil => simp [List.eraseDups, List.eraseDups.loop]
  | cons a as =>
    have h := le_length_eraseDups_loop as [a]
    simp only [List.length_singleton] at h
    have h1 : min 1 (a :: as).length = 1 := by simp
    rw [h1]
    simpa [List.eraseDups, List.eraseDups.loop] using h

theorem mem_eraseDups_of_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : x ∈ xs) : x ∈ xs.eraseDups := by
  simp only [List.eraseDups, mem_eraseDups_loop]
  exact Or.inl h

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDups_loop xs [] List.nodup_nil

theorem length_setRows_le (all : Bool) (t : Table) : (setRows all t).length ≤ t.length := by
  cases all
  · exact length_eraseDups_le t
  · exact Nat.le_refl _

theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (xs.filterMap f).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    cases h : f x <;> simp [List.filterMap, h]
    · exact Nat.le_trans (length_filterMap_le f xs) (Nat.le_succ _)
    · exact length_filterMap_le f xs

theorem length_flatMap_le_mul {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self)
    have hxs := length_flatMap_le_mul f k xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem mul_le_length_flatMap {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, k ≤ (f x).length) → xs.length * k ≤ (xs.flatMap f).length
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self)
    have hxs := mul_le_length_flatMap f k xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem length_flatMap_eq_mul {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length = k) → (xs.flatMap f).length = xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self)
    have hxs := length_flatMap_eq_mul f k xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem length_flatMap_le_of_le {α β γ : Type} (f : α → List β) (g : α → List γ) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ (g x).length) →
      (xs.flatMap f).length ≤ (xs.flatMap g).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self)
    have hxs := length_flatMap_le_of_le f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append]
    omega

theorem length_filter_le_of_imp {α : Type} (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := length_filter_le_of_imp p q h xs
    simp only [List.filter_cons]
    cases hp : p x
    · cases q x <;> simp <;> omega
    · have hq := h x hp
      simp [hq]
      omega

theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    cases hp : p x <;> simp [List.filter_cons, hp] <;> omega

theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by
    simp [sum_map_add f g xs]
    omega

theorem sum_indicator_nodup {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (ks : List α), ks.Nodup → x ∈ ks → (ks.map fun k => if x == k then 1 else 0).sum = 1
  | [], _, hx => nomatch hx
  | k :: ks, hnd, hx => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hk, hnd'⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases hxk : x = k
    · subst hxk
      have hzero : (ks.map fun y => if x == y then 1 else 0).sum = 0 := by
        clear hnd' hx
        induction ks with
        | nil => rfl
        | cons y ys ih =>
          have hxy : x ≠ y := fun h => hk (h ▸ List.mem_cons_self)
          have hys : x ∉ ys := fun h => hk (List.mem_cons_of_mem y h)
          have hbeq : (x == y) = false := beq_false_of_ne hxy
          simp [hbeq, ih hys]
      simp [hzero]
    · have hx' : x ∈ ks := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxk
        · exact hmem
      have hbeq : (x == k) = false := beq_false_of_ne hxk
      simp [hbeq, sum_indicator_nodup x ks hnd' hx']

theorem sum_filter_eq_length {α β : Type} [BEq β] [LawfulBEq β]
    (key : α → β) (ks : List β) (hnd : ks.Nodup) :
    ∀ (t : List α), (∀ r ∈ t, key r ∈ ks) →
      (ks.map fun k => (t.filter fun r => key r == k).length).sum = t.length
  | [], _ => by
    simp only [List.filter_nil, List.length_nil]
    induction ks with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  | r :: rs, hmem => by
    have hr : key r ∈ ks := hmem r List.mem_cons_self
    have hrs : ∀ x ∈ rs, key x ∈ ks := fun x hx => hmem x (List.mem_cons_of_mem r hx)
    have hsplit : (ks.map fun k => ((r :: rs).filter fun x => key x == k).length) =
        (ks.map fun k => (if key r == k then 1 else 0) + (rs.filter fun x => key x == k).length) := by
      apply List.map_congr_left
      intro k _
      cases h : (key r == k)
      · simp [List.filter_cons, h]
      · simp [List.filter_cons, h]; omega
    rw [hsplit, sum_map_add, sum_indicator_nodup (key r) ks hnd hr,
        sum_filter_eq_length key ks hnd rs hrs]
    simp [Nat.add_comm]

theorem length_window_run (w : Window) (t : Table) : (w.run t).length = t.length := by
  unfold Window.run
  let key : Row → Row := fun r => w.partitionBy.map (Row.atCol r)
  let ks := (t.map key).eraseDups
  have hmap : (ks.flatMap fun k =>
      let rows := orderRows w.order (t.filter fun r => key r == k)
      rows.zipIdx.map fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows r i)).length =
      (ks.map fun k => (t.filter fun r => key r == k).length).sum := by
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [List.length_map, List.length_zipIdx]
    exact (orderRows_perm w.order _).length_eq
  rw [hmap]
  apply sum_filter_eq_length key ks (nodup_eraseDups (t.map key)) t
  intro r hr
  exact mem_eraseDups_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem length_matchBag_le_left (keep : Bool) :
    ∀ (xs ys : Table), (matchBag keep xs ys).length ≤ xs.length
  | [], _ => Nat.le_refl 0
  | x :: xs, ys => by
    have ih := length_matchBag_le_left keep xs (ys.erase x)
    simp only [matchBag]
    split <;> simp <;> omega

theorem length_matchBag_true_le_right :
    ∀ (xs ys : Table), (matchBag true xs ys).length ≤ ys.length
  | [], _ => Nat.zero_le _
  | x :: xs, ys => by
    simp only [matchBag]
    cases h : ys.contains x
    · simp only [h, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      have her : ys.erase x = ys := List.erase_of_not_mem (by simpa using h)
      rw [her]
      exact length_matchBag_true_le_right xs ys
    · simp only [h, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hmem : x ∈ ys := by simpa using h
      have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < ys.length := List.length_pos_of_mem hmem
      have ih := length_matchBag_true_le_right xs (ys.erase x)
      omega

theorem sub_le_length_matchBag_false :
    ∀ (xs ys : Table), xs.length - ys.length ≤ (matchBag false xs ys).length
  | [], _ => by simp
  | x :: xs, ys => by
    simp only [matchBag]
    cases h : ys.contains x
    · simp only [h, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have her : ys.erase x = ys := List.erase_of_not_mem (by simpa using h)
      rw [her]
      have ih := sub_le_length_matchBag_false xs ys
      omega
    · simp only [h, beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
      have hmem : x ∈ ys := by simpa using h
      have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < ys.length := List.length_pos_of_mem hmem
      have ih := sub_le_length_matchBag_false xs (ys.erase x)
      simp only [List.length_cons]
      omega

theorem matchBag_false_nil : ∀ (xs : Table), matchBag false xs [] = xs
  | [] => rfl
  | x :: xs => by simp [matchBag, matchBag_false_nil xs]

theorem length_updateRows (p : Row → Bool) (f : Row → Row) :
    ∀ (old input : Table), (updateRows p f old input).length = old.length
  | [], _ => rfl
  | r :: rs, input => by
    simp only [updateRows]
    split <;> simp [length_updateRows]

theorem length_limitRows (fetch : Option Nat) (t : Table) :
    (limitRows fetch t).length = fetch.elim t.length (min · t.length) := by
  cases fetch <;> simp [limitRows, Option.elim, List.length_take]

theorem length_extend_none (a : Row) (hits : Table) :
    (extend a none hits).length = hits.length := by
  simp [extend]

theorem length_extend_some (a : Row) (w : Nat) (hits : Table) :
    (extend a (some w) hits).length = max 1 hits.length := by
  cases hits <;> simp [extend]

theorem right_join_lower_bound (f : Row → Row → Bool) (l : Table) :
    ∀ (r : Table),
      r.length ≤ (l.flatMap fun a => r.filter (f a)).length +
        (r.filter fun b => !(l.any fun a => f a b)).length
  | [] => by simp
  | b :: rs => by
    have ih := right_join_lower_bound f l rs
    have hsplit : (l.flatMap fun a => (b :: rs).filter (f a)).length =
        (l.filter fun a => f a b).length + (l.flatMap fun a => rs.filter (f a)).length := by
      clear ih
      induction l with
      | nil => simp
      | cons a as ihl =>
        rw [List.flatMap_cons, List.length_append, List.flatMap_cons, List.length_append, ihl]
        rw [List.filter_cons, List.filter_cons]
        cases hfab : f a b
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, List.length_cons]; omega
    rw [hsplit]
    simp only [List.filter_cons, List.length_cons]
    cases hany : l.any (fun a => f a b)
    · simp only [hany, Bool.not_false, ↓reduceIte, List.length_cons]
      omega
    · rcases List.any_eq_true.mp hany with ⟨a, ha, hfab⟩
      have hpos : 0 < (l.filter fun a => f a b).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨ha, hfab⟩)
      simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

theorem right_join_upper_bound (f : Row → Row → Bool) (l r : Table) :
    (l.flatMap fun a => r.filter (f a)).length +
      (r.filter fun b => !(l.any fun a => f a b)).length ≤
      max r.length (l.length * r.length) := by
  let matched := r.filter fun b => l.any fun a => f a b
  let unmatched := r.filter fun b => !(l.any fun a => f a b)
  have hsum : matched.length + unmatched.length = r.length := length_filter_add_not _ r
  have hleft : (l.flatMap fun a => r.filter (f a)).length ≤ l.length * matched.length := by
    apply length_flatMap_le_mul _ matched.length l
    intro a ha
    exact length_filter_le_of_imp (f a) (fun b => l.any fun a' => f a' b)
      (fun b hfab => List.any_eq_true.mpr ⟨a, ha, hfab⟩) r
  change (l.flatMap fun a => r.filter (f a)).length + unmatched.length ≤
      max r.length (l.length * r.length)
  cases hl : l.length with
  | zero =>
    rw [hl, Nat.zero_mul] at hleft
    have : unmatched.length ≤ r.length := by omega
    exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  | succ k =>
    have hmul : l.length * matched.length + unmatched.length ≤ l.length * r.length := by
      rw [← hsum, Nat.mul_add]
      have : unmatched.length ≤ (k + 1) * unmatched.length := by
        rw [Nat.succ_mul]; omega
      rw [hl]
      omega
    have hres : (l.flatMap fun a => r.filter (f a)).length + unmatched.length ≤
        l.length * r.length := Nat.le_trans (Nat.add_le_add_right hleft _) hmul
    rw [← hl]
    exact Nat.le_trans hres (Nat.le_max_right _ _)

theorem full_join_upper_bound (f : Row → Row → Bool) (v : Nat) (l r : Table) :
    (l.flatMap fun a => extend a (some v) (r.filter (f a))).length +
      (r.filter fun b => !(l.any fun a => f a b)).length ≤
      max (l.length + r.length) (l.length * r.length) := by
  let matched := r.filter fun b => l.any fun a => f a b
  let unmatched := r.filter fun b => !(l.any fun a => f a b)
  have hsum : matched.length + unmatched.length = r.length := length_filter_add_not _ r
  change (l.flatMap fun a => extend a (some v) (r.filter (f a))).length + unmatched.length ≤
      max (l.length + r.length) (l.length * r.length)
  cases hm : matched.length with
  | zero =>
    have hleft : (l.flatMap fun a => extend a (some v) (r.filter (f a))).length ≤ l.length := by
      have h := length_flatMap_le_mul (fun a => extend a (some v) (r.filter (f a))) 1 l (by
        intro a ha
        rw [length_extend_some]
        have hle := length_filter_le_of_imp (f a) (fun b => l.any fun a' => f a' b)
          (fun b hfab => List.any_eq_true.mpr ⟨a, ha, hfab⟩) r
        change (r.filter (f a)).length ≤ matched.length at hle
        omega)
      simpa using h
    have hu : unmatched.length ≤ r.length := by omega
    exact Nat.le_trans (Nat.add_le_add hleft hu) (Nat.le_max_left _ _)
  | succ m =>
    have hleft : (l.flatMap fun a => extend a (some v) (r.filter (f a))).length ≤
        l.length * matched.length := by
      apply length_flatMap_le_mul _ matched.length l
      intro a ha
      rw [length_extend_some]
      have hle := length_filter_le_of_imp (f a) (fun b => l.any fun a' => f a' b)
        (fun b hfab => List.any_eq_true.mpr ⟨a, ha, hfab⟩) r
      change (r.filter (f a)).length ≤ matched.length at hle
      omega
    cases hl : l.length with
    | zero =>
      rw [hl, Nat.zero_mul] at hleft
      have : unmatched.length ≤ l.length + r.length := by omega
      rw [← hl]
      exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
    | succ k =>
      have hmul : l.length * matched.length + unmatched.length ≤ l.length * r.length := by
        rw [← hsum, Nat.mul_add]
        have : unmatched.length ≤ (k + 1) * unmatched.length := by
          rw [Nat.succ_mul]; omega
        rw [hl]
        omega
      have hres : (l.flatMap fun a => extend a (some v) (r.filter (f a))).length + unmatched.length ≤
          l.length * r.length := Nat.le_trans (Nat.add_le_add_right hleft _) hmul
      rw [← hl]
      exact Nat.le_trans hres (Nat.le_max_right _ _)

end SummonDB.CardinalityLemmas
