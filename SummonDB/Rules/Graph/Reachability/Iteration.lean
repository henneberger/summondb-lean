import SummonDB.Metadata.Properties
import SummonDB.Rewrite.Expansion
import SummonDB.Rules.Expression.Simplify
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Substitution

namespace SummonDB.Rules.Graph.Reachability
open SummonDB.DAG

/-! ## `List.eraseDups` and `Nodup` Lemmas -/

private theorem mem_eraseDups_loop {α : Type} [BEq α] :
    ∀ (xs acc : List α) {x : α}, x ∈ List.eraseDups.loop xs acc → x ∈ xs ∨ x ∈ acc
  | [], acc, _, hx => .inr (List.mem_reverse.mp hx)
  | a :: xs, acc, x, hx => by
    simp only [List.eraseDups.loop] at hx
    split at hx
    · rcases mem_eraseDups_loop xs acc hx with h | h
      · exact .inl (List.mem_cons_of_mem a h)
      · exact .inr h
    · rcases mem_eraseDups_loop xs (a :: acc) hx with h | h
      · exact .inl (List.mem_cons_of_mem a h)
      · rcases List.mem_cons.mp h with rfl | h'
        · exact .inl (List.mem_cons_self ..)
        · exact .inr h'

theorem mem_of_mem_eraseDups {α : Type} [BEq α] {xs : List α} {x : α}
    (hx : x ∈ xs.eraseDups) : x ∈ xs := by
  rcases mem_eraseDups_loop xs [] hx with h | h
  · exact h
  · nomatch h

private theorem eraseDups_loop_right_absorbed {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (ys acc : List α), (∀ y ∈ ys, y ∈ acc) →
      List.eraseDups.loop ys acc = acc.reverse
  | [], _, _ => rfl
  | y :: ys, acc, h => by
    have hy : y ∈ acc := h y (List.mem_cons_self ..)
    have helem : acc.elem y = true := List.elem_eq_true_of_mem hy
    simp only [List.eraseDups.loop, helem]
    exact eraseDups_loop_right_absorbed ys acc (fun z hz => h z (List.mem_cons_of_mem y hz))

private theorem eraseDups_loop_append_absorbed {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs ys acc : List α), (∀ y ∈ ys, y ∈ xs ∨ y ∈ acc) →
      List.eraseDups.loop (xs ++ ys) acc = List.eraseDups.loop xs acc
  | [], ys, acc, h => by
    simp only [List.nil_append, List.eraseDups.loop]
    exact eraseDups_loop_right_absorbed ys acc fun y hy => by
      rcases h y hy with hmem | hmem
      · nomatch hmem
      · exact hmem
  | a :: xs, ys, acc, h => by
    simp only [List.cons_append, List.eraseDups.loop]
    cases helem : acc.elem a with
    | true =>
      have ha : a ∈ acc := List.mem_of_elem_eq_true helem
      exact eraseDups_loop_append_absorbed xs ys acc fun y hy => by
        rcases h y hy with hmem | hmem
        · rcases List.mem_cons.mp hmem with rfl | hxs
          · exact .inr ha
          · exact .inl hxs
        · exact .inr hmem
    | false =>
      exact eraseDups_loop_append_absorbed xs ys (a :: acc) fun y hy => by
        rcases h y hy with hmem | hmem
        · rcases List.mem_cons.mp hmem with rfl | hxs
          · exact .inr (List.mem_cons_self ..)
          · exact .inl hxs
        · exact .inr (List.mem_cons_of_mem a hmem)

theorem eraseDups_append_self {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    (xs ++ xs).eraseDups = xs.eraseDups :=
  eraseDups_loop_append_absorbed xs xs [] (fun _ hy => .inl hy)

private theorem eraseDups_loop_nodup_eq {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs acc : List α), xs.Nodup → (∀ x ∈ xs, x ∉ acc) →
      List.eraseDups.loop xs acc = acc.reverse ++ xs
  | [], acc, _, _ => by simp [List.eraseDups.loop]
  | a :: xs, acc, hnd, hdisj => by
    rcases List.nodup_cons.mp hnd with ⟨ha_xs, hxs⟩
    have ha_acc : a ∉ acc := hdisj a (List.mem_cons_self ..)
    have helem : acc.elem a = false := by
      cases h : acc.elem a with
      | false => rfl
      | true => exact absurd (List.mem_of_elem_eq_true h) ha_acc
    simp only [List.eraseDups.loop, helem]
    rw [eraseDups_loop_nodup_eq xs (a :: acc) hxs (fun x hx hmem => by
      rcases List.mem_cons.mp hmem with rfl | hacc
      · exact ha_xs hx
      · exact hdisj x (List.mem_cons_of_mem a hx) hacc)]
    simp

theorem eraseDups_eq_self_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) : xs.eraseDups = xs := by
  simpa [List.eraseDups] using
    eraseDups_loop_nodup_eq xs [] h (fun _ _ hmem => by nomatch hmem)

private theorem nodup_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs acc : List α), acc.Nodup → (List.eraseDups.loop xs acc).Nodup
  | [], acc, hacc => List.nodup_reverse.mpr hacc
  | a :: xs, acc, hacc => by
    simp only [List.eraseDups.loop]
    cases helem : acc.elem a with
    | true => exact nodup_eraseDups_loop xs acc hacc
    | false =>
      apply nodup_eraseDups_loop xs (a :: acc)
      refine List.nodup_cons.mpr ⟨?_, hacc⟩
      intro ha
      have : acc.elem a = true := List.elem_eq_true_of_mem ha
      rw [this] at helem
      cases helem

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDups_loop xs [] List.nodup_nil

theorem eraseDups_nil {α : Type} [BEq α] : ([] : List α).eraseDups = [] := rfl

theorem nodup_of_eraseDups_eq_self {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.eraseDups = xs) : xs.Nodup :=
  h ▸ nodup_eraseDups xs

/-! ## Core Relational Recursion Lemmas -/

theorem iterateRows_of_advance_init_nil (all : Bool) (limit : Nat) (seed : Table)
    (advance : Table → Table)
    (h : advance (if all then seed else seed.eraseDups) = []) :
    iterateRows all limit seed advance = if all then seed else seed.eraseDups := by
  unfold iterateRows
  set init := if all then seed else seed.eraseDups
  cases limit with
  | zero => rfl
  | succ n =>
    unfold iterateRows.go
    dsimp only
    by_cases hempty : init.isEmpty = true
    · simp [hempty]
    · simp only [hempty, ↓reduceIte]
      rw [h]
      have hfresh : (if all then ([] : Table) else [].eraseDups.filter (!init.contains ·)) = [] := by
        cases all <;> rfl
      simp only [hfresh, List.append_nil]
      cases n with
      | zero => rfl
      | succ k => rfl

theorem iteration_run_of_impossible_edges (spec : Iteration) (seed links : Table)
    (h : ∀ a ∈ seed, ∀ b ∈ links, test spec.condition (a ++ b) = false) :
    spec.run seed links = if spec.all then seed else seed.eraseDups := by
  apply iterateRows_of_advance_init_nil
  have hjoin : joinRows .inner spec.condition (if spec.all then seed else seed.eraseDups) links = [] := by
    simp only [joinRows, List.filter_eq_nil_iff, List.mem_flatMap, List.mem_map]
    rintro r ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ seed := by
      cases hall : spec.all <;> simp only [hall, ↓reduceIte, Bool.false_eq_true] at ha
      · exact mem_of_mem_eraseDups ha
      · exact ha
    simp [h a ha' b hb]
  simp [hjoin]

theorem iteration_run_empty_links (spec : Iteration) (seed : Table) :
    spec.run seed [] = if spec.all then seed else seed.eraseDups :=
  iteration_run_of_impossible_edges spec seed [] (fun _ _ _ hb => by nomatch hb)

theorem iteration_run_unsat_condition (spec : Iteration) (seed links : Table)
    (h : ∀ r, test spec.condition r = false) :
    spec.run seed links = if spec.all then seed else seed.eraseDups :=
  iteration_run_of_impossible_edges spec seed links (fun a _ b _ => h (a ++ b))

theorem iterateRows_nil_seed (all : Bool) (limit : Nat) (advance : Table → Table) :
    iterateRows all limit [] advance = [] := by
  unfold iterateRows
  have hinit : (if all then ([] : Table) else [].eraseDups) = [] := by cases all <;> rfl
  rw [hinit]
  cases limit with
  | zero => rfl
  | succ n => rfl

private theorem iterateRows_go_nodup (advance : Table → Table) :
    ∀ (n : Nat) (acc delta : Table), acc.Nodup →
      (iterateRows.go false advance acc delta n).Nodup
  | 0, _, _, hacc => hacc
  | n + 1, acc, delta, hacc => by
    unfold iterateRows.go
    dsimp only
    split
    · exact hacc
    · apply iterateRows_go_nodup advance n
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfresh_nd : ((advance delta).eraseDups.filter (!acc.contains ·)).Nodup :=
        (nodup_eraseDups _).filter _
      rw [List.nodup_append]
      refine ⟨hacc, hfresh_nd, ?_⟩
      intro x hx hy
      have hfilt := (List.mem_filter.mp hy).2
      have hcont : acc.contains x = true := List.contains_iff_mem.mpr hx
      simp [hcont] at hfilt
      exact hfilt hx

theorem iterateRows_false_nodup (limit : Nat) (seed : Table) (advance : Table → Table) :
    (iterateRows false limit seed advance).Nodup :=
  iterateRows_go_nodup advance limit seed.eraseDups seed.eraseDups (nodup_eraseDups seed)

end SummonDB.Rules.Graph.Reachability
