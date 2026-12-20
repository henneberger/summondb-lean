import SummonDB.Semantics.Observation
import Batteries.Data.List.Pairwise
import SummonDB.Metadata.Properties
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Substitution

namespace SummonDB.DAG

/-! ## `List.eraseDups` and `Nodup` Lemmas -/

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

theorem eraseDups_nil {α : Type} [BEq α] : ([] : List α).eraseDups = [] := rfl

theorem nodup_of_eraseDups_eq_self {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.eraseDups = xs) : xs.Nodup :=
  h ▸ SetEq.nodup_eraseDups xs

/-! ## Core Relational Recursion Lemmas -/

theorem iterateRows_of_advance_init_nil (all : Bool) (limit : Nat) (seed : Table)
    (advance : Table → Table)
    (h : advance (if all then seed else seed.eraseDups) = []) :
    iterateRows all limit seed advance = if all then seed else seed.eraseDups := by
  unfold iterateRows
  cases limit with
  | zero => rfl
  | succ n =>
    unfold iterateRows.go
    dsimp only
    by_cases hempty : (if all = true then seed else seed.eraseDups).isEmpty = true
    · simp [hempty]
    · simp only [hempty, ↓reduceIte]
      rw [h]
      have hfresh : (if all then ([] : Table) else [].eraseDups.filter (!(if all then seed else seed.eraseDups).contains ·)) = [] := by
        cases all <;> rfl
      rw [hfresh, List.append_nil]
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
      · exact SetEq.mem_eraseDups.mp ha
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
        (SetEq.nodup_eraseDups _).filter _
      rw [List.Nodup, List.pairwise_append]
      refine ⟨hacc, hfresh_nd, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have hfilt := (List.mem_filter.mp hy).2
      have hcont : acc.contains x = true := List.contains_iff_mem.mpr hx
      simp [hcont] at hfilt
      exact hfilt hx

theorem iterateRows_false_nodup (limit : Nat) (seed : Table) (advance : Table → Table) :
    (iterateRows false limit seed advance).Nodup :=
  iterateRows_go_nodup advance limit seed.eraseDups seed.eraseDups (SetEq.nodup_eraseDups seed)

theorem matchBag_mem_left (keep : Bool) :
    ∀ (xs ys : Table) {z : Row}, z ∈ matchBag keep xs ys → z ∈ xs
  | [], _, _, hz => by nomatch hz
  | x :: xs, ys, z, hz => by
    simp only [matchBag] at hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (matchBag_mem_left keep xs (ys.erase x) hz')
    · exact List.mem_cons_of_mem x (matchBag_mem_left keep xs (ys.erase x) hz)

theorem matchBag_nodup_of_nodup (keep : Bool) :
    ∀ (xs ys : Table), xs.Nodup → (matchBag keep xs ys).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, ys, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    simp only [matchBag]
    split
    · refine List.nodup_cons.mpr ⟨?_, matchBag_nodup_of_nodup keep xs (ys.erase x) hxs⟩
      intro hmem
      exact hx (matchBag_mem_left keep xs (ys.erase x) hmem)
    · exact matchBag_nodup_of_nodup keep xs (ys.erase x) hxs

end SummonDB.DAG
