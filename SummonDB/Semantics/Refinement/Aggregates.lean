import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import SummonDB.Semantics.Refinement.Sets

namespace SummonDB

/-! ## 4. Aggregate BagEq and distinct-SetEq laws -/

private theorem foldl_comm_assoc_perm {α : Type} (f : α → α → α)
    (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (hcomm : ∀ a b, f a b = f b a)
    {l₁ l₂ : List α} (h : l₁.Perm l₂) (acc : α) :
    l₁.foldl f acc = l₂.foldl f acc := by
  induction h generalizing acc with
  | nil => rfl
  | cons x _ ih => exact ih (f acc x)
  | swap x y l =>
    simp only [List.foldl_cons, hassoc, hcomm y x]
  | trans _ _ ih₁ ih₂ => exact (ih₁ acc).trans (ih₂ acc)

private theorem foldl_min_perm {l₁ l₂ : List ℚ} (h : l₁.Perm l₂) (acc : ℚ) :
    l₁.foldl min acc = l₂.foldl min acc :=
  foldl_comm_assoc_perm min min_assoc min_comm h acc

private theorem foldl_max_perm {l₁ l₂ : List ℚ} (h : l₁.Perm l₂) (acc : ℚ) :
    l₁.foldl max acc = l₂.foldl max acc :=
  foldl_comm_assoc_perm max max_assoc max_comm h acc

private theorem opt_perm_eq {α : Type} (op : List α → Option α) (f : α → α → α)
    (hcons : ∀ x l, op (x :: l) = some (l.foldl f x))
    (hcomm : ∀ a b, f a b = f b a)
    (hfold : ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → ∀ acc, l₁.foldl f acc = l₂.foldl f acc)
    {l₁ l₂ : List α} (h : l₁.Perm l₂) : op l₁ = op l₂ := by
  induction h with
  | nil => rfl
  | cons x h' _ =>
    simp only [hcons]
    exact congrArg some (hfold h' x)
  | swap x y l =>
    simp only [hcons, List.foldl_cons, hcomm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem min?_perm_eq {l₁ l₂ : List ℚ} (h : l₁.Perm l₂) : l₁.min? = l₂.min? :=
  opt_perm_eq List.min? min (fun _ _ => List.min?_cons') min_comm foldl_min_perm h

private theorem max?_perm_eq {l₁ l₂ : List ℚ} (h : l₁.Perm l₂) : l₁.max? = l₂.max? :=
  opt_perm_eq List.max? max (fun _ _ => List.max?_cons') max_comm foldl_max_perm h

theorem numbers_perm (e : Expr) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    (numbers e t₁).Perm (numbers e t₂) :=
  BagEq.filterMap (fun r => (e.eval r).number?) h

theorem numbers_eq_map_filterMap (e : Expr) (t : Table) :
    numbers e t = (t.map e.eval).filterMap Cell.number? := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [numbers, List.filterMap_cons, List.map_cons]
    cases (e.eval r).number? <;> simp [← ih, numbers]

theorem present_length_eq_map_filter (e : Expr) (t : Table) :
    (present e t).length = ((t.map e.eval).filter (· != .null)).length := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [present, List.filter_cons, List.map_cons]
    cases (e.eval r != .null) <;> simp [← ih, present]

theorem Aggregate.eval_bag_congr (fn : Aggregate) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    fn.eval t₁ = fn.eval t₂ := by
  cases fn with
  | count =>
    simp [Aggregate.eval, SummonDB.count, h.length_eq]
  | countExpr e =>
    simp [Aggregate.eval, SummonDB.count, present, (BagEq.filter _ h).length_eq]
  | sum e =>
    have hp := numbers_perm e h
    simp [Aggregate.eval, hp.length_eq, hp.sum_eq]
  | avg e =>
    have hp := numbers_perm e h
    simp [Aggregate.eval, SummonDB.avg, hp.length_eq, hp.sum_eq]
  | min e =>
    exact min?_perm_eq (numbers_perm e h)
  | max e =>
    exact max?_perm_eq (numbers_perm e h)

private theorem nodup_append_singleton {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (hnot : a ∉ xs) : (xs ++ [a]).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    simp only [List.cons_append]
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hxs (fun h => hnot (List.mem_cons_of_mem x h))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact hnot (by simp)

private theorem distinctBy_foldl_mem_and_nodup {α : Type} [BEq α] [LawfulBEq α]
    (key : Row → α) (rows acc : Table) :
    (∀ x, x ∈ (rows.foldl (fun seen r => if seen.any (fun s => key r == key s) then seen else seen ++ [r]) acc).map key ↔
          x ∈ rows.map key ∨ x ∈ acc.map key) ∧
    ((acc.map key).Nodup →
      ((rows.foldl (fun seen r => if seen.any (fun s => key r == key s) then seen else seen ++ [r]) acc).map key).Nodup) := by
  induction rows generalizing acc with
  | nil =>
    exact ⟨fun x => by simp, fun h => h⟩
  | cons r rs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hany
      have hkr : key r ∈ acc.map key := by
        rw [List.any_eq_true] at hany
        rcases hany with ⟨s, hs, heq⟩
        have hkeq : key r = key s := by simpa using heq
        exact List.mem_map.mpr ⟨s, hs, hkeq.symm⟩
      rcases ih acc with ⟨hmem, hnd⟩
      refine ⟨fun x => ?_, hnd⟩
      rw [hmem x]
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
      have hkr_not : key r ∉ acc.map key := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨s, hs, hkeq⟩
        apply hnot
        rw [List.any_eq_true]
        exact ⟨s, hs, by simp [hkeq]⟩
      rcases ih (acc ++ [r]) with ⟨hmem, hnd⟩
      refine ⟨fun x => ?_, fun hacc => hnd ?_⟩
      · rw [hmem x]
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        tauto
      · rw [List.map_append, List.map_cons, List.map_nil]
        exact nodup_append_singleton hacc hkr_not

private theorem distinctBy_map_perm {α : Type} [BEq α] [LawfulBEq α]
    (key : Row → α) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    ((distinctBy (fun a b => key a == key b) t₁).map key).Perm
      ((distinctBy (fun a b => key a == key b) t₂).map key) := by
  unfold distinctBy
  rcases distinctBy_foldl_mem_and_nodup key t₁ [] with ⟨hm₁, hnd₁⟩
  rcases distinctBy_foldl_mem_and_nodup key t₂ [] with ⟨hm₂, hnd₂⟩
  apply (List.perm_ext_iff_of_nodup (hnd₁ List.nodup_nil) (hnd₂ List.nodup_nil)).mpr
  intro x
  rw [hm₁ x, hm₂ x]
  simp only [List.map_nil, List.not_mem_nil, or_false, List.mem_map]
  exact ⟨fun ⟨r, hr, hkr⟩ => ⟨r, (h r).mp hr, hkr⟩,
         fun ⟨r, hr, hkr⟩ => ⟨r, (h r).mpr hr, hkr⟩⟩

private theorem numbers_perm_of_map_eval_perm (e : Expr) {u₁ u₂ : Table}
    (hp : (u₁.map e.eval).Perm (u₂.map e.eval)) :
    (numbers e u₁).Perm (numbers e u₂) := by
  rw [numbers_eq_map_filterMap, numbers_eq_map_filterMap]
  exact List.Perm.filterMap Cell.number? hp

private theorem eval_of_map_eval_perm (fn : Aggregate) (e : Expr)
    (harg : fn.argument = some e) {u₁ u₂ : Table}
    (hp : (u₁.map e.eval).Perm (u₂.map e.eval)) :
    fn.eval u₁ = fn.eval u₂ := by
  cases fn with
  | count => simp [Aggregate.argument] at harg
  | countExpr e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    simp only [Aggregate.eval, SummonDB.count, present_length_eq_map_filter]
    exact congrArg (fun n : Nat => some (n : ℚ)) (List.Perm.filter (· != .null) hp).length_eq
  | sum e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    have hnum := numbers_perm_of_map_eval_perm e' hp
    simp [Aggregate.eval, hnum.length_eq, hnum.sum_eq]
  | avg e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    have hnum := numbers_perm_of_map_eval_perm e' hp
    simp [Aggregate.eval, SummonDB.avg, hnum.length_eq, hnum.sum_eq]
  | min e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    exact min?_perm_eq (numbers_perm_of_map_eval_perm e' hp)
  | max e' =>
    simp only [Aggregate.argument, Option.some.injEq] at harg
    subst harg
    exact max?_perm_eq (numbers_perm_of_map_eval_perm e' hp)

/-- Distinct aggregate calls depend only on the SET of input rows. -/
theorem AggCall.run_distinct_set_congr (call : AggCall) (hd : call.distinct = true)
    {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    call.run t₁ = call.run t₂ := by
  unfold AggCall.run
  simp only [hd, ↓reduceIte]
  have hrows : SetEq (orderRows call.order (t₁.filter (test call.filter)))
                     (orderRows call.order (t₂.filter (test call.filter))) := by
    have h1 := BagEq.toSetEq (orderRows_perm call.order (t₁.filter (test call.filter)))
    have h2 := BagEq.toSetEq (orderRows_perm call.order (t₂.filter (test call.filter)))
    exact h1.trans ((SetEq.filter (test call.filter) h).trans h2.symm)
  cases harg : call.fn.argument with
  | none =>
    have hp : BagEq (distinctBy (fun a b => a == b) (orderRows call.order (t₁.filter (test call.filter))))
                    (distinctBy (fun a b => a == b) (orderRows call.order (t₂.filter (test call.filter)))) := by
      have := distinctBy_map_perm (id : Row → Row) hrows
      simpa [List.map_id] using this
    rw [Aggregate.eval_bag_congr call.fn hp]
  | some e =>
    have hp := distinctBy_map_perm e.eval hrows
    rw [eval_of_map_eval_perm call.fn e harg hp]

/-- Every `AggCall.run` (filtered, ordered, distinct or not) is invariant under `BagEq`. -/
theorem AggCall.run_bag_congr (call : AggCall) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    call.run t₁ = call.run t₂ := by
  cases hd : call.distinct with
  | true => exact AggCall.run_distinct_set_congr call hd h.toSetEq
  | false =>
    unfold AggCall.run
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hrows : BagEq (orderRows call.order (t₁.filter (test call.filter)))
                       (orderRows call.order (t₂.filter (test call.filter))) :=
      (orderRows_perm _ _).trans ((BagEq.filter _ h).trans (orderRows_perm _ _).symm)
    rw [Aggregate.eval_bag_congr call.fn hrows]

private theorem perm_flatMap_right {α β : Type} (xs : List α) {f g : α → List β}
    (hfg : ∀ a ∈ xs, (f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append (hfg x (by simp)) (ih fun a ha => hfg a (by simp [ha]))

/-- `Grouping.run` (including grouping sets and empty global aggregates) preserves `BagEq`. -/
theorem Grouping.run_bag_congr (spec : Grouping) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (spec.run t₁) (spec.run t₂) := by
  unfold Grouping.run
  dsimp only
  apply perm_flatMap_right
  intro indices _
  let key : Row → Row := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
    if indices.contains i then x else Cell.null
  have hgroups : BagEq
      (if indices.isEmpty then [List.replicate spec.keys.length Cell.null] else (t₁.map key).eraseDups)
      (if indices.isEmpty then [List.replicate spec.keys.length Cell.null] else (t₂.map key).eraseDups) := by
    split
    · exact BagEq.refl _
    · exact (BagEq.map key h).eraseDups
  have hcalls : ∀ k,
      spec.calls.map (fun a => a.run (t₁.filter fun r => key r == k)) =
      spec.calls.map (fun a => a.run (t₂.filter fun r => key r == k)) := by
    intro k
    apply List.map_congr_left
    intro a _
    exact AggCall.run_bag_congr a (BagEq.filter _ h)
  have hfn :
      (fun k => k ++ spec.calls.map (fun a => a.run (t₁.filter fun r => key r == k))) =
      (fun k => k ++ spec.calls.map (fun a => a.run (t₂.filter fun r => key r == k))) := by
    funext k
    rw [hcalls k]
  rw [hfn]
  exact BagEq.map _ hgroups

end SummonDB
