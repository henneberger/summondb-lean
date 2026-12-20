import SummonDB.Metadata.Iteration
import SummonDB.Metadata.Width

namespace SummonDB.Rules.Recursion
open SummonDB.DAG

/-!
# Reusable Relational Recursion and `eraseDups` Laws

Provides general exact-order algebraic laws for `List.eraseDups`, `iterateRows`, and
`Iteration.run`. These laws justify:
- `rec.unroll` (1-step unrolling for both ALL and DISTINCT)
- `rec.pred-pushdown` (pushing step-invariant predicates across the fixed-point boundary)
- `rec.distinct` / `rec.semi-naive` / `rec.empty-seed`
- `merge.setop-flatten` (`eraseDups` absorption on union operands)
- Reusable seed and iteration facts for Owner 14 (graph reachability).
-/

/-! ## Exact-Order `List.eraseDups` Algebra -/

private theorem elem_filter_of_true {α : Type} [BEq α] [LawfulBEq α]
    (P : α → Bool) (acc : List α) {a : α} (hp : P a = true) :
    (acc.filter P).elem a = acc.elem a := by
  apply Bool.eq_iff_iff.mpr
  simp [List.elem_iff, List.mem_filter, hp]

theorem eraseDups_loop_filter {α : Type} [BEq α] [LawfulBEq α]
    (P : α → Bool) : ∀ (xs acc : List α),
      (List.eraseDups.loop xs acc).filter P =
        List.eraseDups.loop (xs.filter P) (acc.filter P)
  | [], acc => by
    simp [List.eraseDups.loop, List.filter_reverse]
  | a :: as, acc => by
    simp only [List.eraseDups.loop, List.filter_cons]
    cases hp : P a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases acc.elem a with
      | true => exact eraseDups_loop_filter P as acc
      | false =>
        rw [eraseDups_loop_filter P as (a :: acc)]
        simp [List.filter_cons, hp]
    | true =>
      simp only [↓reduceIte, List.eraseDups.loop]
      rw [← elem_filter_of_true P acc hp]
      cases hmem : (acc.filter P).elem a with
      | true => exact eraseDups_loop_filter P as acc
      | false =>
        rw [eraseDups_loop_filter P as (a :: acc)]
        simp [List.filter_cons, hp]

theorem eraseDups_filter {α : Type} [BEq α] [LawfulBEq α]
    (P : α → Bool) (xs : List α) :
    xs.eraseDups.filter P = (xs.filter P).eraseDups :=
  eraseDups_loop_filter P xs []

private theorem eraseDups_loop_append {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs ys acc : List α),
      List.eraseDups.loop (xs ++ ys) acc =
        List.eraseDups.loop ys (List.eraseDups.loop xs acc).reverse
  | [], _, _ => by simp [List.eraseDups.loop]
  | a :: as, ys, acc => by
    simp only [List.cons_append, List.eraseDups.loop]
    cases acc.elem a <;> exact eraseDups_loop_append as ys _

private theorem eraseDups_loop_split_acc {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs acc seen : List α), (∀ x ∈ seen, x ∉ acc) →
      List.eraseDups.loop xs (seen ++ acc) =
        acc.reverse ++ List.eraseDups.loop (xs.filter fun x => !acc.contains x) seen
  | [], acc, seen, _ => by
    simp [List.eraseDups.loop, List.reverse_append]
  | a :: as, acc, seen, hdisj => by
    simp only [List.eraseDups.loop, List.filter_cons]
    by_cases ha : a ∈ acc
    · have hcont : acc.contains a = true := List.contains_iff_mem.mpr ha
      have helem : (seen ++ acc).elem a = true :=
        List.elem_eq_true_of_mem (List.mem_append_right seen ha)
      simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte, helem]
      exact eraseDups_loop_split_acc as acc seen hdisj
    · have hcont : acc.contains a = false := by
        cases hc : acc.contains a with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) ha
      have helem : (seen ++ acc).elem a = seen.elem a := by
        apply Bool.eq_iff_iff.mpr
        simp [List.elem_iff, ha]
      simp only [hcont, Bool.not_false, ↓reduceIte, helem, List.eraseDups.loop]
      cases seen.elem a with
      | true => exact eraseDups_loop_split_acc as acc seen hdisj
      | false =>
        have hdisj' : ∀ x ∈ a :: seen, x ∉ acc := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hs
          · exact ha
          · exact hdisj x hs
        exact eraseDups_loop_split_acc as acc (a :: seen) hdisj'

theorem eraseDups_loop_eq {α : Type} [BEq α] [LawfulBEq α] (xs acc : List α) :
    List.eraseDups.loop xs acc =
      acc.reverse ++ (xs.filter fun x => !acc.contains x).eraseDups := by
  simpa [List.eraseDups] using eraseDups_loop_split_acc xs acc [] (fun _ h => by nomatch h)

theorem eraseDups_append {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α) :
    (xs ++ ys).eraseDups = xs.eraseDups ++ ys.eraseDups.filter (fun y => !xs.contains y) := by
  unfold List.eraseDups
  rw [eraseDups_loop_append, eraseDups_loop_eq, List.reverse_reverse, ← eraseDups_filter]
  congr 1
  apply List.filter_congr
  intro y _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem, SetEq.mem_eraseDups]
  exact SetEq.mem_eraseDups

theorem eraseDups_idempotent {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.eraseDups = xs.eraseDups :=
  eraseDups_eq_self_of_nodup (SetEq.nodup_eraseDups xs)

theorem eraseDups_append_left {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α) :
    (xs.eraseDups ++ ys).eraseDups = (xs ++ ys).eraseDups := by
  rw [eraseDups_append, eraseDups_append, eraseDups_idempotent]
  congr 1
  apply List.filter_congr
  intro y _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem, SetEq.mem_eraseDups]

theorem eraseDups_append_right {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α) :
    (xs ++ ys.eraseDups).eraseDups = (xs ++ ys).eraseDups := by
  rw [eraseDups_append, eraseDups_append, eraseDups_idempotent]

theorem eraseDups_append_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) (ys : List α) :
    (xs ++ ys).eraseDups = xs ++ ys.eraseDups.filter (fun y => !xs.contains y) := by
  rw [eraseDups_append, eraseDups_eq_self_of_nodup h]

private theorem eraseDups_flatMap_loop {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → List β) :
    ∀ (xs acc : List α),
      ((List.eraseDups.loop xs acc).flatMap f).eraseDups =
        ((acc.reverse ++ xs).flatMap f).eraseDups
  | [], acc => by simp [List.eraseDups.loop]
  | a :: as, acc => by
    simp only [List.eraseDups.loop]
    cases helem : acc.elem a with
    | true =>
      have ha : a ∈ acc := List.mem_of_elem_eq_true helem
      rw [eraseDups_flatMap_loop f as acc]
      simp only [List.flatMap_append, List.flatMap_cons]
      rw [eraseDups_append, eraseDups_append]
      congr 1
      have hsub : ∀ y ∈ f a, (acc.reverse.flatMap f).contains y = true := by
        intro y hy
        rw [List.contains_iff_mem, List.mem_flatMap]
        exact ⟨a, List.mem_reverse.mpr ha, hy⟩
      have hfilt_nil : (f a).eraseDups.filter (fun y => !(acc.reverse.flatMap f).contains y) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have h1 := hsub y (SetEq.mem_eraseDups.mp hy)
        rw [h1]; simp
      rw [eraseDups_append, List.filter_append, hfilt_nil, List.nil_append]
      rw [List.filter_filter]
      apply List.filter_congr
      intro y _
      cases hc : (acc.reverse.flatMap f).contains y with
      | true => simp
      | false =>
        simp only [Bool.not_false, Bool.and_true]
        cases hf : (f a).contains y with
        | false => rfl
        | true =>
          have h1 := hsub y (List.contains_iff_mem.mp hf)
          rw [hc] at h1; cases h1
    | false =>
      rw [eraseDups_flatMap_loop f as (a :: acc)]
      simp [List.reverse_cons, List.append_assoc]

theorem eraseDups_flatMap_eraseDups {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → List β) (xs : List α) :
    (xs.eraseDups.flatMap f).eraseDups = (xs.flatMap f).eraseDups := by
  simpa [List.eraseDups] using eraseDups_flatMap_loop f xs []

/-! ## Generic `iterateRows` Laws -/

theorem iterateRows_go_nil_delta (all : Bool) (advance : Table → Table)
    (acc : Table) : ∀ (n : Nat), iterateRows.go all advance acc [] n = acc
  | 0 => rfl
  | _ + 1 => rfl

theorem iterateRows_one_all (seed : Table) (advance : Table → Table)
    (hnil : advance [] = []) :
    iterateRows true 1 seed advance = seed ++ advance seed := by
  unfold iterateRows
  cases seed with
  | nil => simp [iterateRows.go, hnil]
  | cons a as => rfl

theorem iterateRows_one_distinct (seed : Table) (f : Row → Table) :
    iterateRows false 1 seed (·.flatMap f) = (seed ++ seed.flatMap f).eraseDups := by
  unfold iterateRows
  cases hinit : seed.eraseDups with
  | nil =>
    have hseed : seed = [] := by
      cases seed with
      | nil => rfl
      | cons a as =>
        have hmem : a ∈ ([] : Table) := hinit ▸ SetEq.mem_eraseDups.mpr (List.mem_cons_self ..)
        nomatch hmem
    subst hseed
    rfl
  | cons a as =>
    simp only [Bool.false_eq_true, ↓reduceIte, iterateRows.go, List.isEmpty_cons]
    have hnd : (a :: as).Nodup := hinit ▸ SetEq.nodup_eraseDups seed
    rw [← eraseDups_append_of_nodup hnd, ← hinit]
    rw [← eraseDups_append_right, eraseDups_flatMap_eraseDups, eraseDups_append_right,
      eraseDups_append_left]

private theorem iterateRows_go_filter_invariant_typed (all : Bool) (advance : Table → Table)
    (P : Row → Bool) (Inv : Row → Prop)
    (hnil : advance [] = [])
    (hpres : ∀ t, (∀ r ∈ t, Inv r) → ∀ r ∈ advance t, Inv r)
    (hcomm : ∀ t, (∀ r ∈ t, Inv r) → advance (t.filter P) = (advance t).filter P) :
    ∀ (n : Nat) (acc delta : Table),
      (∀ r ∈ delta, Inv r) →
      (iterateRows.go all advance acc delta n).filter P =
        iterateRows.go all advance (acc.filter P) (delta.filter P) n
  | 0, _, _, _ => rfl
  | n + 1, acc, delta, hinv => by
    unfold iterateRows.go
    dsimp only
    by_cases hd : delta.isEmpty = true
    · have hdnil : delta = [] := List.isEmpty_iff.mp hd
      subst hdnil
      simp
    · have hdf : delta.isEmpty = false := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      have hfresh_inv : ∀ r ∈ (if all then advance delta
          else (advance delta).eraseDups.filter (!acc.contains ·)), Inv r := by
        intro r hr
        cases all with
        | true => exact hpres delta hinv r hr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hr
          exact hpres delta hinv r (SetEq.mem_eraseDups.mp hr.1)
      by_cases hdp : (delta.filter P).isEmpty = true
      · have hdpnil : delta.filter P = [] := List.isEmpty_iff.mp hdp
        have hadv_nil : (advance delta).filter P = [] := by
          rw [← hcomm delta hinv, hdpnil, hnil]
        have hfresh_nil : (if all then advance delta
            else (advance delta).eraseDups.filter (!acc.contains ·)).filter P = [] := by
          cases all with
          | true => simpa using hadv_nil
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.filter_filter]
            apply List.filter_eq_nil_iff.mpr
            intro x hx
            have hpx : P x = false := by
              have hmem := SetEq.mem_eraseDups.mp hx
              cases h : P x with
              | false => rfl
              | true =>
                have : x ∈ (advance delta).filter P := List.mem_filter.mpr ⟨hmem, h⟩
                rw [hadv_nil] at this
                nomatch this
            simp [hpx]
        rw [iterateRows_go_filter_invariant_typed all advance P Inv hnil hpres hcomm n _ _ hfresh_inv,
          List.filter_append, hfresh_nil, List.append_nil, iterateRows_go_nil_delta, hdp]
        rfl
      · have hdpf : (delta.filter P).isEmpty = false := Bool.eq_false_iff.mpr hdp
        simp only [hdpf, Bool.false_eq_true, ↓reduceIte]
        rw [iterateRows_go_filter_invariant_typed all advance P Inv hnil hpres hcomm n _ _ hfresh_inv,
          List.filter_append]
        have hfresh : (if all then advance delta
            else (advance delta).eraseDups.filter (!acc.contains ·)).filter P =
            (if all then advance (delta.filter P)
             else (advance (delta.filter P)).eraseDups.filter (!(acc.filter P).contains ·)) := by
          cases all with
          | true => exact (hcomm delta hinv).symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hcomm delta hinv, ← eraseDups_filter, List.filter_filter, List.filter_filter]
            apply List.filter_congr
            intro x _
            cases hpx : P x with
            | false => simp
            | true =>
              simp only [Bool.and_true, Bool.true_and]
              congr 1
              apply Bool.eq_iff_iff.mpr
              simp [List.contains_iff_mem, List.mem_filter, hpx]
        rw [hfresh]

theorem iterateRows_filter_invariant (all : Bool) (limit : Nat) (seed : Table)
    (advance : Table → Table) (P : Row → Bool)
    (hnil : advance [] = [])
    (hcomm : ∀ t, advance (t.filter P) = (advance t).filter P) :
    (iterateRows all limit seed advance).filter P =
      iterateRows all limit (seed.filter P) advance := by
  unfold iterateRows
  rw [iterateRows_go_filter_invariant_typed all advance P (fun _ => True)
    hnil (fun _ _ _ _ => trivial) (fun t _ => hcomm t) limit _ _ (fun _ _ => trivial)]
  cases all with
  | true => rfl
  | false => simp [eraseDups_filter]

theorem iterateRows_go_monotone_subset (all : Bool) (advance : Table → Table) :
    ∀ (n : Nat) (acc delta : Table) {r : Row},
      r ∈ acc → r ∈ iterateRows.go all advance acc delta n
  | 0, _, _, _, hr => hr
  | n + 1, acc, delta, r, hr => by
    unfold iterateRows.go
    dsimp only
    split
    · exact hr
    · exact iterateRows_go_monotone_subset all advance n _ _ (List.mem_append_left _ hr)

theorem iterateRows_monotone_subset (all : Bool) (limit : Nat) (seed : Table)
    (advance : Table → Table) {r : Row} (hr : r ∈ seed) :
    r ∈ iterateRows all limit seed advance := by
  unfold iterateRows
  apply iterateRows_go_monotone_subset
  cases all with
  | true => exact hr
  | false => exact SetEq.mem_eraseDups.mpr hr

theorem Iteration.run_distinct_idempotent (spec : Iteration) (h : spec.all = false)
    (seed links : Table) :
    (spec.run seed links).eraseDups = spec.run seed links := by
  unfold Iteration.run
  rw [h]
  exact eraseDups_eq_self_of_nodup (iterateRows_false_nodup spec.limit seed _)

/-! ## `Iteration.run` 1-Step Unrolling -/

private theorem iteration_advance_as_flatMap (spec : Iteration) (links : Table) (delta : Table) :
    (joinRows .inner spec.condition delta links).map (SummonDB.project spec.project) =
      delta.flatMap fun a =>
        ((links.map (a ++ ·)).filter (test spec.condition)).map (SummonDB.project spec.project) := by
  simp only [joinRows]
  induction delta with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, ih]

theorem Iteration.run_one_all (spec : Iteration) (hall : spec.all = true) (hlim : spec.limit = 1)
    (seed links : Table) :
    spec.run seed links =
      seed ++ (joinRows .inner spec.condition seed links).map (SummonDB.project spec.project) := by
  unfold Iteration.run
  rw [hall, hlim]
  exact iterateRows_one_all seed _ (by simp [joinRows])

theorem Iteration.run_one_distinct (spec : Iteration) (hall : spec.all = false) (hlim : spec.limit = 1)
    (seed links : Table) :
    spec.run seed links =
      (seed ++ (joinRows .inner spec.condition seed links).map (SummonDB.project spec.project)).eraseDups := by
  unfold Iteration.run
  rw [hall, hlim]
  have hfn : (fun delta => (joinRows .inner spec.condition delta links).map (SummonDB.project spec.project)) =
      (·.flatMap fun a => ((links.map (a ++ ·)).filter (test spec.condition)).map (SummonDB.project spec.project)) :=
    funext (iteration_advance_as_flatMap spec links)
  rw [hfn, iterateRows_one_distinct, ← iteration_advance_as_flatMap]

theorem Iteration.run_one (spec : Iteration) (hlim : spec.limit = 1) (seed links : Table) :
    spec.run seed links =
      setRows spec.all (seed ++ (joinRows .inner spec.condition seed links).map (SummonDB.project spec.project)) := by
  cases hall : spec.all with
  | true => exact Iteration.run_one_all spec hall hlim seed links
  | false => exact Iteration.run_one_distinct spec hall hlim seed links

/-! ## Step-Invariant Predicate Pushdown Across Fixed-Point Boundary -/

/-- True when every column referenced by `e` is `< width` and preserved identically
    by `proj` (i.e., `proj[c]? = some (.col c)`). -/
def exprStepInvariant (width : Nat) (proj : List Expr) : Expr → Bool
  | .col c => decide (c < width) && (proj[c]? == some (.col c))
  | .lit _ => true
  | .abs a => exprStepInvariant width proj a
  | .add a b | .mul a b | .call _ a b => exprStepInvariant width proj a && exprStepInvariant width proj b

/-- True when every column referenced by `p` is `< width` and preserved identically
    by `proj`. Such predicates evaluate identically before and after every recursive hop. -/
def predStepInvariant (width : Nat) (proj : List Expr) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull e => exprStepInvariant width proj e
  | .neg p => predStepInvariant width proj p
  | .and p q | .or p q => predStepInvariant width proj p && predStepInvariant width proj q
  | .eq a b | .notDistinct a b | .gt a b =>
    exprStepInvariant width proj a && exprStepInvariant width proj b

private theorem expr_eval_stepInvariant {width : Nat} {proj : List Expr} {e : Expr}
    (he : exprStepInvariant width proj e = true) {a b : Row} (ha : a.length = width) :
    e.eval (SummonDB.project proj (a ++ b)) = e.eval a := by
  induction e with
  | col c =>
    simp only [exprStepInvariant, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    have hlt : c < a.length := ha ▸ he.1
    simp [Expr.eval, Row.atCol, SummonDB.project, List.getElem?_map, he.2,
      List.getElem?_append_left hlt]
  | lit _ => rfl
  | abs x ih =>
    simp only [exprStepInvariant] at he
    simp [Expr.eval, ih he]
  | add x y ihx ihy =>
    simp only [exprStepInvariant, Bool.and_eq_true] at he
    simp [Expr.eval, ihx he.1, ihy he.2]
  | call builtin x y ihx ihy =>
    simp only [exprStepInvariant, Bool.and_eq_true] at he
    simp [Expr.eval, ihx he.1, ihy he.2]
  | mul x y ihx ihy =>
    simp only [exprStepInvariant, Bool.and_eq_true] at he
    simp [Expr.eval, ihx he.1, ihy he.2]

theorem pred_eval_stepInvariant {width : Nat} {proj : List Expr} {p : Pred}
    (hp : predStepInvariant width proj p = true) {a b : Row} (ha : a.length = width) :
    p.eval (SummonDB.project proj (a ++ b)) = p.eval a := by
  induction p with
  | const _ | unknown => rfl
  | isNull e =>
    simp only [predStepInvariant] at hp
    simp [Pred.eval, expr_eval_stepInvariant hp ha]
  | neg q ih =>
    simp only [predStepInvariant] at hp
    simp [Pred.eval, ih hp]
  | and q r ihq ihr =>
    simp only [predStepInvariant, Bool.and_eq_true] at hp
    simp [Pred.eval, ihq hp.1, ihr hp.2]
  | or q r ihq ihr =>
    simp only [predStepInvariant, Bool.and_eq_true] at hp
    simp [Pred.eval, ihq hp.1, ihr hp.2]
  | eq x y | notDistinct x y | gt x y =>
    simp only [predStepInvariant, Bool.and_eq_true] at hp
    simp [Pred.eval, expr_eval_stepInvariant hp.1 ha, expr_eval_stepInvariant hp.2 ha]

theorem pred_test_stepInvariant {width : Nat} {proj : List Expr} {p : Pred}
    (hp : predStepInvariant width proj p = true) {a b : Row} (ha : a.length = width) :
    test p (SummonDB.project proj (a ++ b)) = test p a := by
  simp [test, pred_eval_stepInvariant hp ha]

/-- An invariant observation may depend on an external binding relation. -/
theorem Iteration.run_filter_stable (spec : Iteration) (P : Row → Bool) (w : Nat)
    (hlen : spec.project.length = w)
    (hinv : ∀ a b : Row, a.length = w → P (SummonDB.project spec.project (a ++ b)) = P a)
    (seed links : Table) (hseed : ∀ r ∈ seed, r.length = w) :
    (spec.run seed links).filter P = spec.run (seed.filter P) links := by
  unfold Iteration.run iterateRows
  have hcomm : ∀ t, (∀ r ∈ t, r.length = w) →
      (joinRows .inner spec.condition (t.filter P) links).map (SummonDB.project spec.project) =
        ((joinRows .inner spec.condition t links).map (SummonDB.project spec.project)).filter P := by
    intro t ht
    rw [iteration_advance_as_flatMap, iteration_advance_as_flatMap]
    induction t with
    | nil => rfl
    | cons a as ih =>
      have ha : a.length = w := ht a (List.mem_cons_self ..)
      have has : ∀ r ∈ as, r.length = w := fun r hr => ht r (List.mem_cons_of_mem a hr)
      simp only [List.filter_cons, List.flatMap_cons, List.filter_append, ← ih has]
      have hmap_filt : ∀ (ys : Table),
          (∀ y ∈ ys, ∃ b, y = a ++ b) →
          (ys.map (SummonDB.project spec.project)).filter P =
            if P a then ys.map (SummonDB.project spec.project) else [] := by
        intro ys hys
        induction ys with
        | nil => cases P a <;> rfl
        | cons y ys' ihy =>
          rcases hys y (List.mem_cons_self ..) with ⟨b, rfl⟩
          have hpa := hinv a b ha
          simp only [List.map_cons, List.filter_cons, hpa, ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz))]
          cases P a <;> rfl
      have hys : ∀ y ∈ (links.map (a ++ ·)).filter (test spec.condition), ∃ b, y = a ++ b := by
        intro y hy
        rcases List.mem_map.mp (List.mem_filter.mp hy).1 with ⟨b, _, rfl⟩
        exact ⟨b, rfl⟩
      rw [hmap_filt _ hys]
      cases hpa : P a <;> simp
  have hpres : ∀ t, (∀ r ∈ t, r.length = w) →
      ∀ r ∈ (joinRows .inner spec.condition t links).map (SummonDB.project spec.project), r.length = w := by
    intro t _ r hr
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    simp [SummonDB.project, hlen]
  have hinit_w : ∀ r ∈ (if spec.all then seed else seed.eraseDups), r.length = w := by
    intro r hr
    cases hall : spec.all with
    | true => simp [hall] at hr; exact hseed r hr
    | false => simp [hall] at hr; exact hseed r (SetEq.mem_eraseDups.mp hr)
  rw [iterateRows_go_filter_invariant_typed spec.all _ P (fun r => r.length = w)
    (by simp [joinRows]) hpres hcomm spec.limit _ _ hinit_w]
  cases spec.all with
  | true => rfl
  | false => simp [eraseDups_filter]

/-- **Fixed-Point Predicate Pushdown Theorem (`rec.pred-pushdown`)**:
    When every row in `seed` has width `w`, `spec.project.length = w`, and `p` only references
    columns `< w` preserved identically by `spec.project`, filtering the output of
    `spec.run seed links` by `p` is **exact-order equal** to running `spec.run` from
    `seed.filter (test p)`. Holds for both `all = true` and `all = false`. -/
theorem Iteration.run_filter_invariant (spec : Iteration) (p : Pred) (w : Nat)
    (hlen : spec.project.length = w)
    (hinv : predStepInvariant w spec.project p = true)
    (seed links : Table) (hseed : ∀ r ∈ seed, r.length = w) :
    (spec.run seed links).filter (test p) = spec.run (seed.filter (test p)) links := by
  exact Iteration.run_filter_stable spec (test p) w hlen
    (fun _ _ ha => pred_test_stepInvariant hinv ha) seed links hseed

end SummonDB.Rules.Recursion
