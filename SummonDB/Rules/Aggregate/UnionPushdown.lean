import SummonDB.Rewrite.Expansion
import SummonDB.Rules.Aggregate.Partial
import SummonDB.Semantics.Refinement.Aggregates

namespace SummonDB

/-- Whether an `AggCall` can be decomposed into partial branch aggregates followed by a
final rollup aggregate using existing `DAG.Node.aggregate` operators.
(`AVG` requires sum + non-null count division, which is modeled in `AggState` but has no
division operator in `Expr`.) -/
def AggCall.decomposable (c : AggCall) : Bool :=
  match c.fn with
  | .count | .countExpr _ | .sum _ => !c.distinct
  | .min _ | .max _ => true
  | .avg _ => false

/-- The final rollup `AggCall` reading the partial aggregate result at column `col`. -/
def AggCall.finalRollup (c : AggCall) (col : Nat) : AggCall :=
  match c.fn with
  | .count | .countExpr _ | .sum _ => { fn := .sum (.col col) }
  | .min _ => { fn := .min (.col col) }
  | .max _ => { fn := .max (.col col) }
  | .avg _ => { fn := .avg (.col col) }

/-- Final `Grouping` specification that rolls up partial branch aggregates. -/
def Grouping.finalRollup (spec : Grouping) : Grouping where
  keys := (List.range spec.keys.length).map Expr.col
  sets := none
  calls := spec.calls.zipIdx.map fun (c, idx) => c.finalRollup (spec.keys.length + idx)

/-- Whether a `Grouping` is eligible for pushdown into both branches of `UNION ALL`. -/
def Grouping.pushableThroughUnionAll (spec : Grouping) : Bool :=
  spec.sets.isNone && spec.calls.all AggCall.decomposable

/-! ## Helper lemmas for `AggCall` order/distinct invariance -/

private theorem min?_set_eq {xs ys : List ℚ} (h : ∀ q, q ∈ xs ↔ q ∈ ys) :
    xs.min? = ys.min? := by
  have hmem_le : ∀ (l : List ℚ) (m : ℚ), l.min? = some m → m ∈ l ∧ ∀ x ∈ l, m ≤ x := by
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons a l ih =>
      intro m hm
      cases l with
      | nil =>
        simp only [List.min?_cons', List.foldl_nil, Option.some.injEq] at hm
        subst hm
        exact ⟨by simp, fun x hx => by simp at hx; subst hx; exact le_rfl⟩
      | cons b l' =>
        have hcons : (a :: b :: l').min? = some (min a (l'.foldl min b)) := by
          simp only [List.min?_cons', List.foldl_cons]
          have hfold : ∀ (ts : List ℚ) (u v : ℚ), ts.foldl min (min u v) = min u (ts.foldl min v) := by
            intro ts
            induction ts with
            | nil => intros; rfl
            | cons t ts ih' => intro u v; simp only [List.foldl_cons, min_assoc, ih']
          rw [hfold]
        rw [hcons, Option.some.injEq] at hm
        obtain ⟨hbm, hble⟩ := ih (l'.foldl min b) (by rw [List.min?_cons'])
        subst hm
        refine ⟨?_, ?_⟩
        · by_cases hab : a ≤ l'.foldl min b
          · rw [min_eq_left hab]; exact List.mem_cons_self
          · rw [min_eq_right (le_of_not_ge hab)]; exact List.mem_cons_of_mem a hbm
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hble x hx')
  cases hxs : xs.min? with
  | none =>
    have hnil : xs = [] := List.min?_eq_none_iff.mp hxs
    subst hnil
    cases hys : ys with
    | nil => rfl
    | cons y ys' =>
      subst hys
      have : y ∈ ([] : List ℚ) := (h y).mpr List.mem_cons_self
      cases this
  | some mx =>
    cases hys : ys.min? with
    | none =>
      have hnil : ys = [] := List.min?_eq_none_iff.mp hys
      subst hnil
      obtain ⟨hmx, _⟩ := hmem_le xs mx hxs
      have : mx ∈ ([] : List ℚ) := (h mx).mp hmx
      cases this
    | some my =>
      obtain ⟨hmx, hxle⟩ := hmem_le xs mx hxs
      obtain ⟨hmy, hyle⟩ := hmem_le ys my hys
      exact congrArg some (le_antisymm (hxle my ((h my).mpr hmy)) (hyle mx ((h mx).mp hmx)))

private theorem max?_set_eq {xs ys : List ℚ} (h : ∀ q, q ∈ xs ↔ q ∈ ys) :
    xs.max? = ys.max? := by
  have hmem_ge : ∀ (l : List ℚ) (m : ℚ), l.max? = some m → m ∈ l ∧ ∀ x ∈ l, x ≤ m := by
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons a l ih =>
      intro m hm
      cases l with
      | nil =>
        simp only [List.max?_cons', List.foldl_nil, Option.some.injEq] at hm
        subst hm
        exact ⟨by simp, fun x hx => by simp at hx; subst hx; exact le_rfl⟩
      | cons b l' =>
        have hcons : (a :: b :: l').max? = some (max a (l'.foldl max b)) := by
          simp only [List.max?_cons', List.foldl_cons]
          have hfold : ∀ (ts : List ℚ) (u v : ℚ), ts.foldl max (max u v) = max u (ts.foldl max v) := by
            intro ts
            induction ts with
            | nil => intros; rfl
            | cons t ts ih' => intro u v; simp only [List.foldl_cons, max_assoc, ih']
          rw [hfold]
        rw [hcons, Option.some.injEq] at hm
        obtain ⟨hbm, hbge⟩ := ih (l'.foldl max b) (by rw [List.max?_cons'])
        subst hm
        refine ⟨?_, ?_⟩
        · by_cases hab : l'.foldl max b ≤ a
          · rw [max_eq_left hab]; exact List.mem_cons_self
          · rw [max_eq_right (le_of_not_ge hab)]; exact List.mem_cons_of_mem a hbm
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_max_left _ _
          · exact le_trans (hbge x hx') (le_max_right _ _)
  cases hxs : xs.max? with
  | none =>
    have hnil : xs = [] := List.max?_eq_none_iff.mp hxs
    subst hnil
    cases hys : ys with
    | nil => rfl
    | cons y ys' =>
      subst hys
      have : y ∈ ([] : List ℚ) := (h y).mpr List.mem_cons_self
      cases this
  | some mx =>
    cases hys : ys.max? with
    | none =>
      have hnil : ys = [] := List.max?_eq_none_iff.mp hys
      subst hnil
      obtain ⟨hmx, _⟩ := hmem_ge xs mx hxs
      have : mx ∈ ([] : List ℚ) := (h mx).mp hmx
      cases this
    | some my =>
      obtain ⟨hmx, hxge⟩ := hmem_ge xs mx hxs
      obtain ⟨hmy, hyge⟩ := hmem_ge ys my hys
      exact congrArg some (le_antisymm (hyge mx ((h mx).mp hmx)) (hxge my ((h my).mpr hmy)))

private theorem distinctBy_eval_mem (e : Expr) (rows acc : Table) (c : Cell) :
    c ∈ (rows.foldl (fun seen r => if seen.any (fun s => e.eval r == e.eval s) then seen else seen ++ [r]) acc).map e.eval ↔
      c ∈ rows.map e.eval ∨ c ∈ acc.map e.eval := by
  induction rows generalizing acc with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons]
    split
    · next hany =>
      have hkr : e.eval r ∈ acc.map e.eval := by
        rw [List.any_eq_true] at hany
        rcases hany with ⟨s, hs, heq⟩
        exact List.mem_map.mpr ⟨s, hs, (beq_iff_eq.mp heq).symm⟩
      rw [ih acc]
      simp only [List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hkr
        · exact Or.inl h
        · exact Or.inr h
    · rw [ih (acc ++ [r])]
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      tauto

theorem AggCall.run_strip_order (c : AggCall) (t : Table) :
    AggCall.run { c with order := [] } t = c.run t := by
  have hbag : BagEq (t.filter (test c.filter)) (orderRows c.order (t.filter (test c.filter))) :=
    (orderRows_perm c.order _).symm
  have h := AggCall.run_bag_congr { c with order := [], filter := .const true } hbag
  simpa only [AggCall.run, FilterLaws.filter_const_true, orderRows, List.isEmpty_nil, ↓reduceIte] using h

private theorem numbers_distinctBy_set_eq (e : Expr) (rows : Table) (q : ℚ) :
    q ∈ numbers e (distinctBy (fun a b => e.eval a == e.eval b) rows) ↔ q ∈ numbers e rows := by
  rw [numbers_eq_map_filterMap, numbers_eq_map_filterMap]
  simp only [List.mem_filterMap]
  constructor <;> rintro ⟨c, hc, hq⟩
  · have hmem := (distinctBy_eval_mem e rows [] c).mp hc
    simp only [List.map_nil, List.not_mem_nil, or_false] at hmem
    exact ⟨c, hmem, hq⟩
  · refine ⟨c, (distinctBy_eval_mem e rows [] c).mpr (Or.inl hc), hq⟩

theorem AggCall.run_min_strip_distinct (e : Expr) (p : Pred) (ord : List SortKey) (d : Bool) (t : Table) :
    AggCall.run { fn := .min e, distinct := false, filter := p, order := ord } t =
      AggCall.run { fn := .min e, distinct := d, filter := p, order := ord } t := by
  cases d
  · rfl
  · unfold AggCall.run
    simp only [Bool.false_eq_true, ↓reduceIte, Aggregate.argument, Aggregate.eval]
    rw [min?_set_eq (numbers_distinctBy_set_eq e (orderRows ord (t.filter (test p))))]

theorem AggCall.run_max_strip_distinct (e : Expr) (p : Pred) (ord : List SortKey) (d : Bool) (t : Table) :
    AggCall.run { fn := .max e, distinct := false, filter := p, order := ord } t =
      AggCall.run { fn := .max e, distinct := d, filter := p, order := ord } t := by
  cases d
  · rfl
  · unfold AggCall.run
    simp only [Bool.false_eq_true, ↓reduceIte, Aggregate.argument, Aggregate.eval]
    rw [max?_set_eq (numbers_distinctBy_set_eq e (orderRows ord (t.filter (test p))))]

/-! ## Exact `eraseDups` append laws -/

private theorem eraseDups_loop_congr {α : Type} [BEq α] [LawfulBEq α]
    (xs acc₁ acc₂ : List α) (h : ∀ x, acc₁.elem x = acc₂.elem x) :
    (List.eraseDups.loop xs acc₁) = acc₁.reverse ++ (List.eraseDups.loop xs acc₂).drop acc₂.length := by
  induction xs generalizing acc₁ acc₂ with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    rw [List.eraseDups.loop, List.eraseDups.loop, h a]
    cases ha : acc₂.elem a
    · have h' : ∀ x, (a :: acc₁).elem x = (a :: acc₂).elem x := by
        intro x; simp only [List.elem_cons, h x]
      rw [ih (a :: acc₁) (a :: acc₂) h']
      have hsub : List.eraseDups.loop xs (a :: acc₂) =
          (a :: acc₂).reverse ++ (List.eraseDups.loop xs (a :: acc₂)).drop (a :: acc₂).length := by
        simpa using ih (a :: acc₂) (a :: acc₂) (fun _ => rfl)
      conv => rhs; rw [hsub]
      simp [List.drop_append_eq_append_drop]
    · exact ih acc₁ acc₂ h

private theorem eraseDups_loop_eq_append {α : Type} [BEq α] [LawfulBEq α]
    (xs acc : List α) :
    List.eraseDups.loop xs acc =
      acc.reverse ++ (xs.filter (fun x => !acc.elem x)).eraseDups := by
  suffices h : ∀ n (xs : List α), xs.length ≤ n → ∀ acc : List α,
      List.eraseDups.loop xs acc =
        acc.reverse ++ (xs.filter (fun x => !acc.elem x)).eraseDups from
    h xs.length xs (le_refl _) acc
  intro n
  induction n with
  | zero =>
    intro xs hlen acc
    cases xs with
    | nil => simp [List.eraseDups.loop, List.eraseDups]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen acc
    cases xs with
    | nil => simp [List.eraseDups.loop, List.eraseDups]
    | cons a xs =>
      have hxs : xs.length ≤ n := Nat.le_of_succ_le_succ hlen
      rw [List.eraseDups.loop]
      simp only [List.filter_cons]
      cases ha : acc.elem a with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih xs hxs acc
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [ih xs hxs (a :: acc)]
        have hcons : (a :: xs.filter (fun x => !acc.elem x)).eraseDups =
            a :: (xs.filter (fun x => !(a :: acc).elem x)).eraseDups := by
          rw [List.eraseDups, List.eraseDups.loop]
          simp only [List.elem_nil, Bool.false_eq_true, ↓reduceIte]
          have hflen : (xs.filter (fun x => !acc.elem x)).length ≤ n :=
            (List.length_filter_le _ _).trans hxs
          rw [ih _ hflen [a]]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
            List.filter_filter]
          congr 2
          apply List.filter_congr
          intro x _
          simp only [List.elem_cons, List.elem_nil, Bool.or_false]
          cases (x == a) <;> cases (acc.elem x) <;> rfl
        rw [hcons, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem eraseDups_append {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α) :
    (xs ++ ys).eraseDups = xs.eraseDups ++ (ys.filter (fun y => !xs.elem y)).eraseDups := by
  have hloop : ∀ (as bs acc : List α),
      List.eraseDups.loop (as ++ bs) acc =
        List.eraseDups.loop bs (List.eraseDups.loop as acc).reverse := by
    intro as
    induction as with
    | nil => intros; simp [List.eraseDups.loop]
    | cons a as ih =>
      intro bs acc
      simp only [List.cons_append, List.eraseDups.loop]
      split <;> exact ih bs _
  rw [List.eraseDups, hloop xs ys [], eraseDups_loop_eq_append, List.reverse_reverse]
  change xs.eraseDups ++ (ys.filter (fun y => !xs.eraseDups.reverse.elem y)).eraseDups = _
  congr 2
  apply List.filter_congr
  intro y _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.elem_iff, SetEq.mem_eraseDups]

theorem eraseDups_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (h : xs.Nodup) :
    xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases List.nodup_cons.mp h with ⟨ha, hxs⟩
    have hstep : (a :: xs).eraseDups = a :: (xs.filter (fun x => !([a].elem x))).eraseDups := by
      rw [List.eraseDups, List.eraseDups.loop]
      simp only [List.elem_nil, Bool.false_eq_true, ↓reduceIte]
      rw [eraseDups_loop_eq_append]
      rfl
    rw [hstep]
    have hfilt : xs.filter (fun x => !([a].elem x)) = xs := by
      apply List.filter_eq_self.mpr
      intro x hx
      have hne : x ≠ a := fun heq => ha (heq ▸ hx)
      simp [List.elem_iff, hne]
    rw [hfilt, ih hxs]

theorem eraseDups_idem {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.eraseDups = xs.eraseDups :=
  eraseDups_of_nodup (SetEq.nodup_eraseDups xs)

theorem eraseDups_append_eraseDups {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α) :
    (xs.eraseDups ++ ys.eraseDups).eraseDups = (xs ++ ys).eraseDups := by
  rw [eraseDups_append, eraseDups_append, eraseDups_idem]
  congr 1
  have hfe : ∀ (p : α → Bool) (l : List α), l.eraseDups.filter p = (l.filter p).eraseDups := by
    intro p l
    have hloop : ∀ (as acc : List α),
        (List.eraseDups.loop as acc).filter p =
          List.eraseDups.loop (as.filter p) (acc.filter p) := by
      intro as
      induction as with
      | nil => intro acc; simp [List.eraseDups.loop, List.filter_reverse]
      | cons a as ih =>
        intro acc
        rw [List.eraseDups.loop]
        simp only [List.filter_cons]
        by_cases hpa : p a = true
        · simp only [hpa, ↓reduceIte]
          rw [List.eraseDups.loop]
          have helem : (acc.filter p).elem a = acc.elem a := by
            apply Bool.eq_iff_iff.mpr
            simp [List.elem_iff, List.mem_filter, hpa]
          rw [helem]
          cases acc.elem a
          · simp only [ih (a :: acc), List.filter_cons, hpa, ↓reduceIte]
          · exact ih acc
        · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
          simp only [hpa', Bool.false_eq_true, ↓reduceIte]
          cases acc.elem a
          · simp only [ih (a :: acc), List.filter_cons, hpa', Bool.false_eq_true, ↓reduceIte]
          · exact ih acc
    simpa [List.eraseDups] using hloop l []
  rw [hfe, eraseDups_idem]
  congr 1
  apply List.filter_congr
  intro y _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.elem_iff, SetEq.mem_eraseDups]

/-! ## Rollup soundness for single & paired partial rows -/

private theorem eval_col_append (k vals : Row) (idx : Nat) :
    (Expr.col (k.length + idx)).eval (k ++ vals) = Row.atCol vals idx := by
  simp only [Expr.eval, Row.atCol, List.getElem?_append_right (Nat.le_add_right k.length idx),
    Nat.add_sub_cancel_left]

private theorem project_range_cols (k vals : Row) :
    project ((List.range k.length).map Expr.col) (k ++ vals) = k := by
  apply List.ext_getElem
  · simp [project]
  · intro i hi _
    simp only [project, List.getElem_map, List.getElem_range, Expr.eval, Row.atCol,
      List.getElem?_append_left (by simpa [project] using hi)]
    have hi' : i < k.length := by simpa [project] using hi
    simp [List.getElem?_eq_getElem hi']

private theorem cell_number?_of_agg (o : Option ℚ) :
    ((o.map Cell.num).getD .null).number? = o := by
  cases o <;> rfl

private theorem finalRollup_singleton (c : AggCall) (hd : c.decomposable = true)
    (k vals : Row) (idx : Nat) (hval : Row.atCol vals idx = c.run t) :
    (c.finalRollup (k.length + idx)).run [k ++ vals] = c.run t := by
  have hclean : (c.finalRollup (k.length + idx)).run [k ++ vals] =
      (((c.finalRollup (k.length + idx)).fn.eval [k ++ vals]).map Cell.num).getD .null := by
    simp [AggCall.run, AggCall.finalRollup, FilterLaws.filter_const_true, orderRows]
    cases c.fn <;> rfl
  rw [hclean]
  cases hfn : c.fn with
  | avg e => simp [AggCall.decomposable, hfn] at hd
  | count =>
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval]
    have hrun : c.run t = .num (SummonDB.count (t.filter (test c.filter))) := by
      simp only [AggCall.decomposable, hfn, Bool.not_eq_true'] at hd
      rw [← AggCall.run_strip_order]
      simp [AggCall.run, hfn, hd, orderRows, Aggregate.eval]
    rw [hrun]
    simp [Cell.number?, Cell.num, finishSum]
  | countExpr e =>
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval]
    have hrun : c.run t = .num (SummonDB.count (present e (t.filter (test c.filter)))) := by
      simp only [AggCall.decomposable, hfn, Bool.not_eq_true'] at hd
      rw [← AggCall.run_strip_order]
      simp [AggCall.run, hfn, hd, orderRows, Aggregate.eval]
    rw [hrun]
    simp [Cell.number?, Cell.num, finishSum]
  | sum e =>
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval]
    simp only [AggCall.decomposable, hfn, Bool.not_eq_true'] at hd
    rw [← AggCall.run_strip_order]
    simp only [AggCall.run, hfn, hd, Bool.false_eq_true, ↓reduceIte, orderRows,
      List.isEmpty_nil, Aggregate.eval]
    cases finishSum (numbers e (t.filter (test c.filter))).length
        (numbers e (t.filter (test c.filter))).sum <;>
      simp [Cell.number?, Cell.num, Cell.null, finishSum]
  | min e =>
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval]
    rw [← AggCall.run_strip_order]
    simp only [hfn]
    rw [← AggCall.run_min_strip_distinct e c.filter [] c.distinct]
    simp only [AggCall.run, Bool.false_eq_true, ↓reduceIte, orderRows, List.isEmpty_nil,
      Aggregate.eval]
    cases (numbers e (t.filter (test c.filter))).min? <;>
      simp [Cell.number?, Cell.num, Cell.null]
  | max e =>
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval]
    rw [← AggCall.run_strip_order]
    simp only [hfn]
    rw [← AggCall.run_max_strip_distinct e c.filter [] c.distinct]
    simp only [AggCall.run, Bool.false_eq_true, ↓reduceIte, orderRows, List.isEmpty_nil,
      Aggregate.eval]
    cases (numbers e (t.filter (test c.filter))).max? <;>
      simp [Cell.number?, Cell.num, Cell.null]

private theorem finalRollup_pair (c : AggCall) (hd : c.decomposable = true)
    (k vals₁ vals₂ : Row) (idx : Nat) (xs ys : Table)
    (hval₁ : Row.atCol vals₁ idx = c.run xs)
    (hval₂ : Row.atCol vals₂ idx = c.run ys) :
    (c.finalRollup (k.length + idx)).run [k ++ vals₁, k ++ vals₂] = c.run (xs ++ ys) := by
  have hclean : (c.finalRollup (k.length + idx)).run [k ++ vals₁, k ++ vals₂] =
      (((c.finalRollup (k.length + idx)).fn.eval [k ++ vals₁, k ++ vals₂]).map Cell.num).getD .null := by
    simp [AggCall.run, AggCall.finalRollup, FilterLaws.filter_const_true, orderRows]
    cases c.fn <;> rfl
  rw [hclean]
  cases hfn : c.fn with
  | avg e => simp [AggCall.decomposable, hfn] at hd
  | count =>
    simp only [AggCall.decomposable, hfn, Bool.not_eq_true'] at hd
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval₁, hval₂]
    have hr : ∀ u, c.run u = .num (SummonDB.count (u.filter (test c.filter))) := fun u => by
      rw [← AggCall.run_strip_order]; simp [AggCall.run, hfn, hd, orderRows, Aggregate.eval]
    rw [hr xs, hr ys, hr (xs ++ ys)]
    simp [Cell.number?, Cell.num, finishSum, SummonDB.count, List.filter_append, Nat.cast_add]
  | countExpr e =>
    simp only [AggCall.decomposable, hfn, Bool.not_eq_true'] at hd
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval₁, hval₂]
    have hr : ∀ u, c.run u = .num (SummonDB.count (present e (u.filter (test c.filter)))) := fun u => by
      rw [← AggCall.run_strip_order]; simp [AggCall.run, hfn, hd, orderRows, Aggregate.eval]
    rw [hr xs, hr ys, hr (xs ++ ys)]
    simp [Cell.number?, Cell.num, finishSum, SummonDB.count, present, List.filter_append, Nat.cast_add]
  | sum e =>
    simp only [AggCall.decomposable, hfn, Bool.not_eq_true'] at hd
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval₁, hval₂]
    have hr : ∀ u, c.run u =
        ((finishSum (numbers e (u.filter (test c.filter))).length
          (numbers e (u.filter (test c.filter))).sum).map Cell.num).getD .null := fun u => by
      rw [← AggCall.run_strip_order]; simp [AggCall.run, hfn, hd, orderRows, Aggregate.eval]
    rw [hr xs, hr ys, hr (xs ++ ys)]
    have hnum : numbers e ((xs ++ ys).filter (test c.filter)) =
        numbers e (xs.filter (test c.filter)) ++ numbers e (ys.filter (test c.filter)) := by
      simp [numbers, List.filter_append]
    rw [hnum, List.length_append, List.sum_append]
    generalize numbers e (xs.filter (test c.filter)) = a
    generalize numbers e (ys.filter (test c.filter)) = b
    cases a with
    | nil =>
      cases b with
      | nil => simp [finishSum, Cell.number?, Cell.null]
      | cons y bs => simp [finishSum, Cell.number?, Cell.num, Cell.null]
    | cons x as =>
      cases b with
      | nil => simp [finishSum, Cell.number?, Cell.num, Cell.null]
      | cons y bs =>
        simp [finishSum, Cell.number?, Cell.num, Cell.null, add_assoc]
  | min e =>
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval₁, hval₂]
    have hr : ∀ u, c.run u =
        (((numbers e (u.filter (test c.filter))).min?).map Cell.num).getD .null := fun u => by
      rw [← AggCall.run_strip_order]
      have hmin := AggCall.run_min_strip_distinct e c.filter [] c.distinct u
      rw [show ({ c with order := [] } : AggCall) = { fn := .min e, distinct := c.distinct, filter := c.filter, order := [] } by cases c; simp_all]
      rw [← hmin]
      simp [AggCall.run, orderRows, Aggregate.eval]
    rw [hr xs, hr ys, hr (xs ++ ys)]
    have hpart := AggState.init_append (.min e) (xs.filter (test c.filter)) (ys.filter (test c.filter))
    simp only [AggState.init, AggState.merge, AggState.min.injEq] at hpart
    rw [List.filter_append, hpart]
    cases (numbers e (xs.filter (test c.filter))).min? <;>
      cases (numbers e (ys.filter (test c.filter))).min? <;>
      simp [Cell.number?, Cell.num, Cell.null, AggState.optCombine]
  | max e =>
    simp only [AggCall.finalRollup, hfn, Aggregate.eval, numbers, List.filterMap_cons,
      List.filterMap_nil, eval_col_append, hval₁, hval₂]
    have hr : ∀ u, c.run u =
        (((numbers e (u.filter (test c.filter))).max?).map Cell.num).getD .null := fun u => by
      rw [← AggCall.run_strip_order]
      have hmax := AggCall.run_max_strip_distinct e c.filter [] c.distinct u
      rw [show ({ c with order := [] } : AggCall) = { fn := .max e, distinct := c.distinct, filter := c.filter, order := [] } by cases c; simp_all]
      rw [← hmax]
      simp [AggCall.run, orderRows, Aggregate.eval]
    rw [hr xs, hr ys, hr (xs ++ ys)]
    have hpart := AggState.init_append (.max e) (xs.filter (test c.filter)) (ys.filter (test c.filter))
    simp only [AggState.init, AggState.merge, AggState.max.injEq] at hpart
    rw [List.filter_append, hpart]
    cases (numbers e (xs.filter (test c.filter))).max? <;>
      cases (numbers e (ys.filter (test c.filter))).max? <;>
      simp [Cell.number?, Cell.num, Cell.null, AggState.optCombine]

/-! ## Exact `Grouping.run` pushdown through `UNION ALL` -/

theorem zipIdx_proj_range (es : List Expr) (r : Row) :
    ((project es r).zipIdx.map fun (x, i) =>
      if (List.range es.length).contains i then x else Cell.null) = project es r := by
  apply List.ext_getElem
  · simp [project]
  · intro i hi _
    have hi' : i < es.length := by simpa [project] using hi
    simp [project, hi']

private theorem filter_nodup_key_eq {α : Type} [BEq α] [LawfulBEq α]
    (ks : List α) (hnd : ks.Nodup) (f : α → Row) (proj : Row → α)
    (hproj : ∀ k ∈ ks, proj (f k) = k) (k : α) :
    (ks.map f).filter (fun r => proj r == k) = if k ∈ ks then [f k] else [] := by
  induction ks with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    simp only [List.map_cons, List.filter_cons, hproj a (by simp)]
    by_cases hak : a = k
    · subst hak
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, true_or]
      rw [ih has (fun x hx => hproj x (by simp [hx]))]
      simp [ha]
    · have hbeq : (a == k) = false := beq_false_of_ne hak
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Ne.symm hak, false_or]
      exact ih has (fun x hx => hproj x (by simp [hx]))

private theorem filter_eq_nil_of_not_mem_map {α β : Type} [BEq β] [LawfulBEq β]
    (f : α → β) (xs : List α) (k : β) (hk : k ∉ xs.map f) :
    xs.filter (fun x => f x == k) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx hbeq
  exact hk (List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp hbeq⟩)

/-- Exact list-equality theorem for pushing decomposable global or grouped aggregation
through `UNION ALL`. Handles empty tables, NULL-only groups, unequal partitions, and
arbitrary per-call filters. -/
theorem Grouping.run_unionAll_pushdown (spec : Grouping)
    (hpush : spec.pushableThroughUnionAll = true) (xs ys : Table) :
    spec.finalRollup.run (spec.run xs ++ spec.run ys) = spec.run (xs ++ ys) := by
  simp only [Grouping.pushableThroughUnionAll, Option.isNone_iff_eq_none, Bool.and_eq_true,
    List.all_eq_true] at hpush
  rcases hpush with ⟨hsets, hcalls⟩
  unfold Grouping.run Grouping.finalRollup
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_map, List.length_range]
  have hkey_spec : ∀ r, ((project spec.keys r).zipIdx.map fun (x, i) =>
      if (List.range spec.keys.length).contains i then x else Cell.null) = project spec.keys r :=
    zipIdx_proj_range spec.keys
  have hkey_final : ∀ r, ((project ((List.range spec.keys.length).map Expr.col) r).zipIdx.map fun (x, i) =>
      if (List.range spec.keys.length).contains i then x else Cell.null) =
      project ((List.range spec.keys.length).map Expr.col) r := fun r => by
    have := zipIdx_proj_range ((List.range spec.keys.length).map Expr.col) r
    simpa [List.length_map, List.length_range] using this
  simp only [hkey_spec, hkey_final]
  cases hlen : spec.keys.length with
  | zero =>
    have hknil : spec.keys = [] := List.eq_nil_of_length_eq_zero hlen
    simp only [List.range_zero, List.isEmpty_nil, ↓reduceIte, List.replicate_zero,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.filter_cons,
      List.filter_nil]
    have hfilt_t : ∀ u : Table, u.filter (fun r => project spec.keys r == []) = u := fun u =>
      List.filter_eq_self.mpr (fun r _ => by simp [hknil, project])
    have hproj_nil : ∀ r : Row, project [] r = [] := fun _ => rfl
    simp only [hfilt_t, hproj_nil, beq_self_eq_true, ↓reduceIte, List.cons.injEq, and_true]
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < spec.calls.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      have hc := hcalls spec.calls[i] (List.getElem_mem hi')
      have hpair := finalRollup_pair spec.calls[i] hc [] (spec.calls.map (·.run xs))
        (spec.calls.map (·.run ys)) i xs ys
        (by simp [Row.atCol, hi']) (by simp [Row.atCol, hi'])
      simpa using hpair
  | succ m =>
    have hne : (List.range (m + 1)).isEmpty = false := by simp [List.isEmpty_iff]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen_key : ∀ r, (project spec.keys r).length = m + 1 := fun r => by simp [project, hlen]
    have hmap_part : ∀ u : Table,
        ((u.map (project spec.keys)).eraseDups.map fun k =>
          k ++ spec.calls.map (fun a => a.run (u.filter fun r => project spec.keys r == k))).map
          (project ((List.range (m + 1)).map Expr.col)) =
        (u.map (project spec.keys)).eraseDups := by
      intro u
      rw [List.map_map]
      trans ((u.map (project spec.keys)).eraseDups.map id)
      · apply List.map_congr_left
        intro k hk
        have hklen : k.length = m + 1 := by
          have hmem : k ∈ u.map (project spec.keys) := SetEq.mem_eraseDups.mp hk
          rcases List.mem_map.mp hmem with ⟨r, _, rfl⟩
          exact hlen_key r
        simpa [Function.comp_def, hklen] using project_range_cols k (spec.calls.map (fun a => a.run (u.filter fun r => project spec.keys r == k)))
      · exact List.map_id _
    have hgroups :
        (((xs.map (project spec.keys)).eraseDups.map (fun k =>
            k ++ spec.calls.map (fun a => a.run (xs.filter fun r => project spec.keys r == k))) ++
          (ys.map (project spec.keys)).eraseDups.map (fun k =>
            k ++ spec.calls.map (fun a => a.run (ys.filter fun r => project spec.keys r == k)))).map
            (project ((List.range (m + 1)).map Expr.col))).eraseDups =
        ((xs ++ ys).map (project spec.keys)).eraseDups := by
      rw [List.map_append, hmap_part xs, hmap_part ys, eraseDups_append_eraseDups, List.map_append]
    rw [hgroups]
    apply List.map_congr_left
    intro k hk
    have hklen : k.length = m + 1 := by
      have hmem : k ∈ (xs ++ ys).map (project spec.keys) := SetEq.mem_eraseDups.mp hk
      rcases List.mem_map.mp hmem with ⟨r, _, rfl⟩
      exact hlen_key r
    congr 1
    rw [List.filter_append]
    have hfilt_part : ∀ u : Table,
        ((u.map (project spec.keys)).eraseDups.map fun k' =>
          k' ++ spec.calls.map (fun a => a.run (u.filter fun r => project spec.keys r == k'))).filter
          (fun r => project ((List.range (m + 1)).map Expr.col) r == k) =
        if k ∈ (u.map (project spec.keys)).eraseDups then
          [k ++ spec.calls.map (fun a => a.run (u.filter fun r => project spec.keys r == k))]
        else [] := fun u =>
      filter_nodup_key_eq _ (SetEq.nodup_eraseDups _) _ _ (fun k' hk' => by
        have hk'len : k'.length = m + 1 := by
          have hmem : k' ∈ u.map (project spec.keys) := SetEq.mem_eraseDups.mp hk'
          rcases List.mem_map.mp hmem with ⟨r, _, rfl⟩
          exact hlen_key r
        simpa [hk'len] using project_range_cols k' _) k
    rw [hfilt_part xs, hfilt_part ys]
    have hmem_xy : k ∈ (xs.map (project spec.keys)).eraseDups ∨
                   k ∈ (ys.map (project spec.keys)).eraseDups := by
      have hmem : k ∈ (xs ++ ys).map (project spec.keys) := SetEq.mem_eraseDups.mp hk
      rw [List.map_append, List.mem_append] at hmem
      simpa [SetEq.mem_eraseDups] using hmem
    by_cases hkx : k ∈ (xs.map (project spec.keys)).eraseDups <;>
      by_cases hky : k ∈ (ys.map (project spec.keys)).eraseDups
    · simp only [hkx, hky, ↓reduceIte, List.singleton_append]
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < spec.calls.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.filter_append]
        have hc := hcalls spec.calls[i] (List.getElem_mem hi')
        have hpair := finalRollup_pair spec.calls[i] hc k
          (spec.calls.map (fun a => a.run (xs.filter fun r => project spec.keys r == k)))
          (spec.calls.map (fun a => a.run (ys.filter fun r => project spec.keys r == k)))
          i (xs.filter fun r => project spec.keys r == k) (ys.filter fun r => project spec.keys r == k)
          (by simp [Row.atCol, hi']) (by simp [Row.atCol, hi'])
        simpa [hklen] using hpair
    · simp only [hkx, hky, ↓reduceIte, List.append_nil]
      have hynil : ys.filter (fun r => project spec.keys r == k) = [] :=
        filter_eq_nil_of_not_mem_map _ _ _ (by simpa [SetEq.mem_eraseDups] using hky)
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < spec.calls.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.filter_append,
          hynil, List.append_nil]
        have hc := hcalls spec.calls[i] (List.getElem_mem hi')
        have hsing := finalRollup_singleton (t := xs.filter fun r => project spec.keys r == k)
          spec.calls[i] hc k
          (spec.calls.map (fun a => a.run (xs.filter fun r => project spec.keys r == k)))
          i (by simp [Row.atCol, hi'])
        simpa [hklen] using hsing
    · simp only [hkx, hky, ↓reduceIte, List.nil_append]
      have hxnil : xs.filter (fun r => project spec.keys r == k) = [] :=
        filter_eq_nil_of_not_mem_map _ _ _ (by simpa [SetEq.mem_eraseDups] using hkx)
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < spec.calls.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.filter_append,
          hxnil, List.nil_append]
        have hc := hcalls spec.calls[i] (List.getElem_mem hi')
        have hsing := finalRollup_singleton (t := ys.filter fun r => project spec.keys r == k)
          spec.calls[i] hc k
          (spec.calls.map (fun a => a.run (ys.filter fun r => project spec.keys r == k)))
          i (by simp [Row.atCol, hi'])
        simpa [hklen] using hsing
    · exact absurd hmem_xy (by simp [hkx, hky])

namespace DAG

private def isAggregateNode : Node → Bool
  | .aggregate _ _ => true
  | _ => false

/-- Certified expansion rule pushing decomposable global or grouped aggregates into both
branches of `UNION ALL` (`setop.agg-pushdown` / `agg.two-phase`). Guarded so it does not
re-fire once both union branches are already aggregates. -/
def aggUnionPushdownRule : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      if spec.pushableThroughUnionAll then
        match prior g i with
        | .union true l r =>
          if isAggregateNode (prior g l) && isAggregateNode (prior g r) then .keep n
          else
            { nodes := [ .aggregate spec.finalRollup 0
                       , .union true 0 1
                       , .aggregate spec (l + 1)
                       , .aggregate spec r ]
              output := 0 }
        | _ => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · next hpush =>
        cases hp : prior g i with
        | union all l r =>
          cases all with
          | false => rfl
          | true =>
            dsimp only
            split
            · rfl
            · have hinner : read (tables db g) i = read (tables db g) l ++ read (tables db g) r := by
                have := prior_exec db g i
                rw [hp] at this
                simpa [Node.exec, setRows] using this.symm
              change spec.finalRollup.run
                (spec.run (read (tables db g) l) ++ spec.run (read (tables db g) r)) =
                spec.run (read (tables db g) i)
              rw [hinner]
              exact spec.run_unionAll_pushdown hpush _ _
        | _ => rfl
      · rfl
    | _ => rfl

def partialGatherRule : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      match prior g i with
      | .exchange .single k =>
        match prior g k with
        | .union true a b =>
          if spec.pushableThroughUnionAll &&
              !(isAggregateNode (prior g a) && isAggregateNode (prior g b)) then
            ⟨[.aggregate spec.finalRollup 0, .exchange .single 0, .union true 0 1,
              .aggregate spec (a+1), .aggregate spec b], 0⟩
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · next k hi =>
        split
        · next a b hk =>
          split
          · next h =>
            have hi' : read (tables db g) i = read (tables db g) k := by
              rw [← prior_exec db g i, hi]; rfl
            change spec.finalRollup.run
                (spec.run (read (tables db g) a) ++ spec.run (read (tables db g) b)) =
                spec.run (read (tables db g) i)
            rw [hi', ← prior_exec db g k, hk]
            simp only [Bool.and_eq_true] at h
            exact spec.run_unionAll_pushdown h.1 _ _
          · rfl
        · rfl
      · rfl
    | _ => rfl

end DAG
end SummonDB
