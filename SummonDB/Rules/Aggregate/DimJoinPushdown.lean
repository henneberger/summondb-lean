import SummonDB.Metadata.Properties.Keys
import SummonDB.Metadata.Properties.Equivalence
import SummonDB.Metadata.Schema.Soundness
import SummonDB.Metadata.Evidence
import SummonDB.Rules.Factorization.LeftJoinHistogram
import SummonDB.Semantics.Laws.Projection
import SummonDB.Semantics.Refinement.Aggregates

/-!
# Dimension-Join Aggregate Pushdown & FD Grouping-Key Reduction

Pushes non-global `.aggregate` nodes (`spec.sets = none`, `!spec.keys.isEmpty`) below inner
equi-joins `R ⋈_{rFk = dPk} D` (in BOTH orientations `R ⋈ D` and `D ⋈ R`, with or without an
intervening `.project` between `.aggregate` and `.join`) whenever `D` has a certified
`StrictKey D [dPk]` (from `TableConstraints`, propagated via `keysStep` with schema/width
inference):

```
  γ_{G_R ∪ G_D, F}(R ⋈_{rFk = dPk} D)
    ==>
  π_out (γ_{G_R ∪ {rFk}, F}(R) ⋈_{rFk = dPk} D)
```

All `D`-columns are removed from `GROUP BY` and recovered after joining the aggregated groups
against `D`. No foreign-key completeness is required: `StrictKey D [dPk]` alone guarantees every
row of `R` matches at most one row of `D`, making the rewrite:
- **exact list-equal (`=`)** for left-fact orientation `R ⋈ D` (so `dimJoinPushdownLeftApply`
  lifts cleanly across order-sensitive operators such as `SORT ... LIMIT`), and
- **bag-equivalent (`BagEq`)** for both orientations `R ⋈ D` and `D ⋈ R`
  (`dimJoinPushdownExpansion` / `dimJoinPushdownExpansionEv`).
-/

namespace SummonDB.Rules.Aggregate.DimJoinPushdown

open SummonDB SummonDB.DAG SummonDB.Factorization.LeftJoinHistogram

/-! ## 1. Column-Side Predicates, Shifting, and Substitution Helpers -/

/-- True iff every column reference in `e` is strictly below `w`. -/
def exprAllColsLt (w : Nat) : Expr → Bool
  | .col c => decide (c < w)
  | .lit _ => true
  | .abs a => exprAllColsLt w a
  | .add a b | .mul a b | .call _ a b => exprAllColsLt w a && exprAllColsLt w b

/-- True iff every column reference in `e` is at least `w`. -/
def exprAllColsGe (w : Nat) : Expr → Bool
  | .col c => decide (w ≤ c)
  | .lit _ => true
  | .abs a => exprAllColsGe w a
  | .add a b | .mul a b | .call _ a b => exprAllColsGe w a && exprAllColsGe w b

/-- Shift every column reference `c` in `e` from right-offset `wOld` to `wNew`. -/
def exprShiftRight (wOld wNew : Nat) : Expr → Expr
  | .col c => .col (wNew + (c - wOld))
  | .lit v => .lit v
  | .abs a => .abs (exprShiftRight wOld wNew a)
  | .add a b => .add (exprShiftRight wOld wNew a) (exprShiftRight wOld wNew b)
  | .mul a b => .mul (exprShiftRight wOld wNew a) (exprShiftRight wOld wNew b)
  | .call op a b => .call op (exprShiftRight wOld wNew a) (exprShiftRight wOld wNew b)

/-- True iff every column reference in `p` is strictly below `w`. -/
def predAllColsLt (w : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprAllColsLt w a
  | .neg p => predAllColsLt w p
  | .and a b | .or a b => predAllColsLt w a && predAllColsLt w b
  | .eq a b | .notDistinct a b | .gt a b => exprAllColsLt w a && exprAllColsLt w b

/-- True iff every column reference in `p` is at least `w`. -/
def predAllColsGe (w : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprAllColsGe w a
  | .neg p => predAllColsGe w p
  | .and a b | .or a b => predAllColsGe w a && predAllColsGe w b
  | .eq a b | .notDistinct a b | .gt a b => exprAllColsGe w a && exprAllColsGe w b

/-- Shift every column reference in `p` from right-offset `wOld` to `wNew`. -/
def predShiftRight (wOld wNew : Nat) (p : Pred) : Pred :=
  p.mapExpr (exprShiftRight wOld wNew)

/-- True iff every column reference in an aggregate function is strictly below `w`. -/
def aggFnAllColsLt (w : Nat) : Aggregate → Bool
  | .count => true
  | .countExpr e | .sum e | .avg e | .min e | .max e => exprAllColsLt w e

/-- True iff every column reference in an `AggCall` is strictly below `w`. -/
def aggCallAllColsLt (w : Nat) (c : AggCall) : Bool :=
  aggFnAllColsLt w c.fn && predAllColsLt w c.filter && c.order.all (fun sk => decide (sk.col < w))

/-- Substitute column references in an aggregate function through projection `es`. -/
def aggFnSubstCols (es : List Expr) : Aggregate → Aggregate
  | .count => .count
  | .countExpr e => .countExpr (e.substCols es)
  | .sum e => .sum (e.substCols es)
  | .avg e => .avg (e.substCols es)
  | .min e => .min (e.substCols es)
  | .max e => .max (e.substCols es)

/-- Substitute column references in an `AggCall` through projection `es`. -/
def aggCallSubstCols? (es : List Expr) (c : AggCall) : Option AggCall :=
  if !c.distinct || c.fn.argument.isSome then
    match ProjectionLaws.remapSortKeys es c.order with
    | some ord' =>
      some { fn := aggFnSubstCols es c.fn
             distinct := c.distinct
             filter := c.filter.mapExpr (Expr.substCols es)
             order := ord' }
    | none => none
  else none

/-- Substitute column references in a `Grouping` (with `sets = none`) through projection `es`. -/
def groupingSubstCols? (es : List Expr) (spec : Grouping) : Option Grouping :=
  if spec.sets.isNone then
    match spec.calls.mapM (aggCallSubstCols? es) with
    | some calls' => some { keys := spec.keys.map (Expr.substCols es), sets := none, calls := calls' }
    | none => none
  else none

private theorem atCol_append_lt {r d : Row} {c : Nat} (h : c < r.length) :
    Row.atCol (r ++ d) c = Row.atCol r c := by
  simp [Row.atCol, List.getElem?_append_left h]

private theorem atCol_append_ge {r d : Row} {w c : Nat} (hr : r.length = w) (h : w ≤ c) :
    Row.atCol (r ++ d) c = Row.atCol d (c - w) := by
  subst hr
  simp [Row.atCol, List.getElem?_append_right h]

theorem exprAllColsLt_eval {w : Nat} {e : Expr} (he : exprAllColsLt w e = true)
    {r d : Row} (hr : r.length = w) :
    e.eval (r ++ d) = e.eval r := by
  induction e with
  | col c =>
    simp only [exprAllColsLt, decide_eq_true_eq] at he
    exact atCol_append_lt (hr.symm ▸ he)
  | lit _ => rfl
  | abs a ih =>
    simp only [Expr.eval, ih he]
  | add a b iha ihb =>
    simp only [exprAllColsLt, Bool.and_eq_true] at he
    simp only [Expr.eval, iha he.1, ihb he.2]
  | mul a b iha ihb =>
    simp only [exprAllColsLt, Bool.and_eq_true] at he
    simp only [Expr.eval, iha he.1, ihb he.2]
  | call op a b iha ihb =>
    simp only [exprAllColsLt, Bool.and_eq_true] at he
    simp only [Expr.eval, iha he.1, ihb he.2]

theorem exprAllColsGe_shift_eval {wOld wNew : Nat} {e : Expr} (he : exprAllColsGe wOld e = true)
    {r g d : Row} (hr : r.length = wOld) (hg : g.length = wNew) :
    (exprShiftRight wOld wNew e).eval (g ++ d) = e.eval (r ++ d) := by
  induction e with
  | col c =>
    simp only [exprAllColsGe, decide_eq_true_eq] at he
    simp only [exprShiftRight, Expr.eval]
    rw [atCol_append_ge hr he, atCol_append_ge hg (Nat.le_add_right wNew (c - wOld)),
      Nat.add_sub_cancel_left]
  | lit _ => rfl
  | abs a ih =>
    simp only [exprShiftRight, Expr.eval, ih he]
  | add a b iha ihb =>
    simp only [exprAllColsGe, Bool.and_eq_true] at he
    simp only [exprShiftRight, Expr.eval, iha he.1, ihb he.2]
  | mul a b iha ihb =>
    simp only [exprAllColsGe, Bool.and_eq_true] at he
    simp only [exprShiftRight, Expr.eval, iha he.1, ihb he.2]
  | call op a b iha ihb =>
    simp only [exprAllColsGe, Bool.and_eq_true] at he
    simp only [exprShiftRight, Expr.eval, iha he.1, ihb he.2]

theorem predAllColsLt_eval {w : Nat} {p : Pred} (hp : predAllColsLt w p = true)
    {r d : Row} (hr : r.length = w) :
    p.eval (r ++ d) = p.eval r := by
  induction p with
  | const _ | unknown => rfl
  | isNull a =>
    simp only [Pred.eval, exprAllColsLt_eval hp hr]
  | neg q ih =>
    simp only [Pred.eval, ih hp]
  | and a b iha ihb | or a b iha ihb =>
    simp only [predAllColsLt, Bool.and_eq_true] at hp
    simp only [Pred.eval, iha hp.1, ihb hp.2]
  | eq a b | notDistinct a b | gt a b =>
    simp only [predAllColsLt, Bool.and_eq_true] at hp
    simp only [Pred.eval, exprAllColsLt_eval hp.1 hr, exprAllColsLt_eval hp.2 hr]

theorem predAllColsLt_test {w : Nat} {p : Pred} (hp : predAllColsLt w p = true)
    {r d : Row} (hr : r.length = w) :
    test p (r ++ d) = test p r :=
  congrArg Truth.accept (predAllColsLt_eval hp hr)

theorem predAllColsGe_shift_eval {wOld wNew : Nat} {p : Pred} (hp : predAllColsGe wOld p = true)
    {r g d : Row} (hr : r.length = wOld) (hg : g.length = wNew) :
    (predShiftRight wOld wNew p).eval (g ++ d) = p.eval (r ++ d) := by
  induction p with
  | const _ | unknown => rfl
  | isNull a =>
    simp only [predShiftRight, Pred.mapExpr, Pred.eval, exprAllColsGe_shift_eval hp hr hg]
  | neg q ih =>
    simp only [predShiftRight, Pred.mapExpr, Pred.eval] at ih ⊢
    rw [ih hp]
  | and a b iha ihb | or a b iha ihb =>
    simp only [predAllColsGe, Bool.and_eq_true] at hp
    simp only [predShiftRight, Pred.mapExpr, Pred.eval] at iha ihb ⊢
    rw [iha hp.1, ihb hp.2]
  | eq a b | notDistinct a b | gt a b =>
    simp only [predAllColsGe, Bool.and_eq_true] at hp
    simp only [predShiftRight, Pred.mapExpr, Pred.eval,
      exprAllColsGe_shift_eval hp.1 hr hg, exprAllColsGe_shift_eval hp.2 hr hg]

theorem predAllColsGe_shift_test {wOld wNew : Nat} {p : Pred} (hp : predAllColsGe wOld p = true)
    {r g d : Row} (hr : r.length = wOld) (hg : g.length = wNew) :
    test (predShiftRight wOld wNew p) (g ++ d) = test p (r ++ d) :=
  congrArg Truth.accept (predAllColsGe_shift_eval hp hr hg)

private theorem list_any_congr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem distinctBy_map_comm (f : Row → Row) (eq₁ eq₂ : Row → Row → Bool)
    (hcomm : ∀ a b, eq₂ (f a) (f b) = eq₁ a b) (xs : Table) :
    distinctBy eq₂ (xs.map f) = (distinctBy eq₁ xs).map f := by
  unfold distinctBy
  suffices h : ∀ (ys acc : Table),
      (ys.map f).foldl (fun seen r => if seen.any (eq₂ r) then seen else seen ++ [r]) (acc.map f) =
      (ys.foldl (fun seen r => if seen.any (eq₁ r) then seen else seen ++ [r]) acc).map f from
    h xs []
  intro ys
  induction ys with
  | nil => intro acc; rfl
  | cons y ys ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, List.any_map]
    have hany : (acc.any (eq₂ (f y) ∘ f)) = acc.any (eq₁ y) :=
      list_any_congr fun s _ => hcomm y s
    rw [hany]
    cases acc.any (eq₁ y) with
    | true => exact ih acc
    | false =>
      have happ : acc.map f ++ [f y] = (acc ++ [y]).map f := by simp
      rw [happ]
      exact ih (acc ++ [y])

private theorem numbers_map_eq {f : Row → Row} {xs : Table} {e e' : Expr}
    (he : ∀ r ∈ xs, e.eval (f r) = e'.eval r) :
    numbers e (xs.map f) = numbers e' xs := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have htail := ih (fun x hx => he x (by simp [hx]))
    simp only [numbers] at htail ⊢
    simp only [List.map_cons, List.filterMap_cons, he r (by simp), htail]

private theorem present_map_length_eq {f : Row → Row} {xs : Table} {e e' : Expr}
    (he : ∀ r ∈ xs, e.eval (f r) = e'.eval r) :
    (present e (xs.map f)).length = (present e' xs).length := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have htail := ih (fun x hx => he x (by simp [hx]))
    simp only [present] at htail ⊢
    simp only [List.map_cons, List.filter_cons, he r (by simp)]
    cases (e'.eval r != .null) <;> simp [htail]

private theorem aggFn_eval_map_eq {fn fn' : Aggregate} {f : Row → Row} {xs : Table}
    (h : match fn, fn' with
      | .count, .count => True
      | .countExpr e, .countExpr e' | .sum e, .sum e' | .avg e, .avg e'
      | .min e, .min e' | .max e, .max e' => ∀ r ∈ xs, e.eval (f r) = e'.eval r
      | _, _ => False) :
    fn.eval (xs.map f) = fn'.eval xs := by
  cases fn <;> cases fn' <;> simp only at h
  · simp [Aggregate.eval, SummonDB.count]
  · simp [Aggregate.eval, SummonDB.count, present_map_length_eq h]
  · simp [Aggregate.eval, numbers_map_eq h]
  · simp [Aggregate.eval, SummonDB.avg, numbers_map_eq h]
  · simp [Aggregate.eval, numbers_map_eq h]
  · simp [Aggregate.eval, numbers_map_eq h]

private theorem orderRows_map_comm_on {f : Row → Row} {ks₁ ks₂ : List SortKey} {xs : Table}
    (hemp : ks₁.isEmpty = ks₂.isEmpty)
    (hcmp : ∀ a ∈ xs, ∀ b ∈ xs, compareRows (f a) (f b) ks₂ = compareRows a b ks₁) :
    orderRows ks₂ (xs.map f) = (orderRows ks₁ xs).map f := by
  unfold orderRows
  rw [← hemp]
  split
  · rfl
  · let Sub := { r : Row // r ∈ xs }
    let leSub : Sub → Sub → Bool := fun a b => compareRows a.val b.val ks₁ != .gt
    let le₁ : Row → Row → Bool := fun a b => compareRows a b ks₁ != .gt
    let le₂ : Row → Row → Bool := fun a b => compareRows a b ks₂ != .gt
    have h1 : (xs.attach.mergeSort leSub).map Subtype.val = xs.mergeSort le₁ := by
      rw [List.mergeSort_map_comm Subtype.val leSub le₁ (fun _ _ => rfl), List.map_attach_eq_pmap]
      simp
    have h2 : (xs.attach.mergeSort leSub).map (fun x => f x.val) = (xs.map f).mergeSort le₂ := by
      have hcomm : ∀ a b : Sub, le₂ (f a.val) (f b.val) = leSub a b := fun a b => by
        simp only [le₂, leSub, hcmp a.val a.property b.val b.property]
      rw [List.mergeSort_map_comm (fun x : Sub => f x.val) leSub le₂ hcomm]
      have hmap : xs.attach.map (fun x : Sub => f x.val) = xs.map f := by
        have hcomp : (xs.attach.map Subtype.val).map f = xs.attach.map (fun x : Sub => f x.val) := by
          rw [List.map_map]; rfl
        rw [← hcomp, List.map_attach_eq_pmap]
        simp
      rw [hmap]
    rw [← h2, ← h1, List.map_map]
    rfl

theorem aggCallAllColsLt_run_map_append {w : Nat} {call : AggCall}
    (hcall : aggCallAllColsLt w call = true) {xs : Table} (hlen : ∀ r ∈ xs, r.length = w)
    (d : Row) :
    call.run (xs.map (· ++ d)) = call.run xs := by
  simp only [aggCallAllColsLt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcall
  rcases hcall with ⟨⟨hfn, hflt⟩, hord⟩
  unfold AggCall.run
  have hfilt : (xs.map (· ++ d)).filter (test call.filter) = (xs.filter (test call.filter)).map (· ++ d) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro r hr
    exact predAllColsLt_test hflt (hlen r hr)
  have hord_eq :
      orderRows call.order ((xs.filter (test call.filter)).map (· ++ d)) =
      (orderRows call.order (xs.filter (test call.filter))).map (· ++ d) := by
    apply orderRows_map_comm_on rfl
    intro a ha b hb
    have ha' := hlen a (List.mem_filter.mp ha).1
    have hb' := hlen b (List.mem_filter.mp hb).1
    have hcmp_go : ∀ (ord : List SortKey), (∀ sk ∈ ord, sk.col < w) →
        compareRows (a ++ d) (b ++ d) ord = compareRows a b ord := by
      intro ord
      induction ord with
      | nil => intro _; rfl
      | cons k ks ih =>
        intro hkord
        have hk : k.col < w := hkord k (by simp)
        have hatA : Row.atCol (a ++ d) k.col = Row.atCol a k.col := atCol_append_lt (ha'.symm ▸ hk)
        have hatB : Row.atCol (b ++ d) k.col = Row.atCol b k.col := atCol_append_lt (hb'.symm ▸ hk)
        have hkcmp : k.compareRows (a ++ d) (b ++ d) = k.compareRows a b := by
          simp only [SortKey.compareRows, hatA, hatB]
        simp only [compareRows, hkcmp, ih (fun sk hsk => hkord sk (by simp [hsk]))]
    exact hcmp_go call.order hord
  rw [hfilt, hord_eq]
  set rows := orderRows call.order (xs.filter (test call.filter))
  have hrows_len : ∀ r ∈ rows, r.length = w := fun r hr =>
    hlen r (List.mem_filter.mp ((orderRows_perm _ _).subset hr)).1
  have huniq :
      (if call.distinct then
        distinctBy (fun a b => match call.fn.argument with
          | none => a == b
          | some e => e.eval a == e.eval b) (rows.map (· ++ d))
      else rows.map (· ++ d)) =
      (if call.distinct then
        distinctBy (fun a b => match call.fn.argument with
          | none => a == b
          | some e => e.eval a == e.eval b) rows
      else rows).map (· ++ d) := by
    cases hd : call.distinct with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases harg : call.fn.argument with
      | none =>
        exact distinctBy_map_comm (· ++ d) (fun a b => a == b) (fun a b => a == b)
          (fun a b => by simp) rows
      | some e =>
        have heLt : exprAllColsLt w e = true := by
          cases hfn_c : call.fn <;> simp [Aggregate.argument, hfn_c] at harg
          all_goals subst harg; simpa [aggFnAllColsLt, hfn_c] using hfn
        suffices hsub : ∀ (ys acc : Table),
            (∀ r ∈ ys, r.length = w) → (∀ r ∈ acc, r.length = w) →
            (ys.map (· ++ d)).foldl
              (fun seen r => if seen.any (fun s => e.eval r == e.eval s) then seen else seen ++ [r])
              (acc.map (· ++ d)) =
            (ys.foldl
              (fun seen r => if seen.any (fun s => e.eval r == e.eval s) then seen else seen ++ [r])
              acc).map (· ++ d) by
          exact hsub rows [] hrows_len (fun _ h => nomatch h)
        intro ys
        induction ys with
        | nil => intro _ _ _; rfl
        | cons y ys ih =>
          intro acc hys hacc
          have hyl : y.length = w := hys y (by simp)
          simp only [List.map_cons, List.foldl_cons, List.any_map]
          have hany :
              acc.any ((fun s => e.eval (y ++ d) == e.eval s) ∘ (· ++ d)) =
              acc.any (fun s => e.eval y == e.eval s) :=
            list_any_congr fun s hs => by
              simp only [Function.comp_def, exprAllColsLt_eval heLt hyl,
                exprAllColsLt_eval heLt (hacc s hs)]
          rw [hany]
          cases acc.any (fun s => e.eval y == e.eval s) with
          | true => exact ih acc (fun r hr => hys r (by simp [hr])) hacc
          | false =>
            have happ : acc.map (· ++ d) ++ [y ++ d] = (acc ++ [y]).map (· ++ d) := by simp
            rw [happ]
            exact ih (acc ++ [y]) (fun r hr => hys r (by simp [hr])) (fun r hr => by
              rcases List.mem_append.mp hr with h1 | h2
              · exact hacc r h1
              · simp only [List.mem_singleton] at h2; subst h2; exact hyl)
  change ((call.fn.eval (if call.distinct then
      distinctBy (fun a b => match call.fn.argument with
        | none => a == b
        | some e => e.eval a == e.eval b) (rows.map (· ++ d))
      else rows.map (· ++ d))).map Cell.num).getD .null =
    ((call.fn.eval (if call.distinct then
      distinctBy (fun a b => match call.fn.argument with
        | none => a == b
        | some e => e.eval a == e.eval b) rows
      else rows)).map Cell.num).getD .null
  rw [huniq]
  have hsub_len : ∀ r ∈ (if call.distinct then
        distinctBy (fun a b => match call.fn.argument with
          | none => a == b
          | some e => e.eval a == e.eval b) rows
      else rows), r.length = w := by
    intro r hr
    cases hd : call.distinct with
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hr
      exact hrows_len r hr
    | true =>
      simp only [hd, ↓reduceIte] at hr
      have hsub : ∀ (eqFn : Row → Row → Bool) (ys acc : Table),
          (∀ x ∈ ys, x.length = w) → (∀ x ∈ acc, x.length = w) →
          ∀ x ∈ ys.foldl (fun seen r => if seen.any (eqFn r) then seen else seen ++ [r]) acc, x.length = w := by
        intro eqFn ys
        induction ys with
        | nil => intro acc _ hacc x hx; exact hacc x hx
        | cons y ys ih =>
          intro acc hys hacc x hx
          simp only [List.foldl_cons] at hx
          split at hx
          · exact ih acc (fun z hz => hys z (by simp [hz])) hacc x hx
          · exact ih (acc ++ [y]) (fun z hz => hys z (by simp [hz])) (fun z hz => by
              rcases List.mem_append.mp hz with h1 | h2
              · exact hacc z h1
              · simp only [List.mem_singleton] at h2; subst h2; exact hys z (by simp)) x hx
      exact hsub _ rows [] hrows_len (fun _ h => nomatch h) r hr
  congr 1
  congr 1
  apply aggFn_eval_map_eq
  rcases call with ⟨fn, dist, flt, ord⟩
  cases fn with
  | count => trivial
  | countExpr e | sum e | avg e | min e | max e =>
    intro r hr
    exact exprAllColsLt_eval hfn (hsub_len r hr)

theorem aggCallSubstCols?_run {es : List Expr} {c c' : AggCall}
    (hc : aggCallSubstCols? es c = some c') (t : Table) :
    c.run (t.map (project es)) = c'.run t := by
  unfold aggCallSubstCols? at hc
  split at hc
  · next hdist =>
    cases hord : ProjectionLaws.remapSortKeys es c.order with
    | none => simp [hord] at hc
    | some ord' =>
      simp only [hord, Option.some.injEq] at hc
      subst hc
      unfold AggCall.run
      have hfilt : (t.map (project es)).filter (test c.filter) =
          (t.filter (test (c.filter.mapExpr (Expr.substCols es)))).map (project es) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro r _
        exact (congrArg Truth.accept (Pred.map_eval (Expr.substCols es) r (project es r)
          (Expr.subst_eval es r) c.filter)).symm
      rw [hfilt, ← ProjectionLaws.project_orderRows_comm es c.order ord'
        (ProjectionLaws.remapSortKeys_isEmpty hord)
        (ProjectionLaws.remapSortKeys_compareRows hord)]
      set rows := orderRows ord' (t.filter (test (c.filter.mapExpr (Expr.substCols es))))
      have huniq :
          (if c.distinct then
            distinctBy (fun a b => match c.fn.argument with
              | none => a == b
              | some e => e.eval a == e.eval b) (rows.map (project es))
          else rows.map (project es)) =
          (if c.distinct then
            distinctBy (fun a b => match (aggFnSubstCols es c.fn).argument with
              | none => a == b
              | some e => e.eval a == e.eval b) rows
          else rows).map (project es) := by
        cases hd : c.distinct with
        | false => rfl
        | true =>
          simp only [hd, Bool.not_true, Bool.false_or] at hdist
          cases harg : c.fn.argument with
          | none => simp [harg] at hdist
          | some e =>
            have harg' : (aggFnSubstCols es c.fn).argument = some (e.substCols es) := by
              cases hfn_c : c.fn <;> simp [Aggregate.argument, hfn_c] at harg
              all_goals subst harg; simp [aggFnSubstCols, Aggregate.argument]
            simp only [harg']
            exact distinctBy_map_comm (project es)
              (fun a b => (e.substCols es).eval a == (e.substCols es).eval b)
              (fun a b => e.eval a == e.eval b)
              (fun a b => by simp [Expr.subst_eval]) rows
      change ((c.fn.eval (if c.distinct then
          distinctBy (fun a b => match c.fn.argument with
            | none => a == b
            | some e => e.eval a == e.eval b) (rows.map (project es))
          else rows.map (project es))).map Cell.num).getD .null =
        (((aggFnSubstCols es c.fn).eval (if c.distinct then
          distinctBy (fun a b => match (aggFnSubstCols es c.fn).argument with
            | none => a == b
            | some e => e.eval a == e.eval b) rows
          else rows)).map Cell.num).getD .null
      rw [huniq]
      congr 1; congr 1
      apply aggFn_eval_map_eq
      cases c.fn with
      | count => trivial
      | countExpr e | sum e | avg e | min e | max e =>
        intro r _; exact (Expr.subst_eval es r e).symm
  · cases hc

private theorem grouping_run_none_nonempty_eq (spec : Grouping)
    (hsets : spec.sets = none) (hne : spec.keys ≠ []) (t : Table) :
    spec.run t =
      (t.map (project spec.keys)).eraseDups.map fun k =>
        k ++ spec.calls.map fun a => a.run (t.filter fun r => project spec.keys r == k) := by
  have hlen : spec.keys.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  have hrange : (List.range spec.keys.length).isEmpty = false := by
    cases h : spec.keys.length with
    | zero => exact absurd h hlen
    | succ n => simp [List.range_succ]
  have hzip : ∀ r : Row,
      ((project spec.keys r).zipIdx.map fun (x, i) =>
        if (List.range spec.keys.length).contains i then x else Cell.null) =
      project spec.keys r := fun r => by
    apply List.ext_getElem
    · simp [project]
    · intro i hi1 hi2
      have hlt : i < spec.keys.length := by simpa [project] using hi2
      simp [List.contains_iff_mem, List.mem_range, hlt]
  unfold Grouping.run
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hrange, Bool.false_eq_true, ↓reduceIte, hzip]

theorem groupingSubstCols?_run {es : List Expr} {spec spec' : Grouping}
    (hne : spec.keys ≠ [])
    (h : groupingSubstCols? es spec = some spec') (t : Table) :
    spec.run (t.map (project es)) = spec'.run t := by
  unfold groupingSubstCols? at h
  split at h
  · next hsets =>
    have hsets' : spec.sets = none := Option.isNone_iff_eq_none.mp hsets
    cases hcalls : spec.calls.mapM (aggCallSubstCols? es) with
    | none => simp [hcalls] at h
    | some calls' =>
      simp only [hcalls, Option.some.injEq] at h
      subst h
      have hne' : spec.keys.map (Expr.substCols es) ≠ [] := by
        intro hemp; exact hne (List.map_eq_nil_iff.mp hemp)
      rw [grouping_run_none_nonempty_eq spec hsets' hne (t.map (project es)),
          grouping_run_none_nonempty_eq _ rfl hne' t]
      have hkeys : (t.map (project es)).map (project spec.keys) =
          t.map (project (spec.keys.map (Expr.substCols es))) :=
        ProjectionLaws.project_comp es spec.keys t
      rw [hkeys]
      apply List.map_congr_left
      intro k _
      congr 1
      have hfilt : (t.map (project es)).filter (fun r => project spec.keys r == k) =
          (t.filter (fun r => project (spec.keys.map (Expr.substCols es)) r == k)).map (project es) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro r _
        have hp : project spec.keys (project es r) =
            project (spec.keys.map (Expr.substCols es)) r := by
          have := congrArg List.head? (ProjectionLaws.project_comp es spec.keys [r])
          simpa using this
        simp [Function.comp_def, hp]
      rw [hfilt]
      clear hkeys hfilt hne hne' hsets hsets'
      suffices hcalls_eq : ∀ (cs cs' : List AggCall) (u : Table),
          cs.mapM (aggCallSubstCols? es) = some cs' →
          cs.map (fun a => a.run (u.map (project es))) = cs'.map (fun a => a.run u) from
        hcalls_eq spec.calls calls' _ hcalls
      intro cs
      induction cs with
      | nil =>
        intro cs' _ hm
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
        subst hm; rfl
      | cons c cs ih =>
        intro cs' u hm
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hm
        cases hc : aggCallSubstCols? es c with
        | none => simp [hc] at hm
        | some c' =>
          cases hcs : cs.mapM (aggCallSubstCols? es) with
          | none => simp [hc, hcs] at hm
          | some rest =>
            rw [hc, hcs] at hm
            cases hm
            simp only [List.map_cons, List.cons.injEq]
            exact ⟨aggCallSubstCols?_run hc u, ih rest u hcs⟩
  · cases h

/-! ## 2. Predicate Decomposition for `R ⋈_{rFk = dPk} D` -/

/-- Conjoin a list of predicates into a single predicate. -/
def conjoinPreds : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (conjoinPreds ps)

theorem test_conjoinPreds (ps : List Pred) (r : Row) :
    test (conjoinPreds ps) r = ps.all (fun p => test p r) := by
  induction ps with
  | nil => simp [conjoinPreds, test, Pred.eval, Truth.accept]
  | cons p ps ih =>
    cases ps with
    | nil => simp [conjoinPreds]
    | cons q qs =>
      simp only [conjoinPreds, test_and, List.all_cons] at ih ⊢
      rw [ih]

theorem test_splitConjuncts (p : Pred) (r : Row) :
    test p r = (splitConjuncts p).all (fun c => test c r) := by
  induction p with
  | and a b iha ihb =>
    simp only [splitConjuncts, test_and, List.all_append, iha, ihb]
  | _ => simp [splitConjuncts]

/-- Match an equi-join conjunct equating a left column `rFk < wR` to a right strict-key column
    `wR + dPk` where `[dPk] ∈ dKeys`. -/
def matchDimKeyEq (wR : Nat) (dKeys : KeySet) : Pred → Option (Nat × Nat)
  | .eq (.col a) (.col b) =>
    if decide (a < wR) && decide (wR ≤ b) && dKeys.contains [b - wR] then
      some (a, b - wR)
    else if decide (b < wR) && decide (wR ≤ a) && dKeys.contains [a - wR] then
      some (b, a - wR)
    else none
  | _ => none

theorem matchDimKeyEq_sound {wR rFk dPk : Nat} {dKeys : KeySet} {c : Pred}
    (h : matchDimKeyEq wR dKeys c = some (rFk, dPk)) :
    rFk < wR ∧ [dPk] ∈ dKeys ∧
      (∀ r d : Row, r.length = wR →
        test c (r ++ d) = test (.eq (.col rFk) (.col (wR + dPk))) (r ++ d)) := by
  cases c with
  | eq e1 e2 =>
    cases e1 with
    | col a =>
      cases e2 with
      | col b =>
        simp only [matchDimKeyEq] at h
        split at h
        · next hc1 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc1
          injection h with hp; injection hp with h1 h2
          subst h1; subst h2
          refine ⟨hc1.1.1, hc1.2, fun r d _ => ?_⟩
          rw [Nat.add_sub_of_le hc1.1.2]
        · split at h
          · next hc2 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc2
            injection h with hp; injection hp with h1 h2
            subst h1; subst h2
            refine ⟨hc2.1.1, hc2.2, fun r d _ => ?_⟩
            rw [Nat.add_sub_of_le hc2.1.2]
            exact test_eq_comm _ _ _
          · cases h
      | _ => simp [matchDimKeyEq] at h
    | _ => simp [matchDimKeyEq] at h
  | _ => simp [matchDimKeyEq] at h

/-- Split conjuncts of `p` into `(rFk, dPk, pR?, pD?)`, locating an equi-join conjunct
    `rFk = wR + dPk` (with `[dPk] ∈ dKeys`) and partitioning all remaining conjuncts into
    `R`-only (`< wR`) and `D`-only (`≥ wR`) predicates. -/
def extractJoinKeyEq (wR : Nat) (dKeys : KeySet) (p : Pred) :
    Option (Nat × Nat × Option Pred × Option Pred) :=
  let cs := splitConjuncts p
  match cs.findSome? (fun c => (matchDimKeyEq wR dKeys c).map fun kd => (c, kd)) with
  | none => none
  | some (keyConj, (rFk, dPk)) =>
    let rest := cs.filter (fun c => c != keyConj)
    let ok := rest.all (fun c => predAllColsLt wR c || predAllColsGe wR c)
    if !ok then none
    else
      let rConjs := rest.filter (predAllColsLt wR)
      let dConjs := rest.filter (fun c => !predAllColsLt wR c && predAllColsGe wR c)
      some (rFk, dPk,
        if rConjs.isEmpty then none else some (conjoinPreds rConjs),
        if dConjs.isEmpty then none else some (conjoinPreds dConjs))

private theorem predAllColsLt_conjoinPreds {w : Nat} {ps : List Pred}
    (h : ∀ p ∈ ps, predAllColsLt w p = true) :
    predAllColsLt w (conjoinPreds ps) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (by simp)
    | cons q qs =>
      simp only [conjoinPreds, predAllColsLt, Bool.and_eq_true]
      exact ⟨h p (by simp), ih (fun x hx => h x (by simp [hx]))⟩

private theorem predAllColsGe_conjoinPreds {w : Nat} {ps : List Pred}
    (h : ∀ p ∈ ps, predAllColsGe w p = true) :
    predAllColsGe w (conjoinPreds ps) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (by simp)
    | cons q qs =>
      simp only [conjoinPreds, predAllColsGe, Bool.and_eq_true]
      exact ⟨h p (by simp), ih (fun x hx => h x (by simp [hx]))⟩

theorem extractJoinKeyEq_sound {wR rFk dPk : Nat} {dKeys : KeySet} {p : Pred}
    {pR? pD? : Option Pred}
    (h : extractJoinKeyEq wR dKeys p = some (rFk, dPk, pR?, pD?)) :
    rFk < wR ∧ [dPk] ∈ dKeys ∧
    (∀ pR, pR? = some pR → predAllColsLt wR pR = true) ∧
    (∀ pD, pD? = some pD → predAllColsGe wR pD = true) ∧
    (∀ r d : Row, r.length = wR →
      test p (r ++ d) =
        (test (pR?.getD (.const true)) r &&
         test (.eq (.col rFk) (.col (wR + dPk))) (r ++ d) &&
         test (pD?.getD (.const true)) (r ++ d))) := by
  unfold extractJoinKeyEq at h
  dsimp only at h
  cases hf : (splitConjuncts p).findSome? (fun c => (matchDimKeyEq wR dKeys c).map fun kd => (c, kd)) with
  | none => simp [hf] at h
  | some found =>
    rcases found with ⟨keyConj, ⟨rFk', dPk'⟩⟩
    rw [hf] at h
    dsimp only at h
    rcases List.findSome?_eq_some_iff.mp hf with ⟨_, c0, _, hcs_eq, hmap, _⟩
    have hc0_mem : c0 ∈ splitConjuncts p := by rw [hcs_eq]; simp
    cases hm : matchDimKeyEq wR dKeys c0 with
    | none => simp [hm] at hmap
    | some kd =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨rfl, rfl⟩
      split at h
      · cases h
      · next hok_not =>
        have hok : ((splitConjuncts p).filter (fun c => c != keyConj)).all
            (fun c => predAllColsLt wR c || predAllColsGe wR c) = true := by
          cases hb : ((splitConjuncts p).filter (fun c => c != keyConj)).all
            (fun c => predAllColsLt wR c || predAllColsGe wR c)
          · exfalso; exact hok_not (by simp [hb])
          · rfl
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, hpR_eq, hpD_eq⟩
        obtain ⟨hrFk, hdPk, hc0_test⟩ := matchDimKeyEq_sound hm
        set rest := (splitConjuncts p).filter (fun c => c != keyConj)
        set rConjs := rest.filter (predAllColsLt wR)
        set dConjs := rest.filter (fun c => !predAllColsLt wR c && predAllColsGe wR c)
        have hpR_lt : ∀ pR, pR? = some pR → predAllColsLt wR pR = true := by
          intro pR hpR
          rw [← hpR_eq] at hpR
          split at hpR
          · cases hpR
          · injection hpR with heq; subst heq
            exact predAllColsLt_conjoinPreds fun c hc => (List.mem_filter.mp hc).2
        have hpD_ge : ∀ pD, pD? = some pD → predAllColsGe wR pD = true := by
          intro pD hpD
          rw [← hpD_eq] at hpD
          split at hpD
          · cases hpD
          · injection hpD with heq; subst heq
            exact predAllColsGe_conjoinPreds fun c hc =>
              (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hc).2).2
        refine ⟨hrFk, hdPk, hpR_lt, hpD_ge, fun r d hr => ?_⟩
        have htest_pR : test (pR?.getD (.const true)) r = rConjs.all (fun c => test c r) := by
          rw [← hpR_eq]
          cases hemp : rConjs.isEmpty with
          | true =>
            have hnil : rConjs = [] := List.isEmpty_iff.mp hemp
            simp [hnil, test, Pred.eval, Truth.accept]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
            exact test_conjoinPreds rConjs r
        have htest_pD : test (pD?.getD (.const true)) (r ++ d) =
            dConjs.all (fun c => test c (r ++ d)) := by
          rw [← hpD_eq]
          cases hemp : dConjs.isEmpty with
          | true =>
            have hnil : dConjs = [] := List.isEmpty_iff.mp hemp
            simp [hnil, test, Pred.eval, Truth.accept]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
            exact test_conjoinPreds dConjs (r ++ d)
        rw [test_splitConjuncts, htest_pR, htest_pD, ← hc0_test r d hr]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, List.all_eq_true]
        constructor
        · intro hall
          refine ⟨⟨?_, hall keyConj hc0_mem⟩, ?_⟩
          · intro c hc
            have hmem := List.mem_filter.mp hc
            have hc_rest := List.mem_filter.mp hmem.1
            rw [← predAllColsLt_test hmem.2 hr]
            exact hall c hc_rest.1
          · intro c hc
            have hc_rest := List.mem_filter.mp (List.mem_filter.mp hc).1
            exact hall c hc_rest.1
        · rintro ⟨⟨hR, hc0⟩, hD⟩ c hc
          by_cases hceq : c = keyConj
          · subst hceq; exact hc0
          · have hc_rest : c ∈ rest := List.mem_filter.mpr ⟨hc, bne_iff_ne.mpr hceq⟩
            have hside := List.all_eq_true.mp hok c hc_rest
            cases hlt : predAllColsLt wR c with
            | true =>
              rw [predAllColsLt_test hlt hr]
              exact hR c (List.mem_filter.mpr ⟨hc_rest, hlt⟩)
            | false =>
              have hge : predAllColsGe wR c = true := by simpa [hlt] using hside
              exact hD c (List.mem_filter.mpr ⟨hc_rest, by simp [hlt, hge]⟩)

/-! ## 3. Core Exact List-Equality Theorem for `R ⋈ D` -/

private theorem eraseDups_loop_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) : ∀ (xs acc : List α),
    (∀ a ∈ xs ++ acc, ∀ b ∈ xs ++ acc, f a = f b → a = b) →
    List.eraseDups.loop (xs.map f) (acc.map f) = (List.eraseDups.loop xs acc).map f
  | [], acc, _ => by simp [List.eraseDups.loop, List.map_reverse]
  | a :: xs, acc, hinj => by
    simp only [List.map_cons, List.eraseDups.loop]
    have helem : (acc.map f).elem (f a) = acc.elem a := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.elem_iff, List.mem_map]
      constructor
      · rintro ⟨b, hb, hfab⟩
        have hba := hinj b (by simp [hb]) a (by simp) hfab
        exact hba ▸ hb
      · intro ha; exact ⟨a, ha, rfl⟩
    rw [helem]
    cases acc.elem a with
    | true =>
      exact eraseDups_loop_map_inj f xs acc (fun x hx y hy =>
        hinj x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto))
    | false =>
      have hcons : f a :: acc.map f = (a :: acc).map f := rfl
      rw [hcons]
      exact eraseDups_loop_map_inj f xs (a :: acc) (fun x hx y hy =>
        hinj x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto))

private theorem eraseDups_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (xs : List α)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).eraseDups = xs.eraseDups.map f :=
  eraseDups_loop_map_inj f xs [] (by simpa using hinj)

private theorem filter_strictKey_eq {D : Table} {dPk : Nat} (hPK : StrictKey D [dPk])
    (predD : Row → Bool) (v : Cell) :
    (D.filter fun d => v != .null && (Row.atCol d dPk == v) && predD d) =
    match (if v == .null then none else D.find? fun d => Row.atCol d dPk == v && predD d) with
    | none => []
    | some d₀ => [d₀] := by
  by_cases hv : v = .null
  · subst hv
    simp
  · have hbeq : (v == .null) = false := beq_false_of_ne hv
    have hbne : (v != .null) = true := bne_iff_ne.mpr hv
    simp only [hbeq, hbne, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    induction D with
    | nil => simp
    | cons d ds ih =>
      rw [StrictKey, List.map_cons, List.nodup_cons] at hPK
      simp only [List.filter_cons, List.find?_cons]
      cases hcond : (Row.atCol d dPk == v && predD d) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hPK.2
      | true =>
        simp only [↓reduceIte, List.cons.injEq, true_and]
        have hdv : Row.atCol d dPk = v := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).1
        rw [List.filter_eq_nil_iff]
        intro d' hd' hcond'
        have hd'v : Row.atCol d' dPk = v := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond').1
        exact hPK.1 (List.mem_map.mpr ⟨d', hd', by simp [hdv, hd'v]⟩)

private theorem test_eq_cols_iff {r d : Row} {wR rFk dPk : Nat}
    (hr : r.length = wR) (hrFk : rFk < wR) :
    test (.eq (.col rFk) (.col (wR + dPk))) (r ++ d) =
      (Row.atCol r rFk != .null && (Row.atCol d dPk == Row.atCol r rFk)) := by
  have h1 : Row.atCol (r ++ d) rFk = Row.atCol r rFk := atCol_append_lt (hr.symm ▸ hrFk)
  have h2 : Row.atCol (r ++ d) (wR + dPk) = Row.atCol d dPk := by
    rw [atCol_append_ge hr (Nat.le_add_right wR dPk), Nat.add_sub_cancel_left]
  have hspec := Pred.eq_spec (r ++ d) (.col rFk) (.col (wR + dPk))
  simp only [Expr.eval, h1, h2] at hspec
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro ht
    cases hv : (Pred.eq (.col rFk) (.col (wR + dPk))).eval (r ++ d) with
    | none => simp [test, hv, Truth.accept] at ht
    | some b =>
      cases b with
      | false => simp [test, hv, Truth.accept] at ht
      | true =>
        obtain ⟨hnn, heq⟩ := hspec.mp hv
        exact ⟨hnn, heq.symm⟩
  · rintro ⟨hnn, heq⟩
    simp [test, hspec.mpr ⟨hnn, heq.symm⟩, Truth.accept]

/-! ## 2b. Functional-Dependency Closure & Key-Derived Scan FDs -/

/-- Bounded fixed-point closure of columns functionally determined by `cols` under `fds`. -/
def fdClosure (fds : FDSet) (cols : List Nat) : Nat → List Nat
  | 0 => cols
  | k + 1 =>
    let added := fds.filterMap fun fd =>
      if fd.lhs.all cols.contains && !cols.contains fd.rhs then some fd.rhs else none
    if added.isEmpty then cols
    else fdClosure fds (cols ++ added).eraseDups k

theorem fdClosure_sound {fds : FDSet} {t : Table} (hfds : fds.holds t)
    {r₁ r₂ : Row} (hr₁ : r₁ ∈ t) (hr₂ : r₂ ∈ t) :
    ∀ (fuel : Nat) (cols : List Nat),
      (∀ c ∈ cols, Row.atCol r₁ c = Row.atCol r₂ c) →
      ∀ d ∈ fdClosure fds cols fuel, Row.atCol r₁ d = Row.atCol r₂ d
  | 0, _, hcols, d, hd => hcols d hd
  | k + 1, cols, hcols, d, hd => by
    unfold fdClosure at hd
    dsimp only at hd
    split at hd
    · exact hcols d hd
    · apply fdClosure_sound hfds hr₁ hr₂ k _ ?_ d hd
      intro x hx
      rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hx) with hx_c | hx_a
      · exact hcols x hx_c
      · rcases List.mem_filterMap.mp hx_a with ⟨fd, hfd, hsome⟩
        split at hsome
        · next hcond =>
          simp only [Option.some.injEq] at hsome; subst hsome
          simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcond
          exact hfds fd hfd r₁ hr₁ r₂ hr₂
            (List.map_congr_left fun c hc => hcols c (hcond.1 c hc))
        · cases hsome

/-- True iff the `R`-side column expressions in `spec.keys` functionally determine `rFk`
    under `rFds`. -/
def rKeysDetermineFk (spec : Grouping) (wR rFk : Nat) (rFds : FDSet) : Bool :=
  let rOnlyKeys := spec.keys.filter (exprAllColsLt wR)
  let baseCols := rOnlyKeys.filterMap fun
    | .col c => some c
    | _ => none
  (fdClosure rFds baseCols (rFds.length + 1)).contains rFk

/-- Build the pushed-down grouping specification, post-join predicate, and output projection
    for canonical `R ⋈ D` orientation. -/
def buildDimPushdownPlan (spec : Grouping) (wR rFk dPk : Nat) (pD? : Option Pred)
    (rFds : FDSet := []) :
    Option (Grouping × Pred × List Expr) :=
  if spec.sets.isNone && !spec.keys.isEmpty &&
     spec.keys.all (fun e => exprAllColsLt wR e || exprAllColsGe wR e) &&
     (spec.keys.contains (.col rFk) || spec.keys.contains (.col (wR + dPk)) ||
      rKeysDetermineFk spec wR rFk rFds) &&
     spec.calls.all (aggCallAllColsLt wR) then
    let rOnlyKeys := spec.keys.filter (exprAllColsLt wR)
    let keysR := if rOnlyKeys.contains (.col rFk) then rOnlyKeys else rOnlyKeys ++ [.col rFk]
    let fkIdx := keysR.idxOf (.col rFk)
    let specR : Grouping := { keys := keysR, sets := none, calls := spec.calls }
    let wG := keysR.length + spec.calls.length
    let eqPred : Pred := .eq (.col fkIdx) (.col (wG + dPk))
    let postPred : Pred :=
      pD?.elim eqPred (fun pD => .and eqPred (predShiftRight wR wG pD))
    let outKeyEs : List Expr := spec.keys.map fun e =>
      if exprAllColsLt wR e then .col (keysR.idxOf e) else exprShiftRight wR wG e
    let outCallEs : List Expr := (List.range spec.calls.length).map fun j => .col (keysR.length + j)
    some (specR, postPred, outKeyEs ++ outCallEs)
  else none

/-- **Core Dimension-Join Aggregate Pushdown Theorem (Exact List Equality `=`)**.

For left-fact orientation `R ⋈ D`, pushing `spec` below `⋈ D` (and removing all `D`-columns
from `GROUP BY`) yields a plan whose output table is **literally equal (`=`)** to
`spec.run (joinRows .inner p R D none)` whenever `StrictKey D [dPk]` holds. -/
theorem dimJoinPushdown_core_eq {R D : Table} {wR rFk dPk : Nat}
    {p : Pred} {pR? pD? : Option Pred} {spec specR : Grouping} {postPred : Pred}
    {outEs : List Expr} {rFds : FDSet}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hrFk : rFk < wR)
    (hPK : StrictKey D [dPk])
    (hpD_ge : ∀ pD, pD? = some pD → predAllColsGe wR pD = true)
    (hp_split : ∀ r d : Row, r.length = wR →
      test p (r ++ d) =
        (test (pR?.getD (.const true)) r &&
         test (.eq (.col rFk) (.col (wR + dPk))) (r ++ d) &&
         test (pD?.getD (.const true)) (r ++ d)))
    (hplan : buildDimPushdownPlan spec wR rFk dPk pD? rFds = some (specR, postPred, outEs))
    (hrFds : rFds.holds R := by intro _ h; nomatch h) :
    let R' := pR?.elim R (fun pR => R.filter (test pR))
    (joinRows .inner postPred (specR.run R') D none).map (project outEs) =
      spec.run (joinRows .inner p R D none) := by
  intro R'
  unfold buildDimPushdownPlan at hplan
  split at hplan
  · next hguard =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at hguard
    rcases hguard with ⟨⟨⟨⟨hsets, hne⟩, hkeySides⟩, hkeyCov⟩, hcallsLt⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hplan
    rcases hplan with ⟨rfl, rfl, rfl⟩
    set rOnlyKeys := spec.keys.filter (exprAllColsLt wR)
    set keysR := if rOnlyKeys.contains (.col rFk) then rOnlyKeys else rOnlyKeys ++ [.col rFk]
    set fkIdx := keysR.idxOf (.col rFk)
    set wG := keysR.length + spec.calls.length
    set eqPred : Pred := .eq (.col fkIdx) (.col (wG + dPk))
    set postPred : Pred := pD?.elim eqPred (fun pD => .and eqPred (predShiftRight wR wG pD))
    set outKeyEs : List Expr := spec.keys.map fun e =>
      if exprAllColsLt wR e then .col (keysR.idxOf e) else exprShiftRight wR wG e
    set outCallEs : List Expr := (List.range spec.calls.length).map fun j => .col (keysR.length + j)
    set outEs : List Expr := outKeyEs ++ outCallEs
    have hrFk_mem_keysR : Expr.col rFk ∈ keysR := by
      dsimp only [keysR]
      split
      · next hc => exact List.contains_iff_mem.mp hc
      · simp
    have hfkIdx_lt : fkIdx < keysR.length := List.idxOf_lt_length_iff.mpr hrFk_mem_keysR
    have hfkIdx_get : keysR[fkIdx]? = some (.col rFk) := by
      rw [List.getElem?_eq_getElem hfkIdx_lt]
      exact congrArg some (List.getElem_idxOf hfkIdx_lt)
    have hkeysR_ne : keysR ≠ [] := by
      intro hemp; rw [hemp] at hrFk_mem_keysR; cases hrFk_mem_keysR
    have hR'_eq : R' = R.filter (test (pR?.getD (.const true))) := by
      cases pR? with
      | none =>
        change R = R.filter (test (.const true))
        exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
      | some pR => rfl
    have hR'_len : ∀ r ∈ R', r.length = wR := by
      rw [hR'_eq]
      intro r hr; exact hRlen r (List.mem_filter.mp hr).1
    let predD : Row → Bool := fun d =>
      pD?.elim true (fun pD => test (predShiftRight wR 0 pD) d)
    have hpredD_eq : ∀ (r d : Row), r.length = wR →
        test (pD?.getD (.const true)) (r ++ d) = predD d := by
      intro r d hr
      cases hpD : pD? with
      | none =>
        simp [predD, hpD, test, Pred.eval, Truth.accept]
      | some pD =>
        simp only [Option.getD_some, predD, hpD, Option.elim_some]
        have hge := hpD_ge pD hpD
        have := predAllColsGe_shift_test (wNew := 0) (g := []) (d := d) hge hr rfl
        simpa using this.symm
    have hpredD_post : ∀ (g d : Row), g.length = wG →
        test postPred (g ++ d) =
          (Row.atCol g fkIdx != .null && (Row.atCol d dPk == Row.atCol g fkIdx) && predD d) := by
      intro g d hg
      have heq := test_eq_cols_iff (wR := wG) (rFk := fkIdx) (dPk := dPk) (d := d) hg
        (Nat.lt_of_lt_of_le hfkIdx_lt (Nat.le_add_right _ _))
      cases hpD : pD? with
      | none =>
        simp only [postPred, predD, hpD, Option.elim_none, Bool.and_true]
        exact heq
      | some pD =>
        simp only [postPred, predD, hpD, Option.elim_some, test_and, heq]
        congr 1
        have hge := hpD_ge pD hpD
        have h1 := predAllColsGe_shift_test (wNew := wG) (r := List.replicate wR .null) (d := d) hge
          (List.length_replicate) hg
        have h2 := predAllColsGe_shift_test (wNew := 0) (r := List.replicate wR .null) (g := []) (d := d) hge
          (List.length_replicate) rfl
        simpa using h1.trans h2.symm
    let matchCell : Cell → Option Row := fun v =>
      if v == .null then none else D.find? fun d => Row.atCol d dPk == v && predD d
    have hmatchCell_props : ∀ {v : Cell} {d₀ : Row}, matchCell v = some d₀ →
        v ≠ .null ∧ d₀ ∈ D ∧ Row.atCol d₀ dPk = v ∧ predD d₀ = true := by
      intro v d₀ hm
      dsimp only [matchCell] at hm
      split at hm
      · cases hm
      · next hv =>
        have hnn : v ≠ .null := fun heq => hv (by simp [heq])
        have hmem := List.mem_of_find?_eq_some hm
        have hcond := List.find?_some hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨hnn, hmem, hcond.1, hcond.2⟩
    -- 1. Express `J = joinRows .inner p R D none` as `R'.filterMap` via `matchCell`
    have hJ_eq :
        joinRows .inner p R D none =
          R'.filterMap fun r => (matchCell (Row.atCol r rFk)).map (r ++ ·) := by
      rw [joinRows_inner_eq_flatMap, hR'_eq]
      simp only [limitRows]
      have hflat : ∀ (xs : Table), (∀ r ∈ xs, r.length = wR) →
          (xs.flatMap fun r => (D.filter fun d => test p (r ++ d)).map (r ++ ·)) =
          (xs.filter (test (pR?.getD (.const true)))).filterMap fun r =>
            (matchCell (Row.atCol r rFk)).map (r ++ ·) := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons r rs ih =>
          intro hxs
          have hr : r.length = wR := hxs r (by simp)
          simp only [List.flatMap_cons, List.filter_cons]
          have hih := ih (fun x hx => hxs x (by simp [hx]))
          cases hpR : test (pR?.getD (.const true)) r with
          | false =>
            have hnil : D.filter (fun d => test p (r ++ d)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro d _
              rw [hp_split r d hr, hpR]
              simp
            simp [hnil, hih]
          | true =>
            have hDf : D.filter (fun d => test p (r ++ d)) =
                match matchCell (Row.atCol r rFk) with
                | none => []
                | some d₀ => [d₀] := by
              have hcong : D.filter (fun d => test p (r ++ d)) =
                  D.filter (fun d => Row.atCol r rFk != .null &&
                    (Row.atCol d dPk == Row.atCol r rFk) && predD d) := by
                apply List.filter_congr
                intro d _
                rw [hp_split r d hr, hpR, Bool.true_and, test_eq_cols_iff hr hrFk, hpredD_eq r d hr]
              rw [hcong]
              exact filter_strictKey_eq hPK predD (Row.atCol r rFk)
            rw [hDf, hih]
            cases hm : matchCell (Row.atCol r rFk) with
            | none => simp [hm]
            | some d₀ => simp [hm]
      exact hflat R hRlen
    -- 2. Lift a key tuple `kR` + matched `d₀` to the original `spec.keys` tuple
    let liftKey : Row → Row → Row := fun kR d₀ =>
      spec.keys.map fun e =>
        if exprAllColsLt wR e then Row.atCol kR (keysR.idxOf e)
        else (exprShiftRight wR 0 e).eval d₀
    have hlift_spec : ∀ {r d₀ : Row}, r.length = wR →
        project spec.keys (r ++ d₀) = liftKey (project keysR r) d₀ := by
      intro r d₀ hr
      simp only [project, liftKey]
      apply List.map_congr_left
      intro e he
      split
      · next hlt =>
        have he_rOnly : e ∈ rOnlyKeys := by
          exact List.mem_filter.mpr ⟨he, hlt⟩
        have he_keysR : e ∈ keysR := by
          dsimp only [keysR]; split <;> simp [he_rOnly]
        have hidx : keysR.idxOf e < keysR.length := List.idxOf_lt_length_iff.mpr he_keysR
        have hget : keysR[keysR.idxOf e]? = some e := by
          rw [List.getElem?_eq_getElem hidx]; exact congrArg some (List.getElem_idxOf hidx)
        simp only [Row.atCol, project, List.getElem?_map, hget, Option.map_some, Option.getD_some]
        exact exprAllColsLt_eval hlt hr
      · next hnotlt =>
        have hge : exprAllColsGe wR e = true := by
          rcases hkeySides e he with h1 | h2
          · exact absurd h1 hnotlt
          · exact h2
        have := exprAllColsGe_shift_eval (wNew := 0) (g := []) (d := d₀) hge hr rfl
        simpa using this.symm
    have hfk_at_kR : ∀ r : Row, Row.atCol (project keysR r) fkIdx = Row.atCol r rFk := fun r => by
      simp [Row.atCol, project, List.getElem?_map, hfkIdx_get, Expr.eval]
    -- 3. Injectivity of `kR ↦ liftKey kR d` on matched keys from `R'`
    let matchKey : Row → Option Row := fun kR => matchCell (Row.atCol kR fkIdx)
    let toOrigKey : Row → Row := fun kR =>
      match matchKey kR with
      | none => []
      | some d₀ => liftKey kR d₀
    have htoOrig_inj : ∀ k₁ ∈ (R'.map (project keysR)).filter (fun k => (matchKey k).isSome),
        ∀ k₂ ∈ (R'.map (project keysR)).filter (fun k => (matchKey k).isSome),
        toOrigKey k₁ = toOrigKey k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      rcases List.mem_filter.mp hk₁ with ⟨hm₁, hs₁⟩
      rcases List.mem_filter.mp hk₂ with ⟨hm₂, hs₂⟩
      rcases List.mem_map.mp hm₁ with ⟨r₁, hr₁, rfl⟩
      rcases List.mem_map.mp hm₂ with ⟨r₂, hr₂, rfl⟩
      cases hd₁ : matchKey (project keysR r₁) with
      | none => simp [hd₁] at hs₁
      | some d₁ =>
        cases hd₂ : matchKey (project keysR r₂) with
        | none => simp [hd₂] at hs₂
        | some d₂ =>
          simp only [toOrigKey, hd₁, hd₂] at heq
          have hd₁p := hmatchCell_props hd₁
          have hd₂p := hmatchCell_props hd₂
          have hlift_get : ∀ (e : Expr), e ∈ spec.keys →
              (if exprAllColsLt wR e then Row.atCol (project keysR r₁) (keysR.idxOf e)
               else (exprShiftRight wR 0 e).eval d₁) =
              (if exprAllColsLt wR e then Row.atCol (project keysR r₂) (keysR.idxOf e)
               else (exprShiftRight wR 0 e).eval d₂) := by
            intro e he
            have hidx := List.idxOf_lt_length_iff.mpr he
            have h1 := congrArg (fun row => row[spec.keys.idxOf e]?) heq
            simp only [liftKey, List.getElem?_map, List.getElem?_eq_getElem hidx,
              List.getElem_idxOf hidx] at h1
            dsimp only [Option.map] at h1
            exact Option.some.inj h1
          have hrFk_eq : Row.atCol r₁ rFk = Row.atCol r₂ rFk := by
            rcases hkeyCov with (h1 | h2) | h3
            · have hlt : exprAllColsLt wR (.col rFk) = true := by simp [exprAllColsLt, hrFk]
              have hv := hlift_get (.col rFk) h1
              simp only [hlt, ↓reduceIte] at hv
              simpa [fkIdx, hfk_at_kR] using hv
            · have hnotlt : exprAllColsLt wR (.col (wR + dPk)) = false := by
                simp [exprAllColsLt]
              have hv := hlift_get (.col (wR + dPk)) h2
              simp only [hnotlt, Bool.false_eq_true, ↓reduceIte, exprShiftRight,
                Nat.add_sub_cancel_left, Nat.zero_add, Expr.eval] at hv
              have h1 : Row.atCol r₁ rFk = Row.atCol d₁ dPk := by
                rw [← hfk_at_kR r₁, hd₁p.2.2.1]
              have h2 : Row.atCol r₂ rFk = Row.atCol d₂ dPk := by
                rw [← hfk_at_kR r₂, hd₂p.2.2.1]
              rw [h1, h2, hv]
            · have hr₁R : r₁ ∈ R := by rw [hR'_eq] at hr₁; exact (List.mem_filter.mp hr₁).1
              have hr₂R : r₂ ∈ R := by rw [hR'_eq] at hr₂; exact (List.mem_filter.mp hr₂).1
              unfold rKeysDetermineFk at h3
              simp only [List.contains_iff_mem] at h3
              refine fdClosure_sound hrFds hr₁R hr₂R _ _ ?_ rFk h3
              intro c hc
              rcases List.mem_filterMap.mp hc with ⟨e, he_rOnly, hsome⟩
              cases e with
              | col c' =>
                simp only [Option.some.injEq] at hsome; subst hsome
                rcases List.mem_filter.mp he_rOnly with ⟨he_spec, hlt⟩
                have hv := hlift_get (.col c') he_spec
                simp only [hlt, ↓reduceIte] at hv
                have he_keysR : Expr.col c' ∈ keysR := by
                  dsimp only [keysR]
                  split
                  · exact he_rOnly
                  · exact List.mem_append_left _ he_rOnly
                have hidx := List.idxOf_lt_length_iff.mpr he_keysR
                have hget : keysR[keysR.idxOf (.col c')]? = some (.col c') := by
                  rw [List.getElem?_eq_getElem hidx]; exact congrArg some (List.getElem_idxOf hidx)
                have h1' : Row.atCol (project keysR r₁) (keysR.idxOf (.col c')) = Row.atCol r₁ c' := by
                  simp [Row.atCol, project, List.getElem?_map, hget, Expr.eval]
                have h2' : Row.atCol (project keysR r₂) (keysR.idxOf (.col c')) = Row.atCol r₂ c' := by
                  simp [Row.atCol, project, List.getElem?_map, hget, Expr.eval]
                rw [h1', h2'] at hv
                exact hv
              | _ => cases hsome
          apply List.ext_getElem
          · simp [project]
          · intro idx hi1 hi2
            have hidx : idx < keysR.length := by simpa [project] using hi1
            simp only [project, List.getElem_map]
            have hmem_idx : keysR[idx] ∈ keysR := List.getElem_mem hidx
            by_cases hmem_rOnly : keysR[idx] ∈ rOnlyKeys
            · rcases List.mem_filter.mp hmem_rOnly with ⟨he_spec, hlt⟩
              have hv := hlift_get keysR[idx] he_spec
              simp only [hlt, ↓reduceIte] at hv
              have hget_e : keysR[keysR.idxOf keysR[idx]]? = some keysR[idx] := by
                have hi' := List.idxOf_lt_length_iff.mpr hmem_idx
                rw [List.getElem?_eq_getElem hi']
                exact congrArg some (List.getElem_idxOf hi')
              simpa [Row.atCol, project, List.getElem?_map, hget_e] using hv
            · have heq_fk : keysR[idx] = .col rFk := by
                have hmem' : keysR[idx] ∈ (if rOnlyKeys.contains (.col rFk) then rOnlyKeys else rOnlyKeys ++ [.col rFk]) :=
                  hmem_idx
                split at hmem'
                · exact absurd hmem' hmem_rOnly
                · rcases List.mem_append.mp hmem' with h1 | h2
                  · exact absurd h1 hmem_rOnly
                  · simpa using h2
              rw [heq_fk]
              exact hrFk_eq
    -- 4. Expand both LHS and RHS
    rw [hJ_eq, grouping_run_none_nonempty_eq spec hsets hne,
        grouping_run_none_nonempty_eq _ rfl hkeysR_ne]
    -- Simplify LHS: `(joinRows .inner postPred (specR.run R') D none).map (project outEs)`
    rw [joinRows_inner_eq_flatMap]
    simp only [limitRows]
    set ksR_dedup := (R'.map (project keysR)).eraseDups
    have hlhs_filterMap :
        ((ksR_dedup.map fun kR =>
            kR ++ spec.calls.map fun a => a.run (R'.filter fun r => project keysR r == kR)).flatMap
          fun g => (D.filter fun d => test postPred (g ++ d)).map (g ++ ·)).map (project outEs) =
        (ksR_dedup.filter fun kR => (matchKey kR).isSome).map fun kR =>
          toOrigKey kR ++ spec.calls.map fun a => a.run (R'.filter fun r => project keysR r == kR) := by
      have hgo : ∀ (ks : Table), (∀ kR ∈ ks, kR.length = keysR.length) →
          ((ks.map fun kR =>
              kR ++ spec.calls.map fun a => a.run (R'.filter fun r => project keysR r == kR)).flatMap
            fun g => (D.filter fun d => test postPred (g ++ d)).map (g ++ ·)).map (project outEs) =
          (ks.filter fun kR => (matchKey kR).isSome).map fun kR =>
            toOrigKey kR ++ spec.calls.map fun a => a.run (R'.filter fun r => project keysR r == kR) := by
        intro ks
        induction ks with
        | nil => intro _; rfl
        | cons kR rest ih =>
          intro hks
          have hklen : kR.length = keysR.length := hks kR (by simp)
          set callVals := spec.calls.map fun a => a.run (R'.filter fun r => project keysR r == kR)
          set g := kR ++ callVals
          have hglen : g.length = wG := by simp [g, callVals, hklen, wG]
          have hg_fk : Row.atCol g fkIdx = Row.atCol kR fkIdx :=
            atCol_append_lt (hklen.symm ▸ hfkIdx_lt)
          have hDf : D.filter (fun d => test postPred (g ++ d)) =
              match matchKey kR with
              | none => []
              | some d₀ => [d₀] := by
            have hcong : D.filter (fun d => test postPred (g ++ d)) =
                D.filter (fun d => Row.atCol kR fkIdx != .null &&
                  (Row.atCol d dPk == Row.atCol kR fkIdx) && predD d) := by
              apply List.filter_congr
              intro d _
              rw [hpredD_post g d hglen, hg_fk]
            rw [hcong]
            exact filter_strictKey_eq hPK predD (Row.atCol kR fkIdx)
          simp only [List.map_cons, List.flatMap_cons, List.map_append, List.filter_cons]
          rw [hDf, ih (fun x hx => hks x (by simp [hx]))]
          cases hm : matchKey kR with
          | none => simp
          | some d₀ =>
            simp only [Option.isSome_some, ↓reduceIte, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, List.cons.injEq, and_true]
            have hproj_out : project outEs (g ++ d₀) = liftKey kR d₀ ++ callVals := by
              have hout_def : outEs = outKeyEs ++ outCallEs := rfl
              rw [hout_def]
              simp only [project, List.map_append]
              congr 1
              · simp only [outKeyEs, liftKey, List.map_map]
                apply List.map_congr_left
                intro e he
                simp only [Function.comp_def]
                split
                · next hlt =>
                  have he_rOnly : e ∈ rOnlyKeys := List.mem_filter.mpr ⟨he, hlt⟩
                  have he_keysR : e ∈ keysR := by
                    dsimp only [keysR]; split <;> simp [he_rOnly]
                  have hidx : keysR.idxOf e < keysR.length := List.idxOf_lt_length_iff.mpr he_keysR
                  simp only [Expr.eval]
                  rw [atCol_append_lt (hglen.symm ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)),
                      atCol_append_lt (hklen.symm ▸ hidx)]
                · next hnotlt =>
                  have hge : exprAllColsGe wR e = true := by
                    rcases hkeySides e he with h1 | h2
                    · exact absurd h1 hnotlt
                    · exact h2
                  have h1 := exprAllColsGe_shift_eval (wNew := wG) (r := List.replicate wR .null)
                    (d := d₀) hge List.length_replicate hglen
                  have h2 := exprAllColsGe_shift_eval (wNew := 0) (r := List.replicate wR .null)
                    (g := []) (d := d₀) hge List.length_replicate rfl
                  simpa using h1.trans h2.symm
              · simp only [outCallEs, List.map_map]
                apply List.ext_getElem
                · simp [callVals]
                · intro j hj1 hj2
                  have hj : j < spec.calls.length := by simpa using hj1
                  simp only [List.getElem_map, List.getElem_range, Function.comp_def, Expr.eval]
                  rw [atCol_append_lt (hglen.symm ▸ by omega)]
                  rw [atCol_append_ge hklen (Nat.le_add_right keysR.length j),
                      Nat.add_sub_cancel_left]
                  simp [Row.atCol, List.getElem?_eq_getElem hj2]
            simpa [toOrigKey, hm, g, callVals, List.append_assoc] using hproj_out
      apply hgo
      intro kR hkR
      rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hkR) with ⟨r, _, rfl⟩
      simp [project]
    rw [hlhs_filterMap]
    -- 5. Match the deduplicated key lists on LHS and RHS
    have hkeys_match :
        ((R'.filterMap fun r => (matchCell (Row.atCol r rFk)).map (r ++ ·)).map
          (project spec.keys)).eraseDups =
        (ksR_dedup.filter fun kR => (matchKey kR).isSome).map toOrigKey := by
      have hmap_fm :
          (R'.filterMap fun r => (matchCell (Row.atCol r rFk)).map (r ++ ·)).map (project spec.keys) =
          ((R'.map (project keysR)).filter fun kR => (matchKey kR).isSome).map toOrigKey := by
        have hgo : ∀ (xs : Table), (∀ r ∈ xs, r.length = wR) →
            (xs.filterMap fun r => (matchCell (Row.atCol r rFk)).map (r ++ ·)).map (project spec.keys) =
            ((xs.map (project keysR)).filter fun kR => (matchKey kR).isSome).map toOrigKey := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons r rs ih =>
            intro hxs
            have hr : r.length = wR := hxs r (by simp)
            simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
            have hmk : matchKey (project keysR r) = matchCell (Row.atCol r rFk) := by
              simp [matchKey, hfk_at_kR]
            rw [hmk]
            cases hm : matchCell (Row.atCol r rFk) with
            | none =>
              simp [ih (fun x hx => hxs x (by simp [hx]))]
            | some d₀ =>
              dsimp only [Option.map]
              simp only [List.map_cons, Option.isSome_some, ↓reduceIte, List.cons.injEq]
              refine ⟨?_, ih (fun x hx => hxs x (by simp [hx]))⟩
              rw [hlift_spec hr]
              simp [toOrigKey, hmk, hm]
        exact hgo R' hR'_len
      rw [hmap_fm, eraseDups_map_inj toOrigKey _ htoOrig_inj, ← FilterLaws.filter_eraseDups]
    rw [hkeys_match, List.map_map]
    apply List.map_congr_left
    intro kR hkR
    rcases List.mem_filter.mp hkR with ⟨hkR_mem, hkR_some⟩
    have hkR_in_map : kR ∈ (R'.map (project keysR)).filter (fun k => (matchKey k).isSome) :=
      List.mem_filter.mpr ⟨SetEq.mem_eraseDups.mp hkR_mem, hkR_some⟩
    cases hd₀ : matchKey kR with
    | none => simp [hd₀] at hkR_some
    | some d₀ =>
      simp only [Function.comp_def, List.append_cancel_left_eq]
      -- Show the filtered group in `J` is `(R'.filter (project keysR r == kR)).map (· ++ d₀)`
      have hgroup_eq :
          (R'.filterMap fun r => (matchCell (Row.atCol r rFk)).map (r ++ ·)).filter
            (fun rd => project spec.keys rd == toOrigKey kR) =
          (R'.filter fun r => project keysR r == kR).map (· ++ d₀) := by
        have hgo : ∀ (xs : Table), (∀ r ∈ xs, r ∈ R') →
            (xs.filterMap fun r => (matchCell (Row.atCol r rFk)).map (r ++ ·)).filter
              (fun rd => project spec.keys rd == toOrigKey kR) =
            (xs.filter fun r => project keysR r == kR).map (· ++ d₀) := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons r rs ih =>
            intro hxs
            have hrR' : r ∈ R' := hxs r (by simp)
            have hr : r.length = wR := hR'_len r hrR'
            have hih := ih (fun x hx => hxs x (by simp [hx]))
            simp only [List.filterMap_cons, List.filter_cons]
            have hmk : matchKey (project keysR r) = matchCell (Row.atCol r rFk) := by
              simp [matchKey, hfk_at_kR]
            cases hm : matchCell (Row.atCol r rFk) with
            | none =>
              have hne_k : (project keysR r == kR) = false := by
                cases heq : (project keysR r == kR) with
                | false => rfl
                | true =>
                  exfalso
                  have hreq : project keysR r = kR := beq_iff_eq.mp heq
                  rw [hreq, hd₀] at hmk
                  rw [hm] at hmk
                  cases hmk
              simp [hne_k, hih]
            | some d₁ =>
              dsimp only [Option.map] at hih ⊢
              simp only [List.filter_cons]
              have hsame : (project spec.keys (r ++ d₁) == toOrigKey kR) = (project keysR r == kR) := by
                apply Bool.eq_iff_iff.mpr
                simp only [beq_iff_eq]
                constructor
                · intro hproj
                  have hmem_r : project keysR r ∈ (R'.map (project keysR)).filter
                      (fun k => (matchKey k).isSome) :=
                    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hrR', rfl⟩, by simp [hmk, hm]⟩
                  have hto : toOrigKey (project keysR r) = project spec.keys (r ++ d₁) := by
                    rw [hlift_spec hr]; simp [toOrigKey, hmk, hm]
                  exact htoOrig_inj _ hmem_r kR hkR_in_map (hto.trans hproj)
                · intro hreq
                  rw [hlift_spec hr, hreq]
                  have hd10 : d₁ = d₀ := by
                    rw [hreq, hd₀] at hmk
                    rw [hm] at hmk
                    exact Option.some.inj hmk.symm
                  subst hd10
                  simp [toOrigKey, hd₀]
              rw [hsame]
              cases hbeq : (project keysR r == kR) with
              | false => simp [hih]
              | true =>
                have hreq : project keysR r = kR := beq_iff_eq.mp hbeq
                have hd10 : d₁ = d₀ := by
                  rw [hreq, hd₀] at hmk
                  rw [hm] at hmk
                  exact Option.some.inj hmk.symm
                subst hd10
                simp [hih]
        exact hgo R' (fun _ h => h)
      rw [hgroup_eq]
      apply List.map_congr_left
      intro call hcall
      exact (aggCallAllColsLt_run_map_append (hcallsLt call hcall)
        (fun r hr => hR'_len r (List.mem_filter.mp hr).1) d₀).symm
  · cases hplan

/-! ## 4. Orientation-2 Join Commutativity (`D ⋈ R` → `R ⋈ D`) -/

/-- Projection swapping `(r ++ d)` (lengths `wR`, `wD`) to `(d ++ r)`. -/
def swapRowExprs (wD wR : Nat) : List Expr :=
  (List.range wD).map (fun c => .col (wR + c)) ++ (List.range wR).map .col

theorem project_swapRowExprs {wD wR : Nat} {r d : Row}
    (hr : r.length = wR) (hd : d.length = wD) :
    project (swapRowExprs wD wR) (r ++ d) = d ++ r := by
  simp only [swapRowExprs, project, List.map_append, List.map_map]
  congr 1
  · apply List.ext_getElem
    · simp [hd]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, Expr.eval]
      rw [atCol_append_ge hr (Nat.le_add_right wR i), Nat.add_sub_cancel_left]
      simp [Row.atCol, List.getElem?_eq_getElem hi2]
  · apply List.ext_getElem
    · simp [hr]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, Expr.eval]
      rw [atCol_append_lt (hr.symm ▸ hi2)]
      simp [Row.atCol, List.getElem?_eq_getElem hi2]

private theorem flatMap_cartesian_swap_perm {α β γ : Type} (f : α → β → γ)
    (xs : List α) (ys : List β) :
    (xs.flatMap fun x => ys.map (f x)).Perm (ys.flatMap fun y => xs.map fun x => f x y) := by
  induction xs with
  | nil =>
    simp only [List.flatMap_nil, List.map_nil]
    have hnil : ys.flatMap (fun _ => ([] : List γ)) = [] := by
      induction ys <;> simp [*]
    rw [hnil]
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have hcons : (ys.flatMap fun y => (x :: xs).map fun a => f a y).Perm
        (ys.map (f x) ++ ys.flatMap fun y => xs.map fun a => f a y) := by
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        refine List.Perm.cons (f x y) ?_
        have h1 : (xs.map (fun a => f a y) ++ ys.flatMap fun y => (x :: xs).map fun a => f a y).Perm
            (xs.map (fun a => f a y) ++ (ys.map (f x) ++ ys.flatMap fun y => xs.map fun a => f a y)) :=
          ihy.append_left _
        exact h1.trans (List.perm_append_comm_assoc (xs.map fun a => f a y) (ys.map (f x)) _)
    exact (ih.append_left (ys.map (f x))).trans hcons.symm

theorem joinRows_inner_comm_bagEq {D R : Table} {wD wR : Nat} (p : Pred)
    (hDlen : ∀ d ∈ D, d.length = wD) (hRlen : ∀ r ∈ R, r.length = wR) :
    BagEq (joinRows .inner p D R none)
          ((joinRows .inner (p.mapExpr (Expr.substCols (swapRowExprs wD wR))) R D none).map
            (project (swapRowExprs wD wR))) := by
  simp only [joinRows]
  have hmap_filt :
      ((R.flatMap fun r => D.map (r ++ ·)).filter
        (test (p.mapExpr (Expr.substCols (swapRowExprs wD wR))))).map
        (project (swapRowExprs wD wR)) =
      ((R.flatMap fun r => D.map (r ++ ·)).map (project (swapRowExprs wD wR))).filter (test p) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro rd _
    exact (congrArg Truth.accept
      (Pred.map_eval (Expr.substCols (swapRowExprs wD wR)) rd (project (swapRowExprs wD wR) rd)
        (Expr.subst_eval (swapRowExprs wD wR) rd) p))
  rw [hmap_filt]
  have hprod_eq :
      (R.flatMap fun r => D.map (r ++ ·)).map (project (swapRowExprs wD wR)) =
      R.flatMap fun r => D.map (· ++ r) := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro r hr
    rw [List.map_map]
    apply List.map_congr_left
    intro d hd
    exact project_swapRowExprs (hRlen r hr) (hDlen d hd)
  rw [hprod_eq]
  exact (flatMap_cartesian_swap_perm (· ++ ·) D R).filter (test p)

/-! ## 5. Schema + Width + Keys Property & Certified DAG Rewrites -/

/-- Coupled `(Option Schema × Option Nat × KeySet)` property deriving row widths from
    `Node.schema sources` (including base `.scan` nodes) with `rowWidthProperty` fallback,
    feeding widths directly into `keysStep cs`. -/
def schemaWidthKeysProperty (sources : Schemas) (cs : TableConstraints) :
    Property (Option Schema × Option Nat × KeySet) where
  derive get n :=
    let getS := fun i => (get i).1
    let getW0 := fun i => (get i).2.1
    let getW := fun i => ((get i).1.map List.length).or (get i).2.1
    let getK := fun i => (get i).2.2
    ( Node.schema sources getS n,
      rowWidthProperty.derive getW0 n,
      keysStep cs getW (fun _ => []) getK n )
  requires db := db.Conforms sources ∧ cs.holds db
  holds entry t :=
    (∀ s, entry.1 = some s → t.Conforms s) ∧
    rowWidthProperty.holds entry.2.1 t ∧
    entry.2.2.holds t
  empty := ⟨(fun _ h => by cases h), rowWidthProperty.empty, (fun _ h => by cases h)⟩
  sound db hreq a b hab n := by
    have hW : ∀ i w, (((a i).1.map List.length).or (a i).2.1) = some w → ∀ r ∈ b i, r.length = w := by
      intro i w hw r hr
      cases hs : (a i).1 with
      | some s =>
        rw [hs] at hw
        injection hw with hw'
        subst hw'
        have hconf := (hab i).1 s hs
        have hacc := List.all_eq_true.mp hconf r hr
        simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at hacc
        exact hacc.1.symm
      | none =>
        simp only [hs, Option.map_none, Option.none_or] at hw
        exact (hab i).2.1 w hw r hr
    refine ⟨fun s hs => Node.schema_sound hreq.1 (fun i s' hs' => (hab i).1 s' hs') n hs,
      rowWidthProperty.sound db trivial _ b (fun i => (hab i).2.1) n,
      keysStep_sound cs db hreq.2 _ (fun _ => []) _ b hW (fun _ _ h => nomatch h)
        (fun i => (hab i).2.2) n⟩

private theorem effectiveWidth_sound {sources : Schemas} {cs : TableConstraints}
    {db : DB} (hreq : db.Conforms sources ∧ cs.holds db) (g : Graph) (i w : Nat)
    (hw : let entry := DAG.read (tabulate (schemaWidthKeysProperty sources cs).derive g) i
          ((entry.1.map List.length).or entry.2.1) = some w) :
    ∀ r ∈ DAG.read (tables db g) i, r.length = w := by
  have hcor := (schemaWidthKeysProperty sources cs).correct db hreq g i
  dsimp only at hw
  cases hs : (DAG.read (tabulate (schemaWidthKeysProperty sources cs).derive g) i).1 with
  | some s =>
    rw [hs] at hw
    injection hw with hw'
    subst hw'
    intro r hr
    have hacc := List.all_eq_true.mp (hcor.1 s hs) r hr
    simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at hacc
    exact hacc.1.symm
  | none =>
    simp only [hs, Option.map_none, Option.none_or] at hw
    exact hcor.2.1 w hw

/-- Build the DAG `Replacement` for pushing an aggregate below a dimension join. -/
def buildPushdownReplacement (rIdx dIdx : Nat) (pR? : Option Pred)
    (specR : Grouping) (postPred : Pred) (outEs : List Expr) : Replacement :=
  match pR? with
  | none =>
    ⟨[.project outEs 0,
      .join .inner postPred 0 (dIdx + 1),
      .aggregate specR rIdx], 0⟩
  | some pR =>
    ⟨[.project outEs 0,
      .join .inner postPred 0 (dIdx + 2),
      .aggregate specR 0,
      .filter pR rIdx], 0⟩

private theorem buildPushdownReplacement_result (db : DB) (g : Graph)
    (rIdx dIdx : Nat) (pR? : Option Pred) (specR : Grouping) (postPred : Pred)
    (outEs : List Expr) :
    (buildPushdownReplacement rIdx dIdx pR? specR postPred outEs).result db g =
      let R := DAG.read (tables db g) rIdx
      let D := DAG.read (tables db g) dIdx
      let R' := pR?.elim R (fun pR => R.filter (test pR))
      (joinRows .inner postPred (specR.run R') D none).map (project outEs) := by
  cases pR? with
  | none =>
    unfold buildPushdownReplacement Replacement.result
    have hd : DAG.read (tables db (Node.aggregate specR rIdx :: g)) (dIdx + 1) =
        DAG.read (tables db g) dIdx := by
      simpa using read_append db [Node.aggregate specR rIdx] g dIdx
    simp [tables_cons, Node.exec, DAG.read, hd]
  | some pR =>
    unfold buildPushdownReplacement Replacement.result
    have hd : DAG.read (tables db (Node.aggregate specR 0 :: Node.filter pR rIdx :: g)) (dIdx + 2) =
        DAG.read (tables db g) dIdx := by
      simpa using read_append db [Node.aggregate specR 0, Node.filter pR rIdx] g dIdx
    simp [tables_cons, Node.exec, DAG.read, hd]

/-- Functional dependencies derived from usable candidate keys on a base scan. -/
def scanKeyFDs (sources : Schemas) (cs : TableConstraints) (name : String) : FDSet :=
  match sources name with
  | none => []
  | some s =>
    let nn := cs.nonNull name
    (cs.keys name).flatMap fun ck =>
      if usableKey nn ck.cols ck.nullsNotDistinct then
        (List.range s.length).map fun c => ⟨ck.cols, c⟩
      else []

theorem scanKeyFDs_sound (sources : Schemas) (cs : TableConstraints) (db : DB)
    (_hdb : db.Conforms sources) (hcs : cs.holds db) (name : String) :
    (scanKeyFDs sources cs name).holds (db name) := by
  intro fd hfd
  unfold scanKeyFDs at hfd
  cases hs : sources name with
  | none => simp [hs] at hfd
  | some s =>
    simp only [hs, List.mem_flatMap] at hfd
    rcases hfd with ⟨ck, hck, hmem⟩
    split at hmem
    · next hu =>
      rcases List.mem_map.mp hmem with ⟨c, _, rfl⟩
      have hsk : StrictKey (db name) ck.cols :=
        usableKey_sound (fun col hcol => hcs.2.1 name col hcol) (hcs.2.2.1 name ck hck) hu
      intro r₁ hr₁ r₂ hr₂ heq
      exact congrArg (fun r => Row.atCol r c) (hsk.determines hr₁ hr₂ heq)
    · simp at hmem

/-- Single-node FD transfer seeding base scans from both `cs.fds` and usable `cs.keys`. -/
def fdStepWithKeys (sources : Schemas) (cs : TableConstraints)
    (getW : Nat → Option Nat) (getF : Nat → FDSet) : Node → FDSet
  | .scan name => (cs.fds name ++ scanKeyFDs sources cs name).eraseDups
  | n => fdStep cs getW getF n

theorem fdStepWithKeys_sound (sources : Schemas) (cs : TableConstraints) (db : DB)
    (hdb : db.Conforms sources) (hcs : cs.holds db)
    (getW : Nat → Option Nat) (getF : Nat → FDSet) (getT : Nat → Table)
    (hW : ∀ i w, getW i = some w → ∀ r ∈ getT i, r.length = w)
    (hF : ∀ i, (getF i).holds (getT i))
    (n : Node) :
    (fdStepWithKeys sources cs getW getF n).holds (n.exec db getT) := by
  cases n with
  | scan name =>
    intro fd hfd
    rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hfd) with hf | hk
    · exact hcs.2.2.2 name fd hf
    · exact scanKeyFDs_sound sources cs db hdb hcs name fd hk
  | _ =>
    simp only [fdStepWithKeys]
    exact fdStep_sound cs db hcs getW getF getT hW hF _

/-- Coupled `(Option Schema × Option Nat × KeySet × FDSet)` property deriving row widths from
    `Node.schema sources` (with `rowWidthProperty` fallback), feeding widths into `keysStep cs`
    and `fdStepWithKeys sources cs` (which seeds base-scan FDs from both `cs.fds` and usable
    candidate keys `cs.keys`). -/
def schemaWidthKeysFDsProperty (sources : Schemas) (cs : TableConstraints) :
    Property (Option Schema × Option Nat × KeySet × FDSet) where
  derive get n :=
    let getS := fun i => (get i).1
    let getW0 := fun i => (get i).2.1
    let getW := fun i => ((get i).1.map List.length).or (get i).2.1
    let getK := fun i => (get i).2.2.1
    let getF := fun i => (get i).2.2.2
    ( Node.schema sources getS n,
      rowWidthProperty.derive getW0 n,
      keysStep cs getW (fun _ => []) getK n,
      fdStepWithKeys sources cs getW getF n )
  requires db := db.Conforms sources ∧ cs.holds db
  holds entry t :=
    (∀ s, entry.1 = some s → t.Conforms s) ∧
    rowWidthProperty.holds entry.2.1 t ∧
    entry.2.2.1.holds t ∧
    entry.2.2.2.holds t
  empty := ⟨(fun _ h => by cases h), rowWidthProperty.empty,
    (fun _ h => by cases h), (fun _ h => by cases h)⟩
  sound db hreq a b hab n := by
    have hW : ∀ i w, (((a i).1.map List.length).or (a i).2.1) = some w → ∀ r ∈ b i, r.length = w := by
      intro i w hw r hr
      cases hs : (a i).1 with
      | some s =>
        rw [hs] at hw
        injection hw with hw'
        subst hw'
        have hconf := (hab i).1 s hs
        have hacc := List.all_eq_true.mp hconf r hr
        simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at hacc
        exact hacc.1.symm
      | none =>
        simp only [hs, Option.map_none, Option.none_or] at hw
        exact (hab i).2.1 w hw r hr
    refine ⟨fun s hs => Node.schema_sound hreq.1 (fun i s' hs' => (hab i).1 s' hs') n hs,
      rowWidthProperty.sound db trivial _ b (fun i => (hab i).2.1) n,
      keysStep_sound cs db hreq.2 _ (fun _ => []) _ b hW (fun _ _ h => nomatch h)
        (fun i => (hab i).2.2.1) n,
      fdStepWithKeys_sound sources cs db hreq.1 hreq.2 _ _ b hW (fun i => (hab i).2.2.2) n⟩

private theorem effectiveWidthFDs_sound {sources : Schemas} {cs : TableConstraints}
    {db : DB} (hreq : db.Conforms sources ∧ cs.holds db) (g : Graph) (i w : Nat)
    (hw : let entry := DAG.read (tabulate (schemaWidthKeysFDsProperty sources cs).derive g) i
          ((entry.1.map List.length).or entry.2.1) = some w) :
    ∀ r ∈ DAG.read (tables db g) i, r.length = w := by
  have hcor := (schemaWidthKeysFDsProperty sources cs).correct db hreq g i
  dsimp only at hw
  cases hs : (DAG.read (tabulate (schemaWidthKeysFDsProperty sources cs).derive g) i).1 with
  | some s =>
    rw [hs] at hw
    injection hw with hw'
    subst hw'
    intro r hr
    have hacc := List.all_eq_true.mp (hcor.1 s hs) r hr
    simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at hacc
    exact hacc.1.symm
  | none =>
    simp only [hs, Option.map_none, Option.none_or] at hw
    exact hcor.2.1 w hw

/-- Try left-fact orientation `R = a, D = b` (exact list equality `=`). -/
def tryPushdownLeft (sources : Schemas) (cs : TableConstraints)
    (g : Graph) (spec : Grouping) (p : Pred) (a b : Nat) : Option Replacement :=
  let tab := tabulate (schemaWidthKeysFDsProperty sources cs).derive g
  let eA := DAG.read tab a
  let eB := DAG.read tab b
  match (eA.1.map List.length).or eA.2.1 with
  | some wR =>
    match extractJoinKeyEq wR eB.2.2.1 p with
    | some (rFk, dPk, pR?, pD?) =>
      match buildDimPushdownPlan spec wR rFk dPk pD? eA.2.2.2 with
      | some (specR, postPred, outEs) =>
        some (buildPushdownReplacement a b pR? specR postPred outEs)
      | none => none
    | none => none
  | none => none

/-- Try to rewrite `.aggregate spec` over a join `a ⋈ b` (possibly after substituting an
    intervening chain of `.project` nodes). When `allowRight = false`, only left-fact
    orientation `R ⋈ D` is matched (guaranteeing exact list equality `=`). When
    `allowRight = true`, both `R ⋈ D` and `D ⋈ R` are matched (guaranteeing `BagEq`). -/
def tryPushdown (sources : Schemas) (cs : TableConstraints) (allowRight : Bool)
    (g : Graph) (spec : Grouping) (p : Pred) (a b : Nat) : Option Replacement :=
  match tryPushdownLeft sources cs g spec p a b with
  | some rep => some rep
  | none =>
    if !allowRight then none
    else
      let tab := tabulate (schemaWidthKeysFDsProperty sources cs).derive g
      let eA := DAG.read tab a
      let eB := DAG.read tab b
      let wA? := (eA.1.map List.length).or eA.2.1
      let wB? := (eB.1.map List.length).or eB.2.1
      -- Orientation 2: D = a, R = b
      match wA?, wB? with
      | some wD, some wR =>
        let swapEs := swapRowExprs wD wR
        let pSwap := p.mapExpr (Expr.substCols swapEs)
        match groupingSubstCols? swapEs spec with
        | some specSwap =>
          match extractJoinKeyEq wR eA.2.2.1 pSwap with
          | some (rFk, dPk, pR?, pD?) =>
            match buildDimPushdownPlan specSwap wR rFk dPk pD? eB.2.2.2 with
            | some (specR, postPred, outEs) =>
              some (buildPushdownReplacement b a pR? specR postPred outEs)
            | none => none
          | none => none
        | none => none
      | _, _ => none

/-- Unwrap a chain of up to `fuel` `.project` nodes, substituting them into `spec`
    until reaching a non-projection node index `j`. -/
def unwrapProjects (g : Graph) (i : Nat) (spec : Grouping) : Nat → Option (Grouping × Nat)
  | 0 => some (spec, i)
  | fuel + 1 =>
    match prior g i with
    | .project es j =>
      match groupingSubstCols? es spec with
      | some spec' => unwrapProjects g j spec' fuel
      | none => none
    | _ => some (spec, i)

theorem unwrapProjects_sound (db : DB) (g : Graph) (i : Nat) (spec : Grouping) (fuel : Nat)
    {spec' : Grouping} {j : Nat}
    (hne : spec.keys ≠ [])
    (h : unwrapProjects g i spec fuel = some (spec', j)) :
    spec.run (DAG.read (tables db g) i) = spec'.run (DAG.read (tables db g) j) ∧
    spec'.keys ≠ [] := by
  induction fuel generalizing i spec with
  | zero =>
    simp only [unwrapProjects, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hne⟩
  | succ fuel ih =>
    unfold unwrapProjects at h
    have hpr := (prior_exec db g i).symm
    cases hp : prior g i with
    | project es next =>
      rw [hp] at h hpr
      dsimp only at h
      cases hsub : groupingSubstCols? es spec with
      | none => simp [hsub] at h
      | some spec1 =>
        rw [hsub] at h
        have hne1 : spec1.keys ≠ [] := by
          unfold groupingSubstCols? at hsub
          split at hsub
          · cases hm : spec.calls.mapM (aggCallSubstCols? es) with
            | none => simp [hm] at hsub
            | some _ =>
              simp only [hm, Option.some.injEq] at hsub
              subst hsub
              intro hemp; exact hne (List.map_eq_nil_iff.mp hemp)
          · cases hsub
        obtain ⟨heq, hne'⟩ := ih next spec1 hne1 h
        refine ⟨?_, hne'⟩
        rw [hpr, Node.exec, groupingSubstCols?_run hne hsub, heq]
    | _ =>
      rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, hne⟩

/-- Node-level rewrite function for dimension-join aggregate pushdown. -/
def dimJoinPushdownApply (sources : Schemas) (cs : TableConstraints) (allowRight : Bool)
    (g : Graph) (n : Node) : Replacement :=
  match n with
  | .aggregate spec i =>
    if spec.sets.isNone && !spec.keys.isEmpty then
      match unwrapProjects g i spec 8 with
      | some (spec', j) =>
        match prior g j with
        | .join .inner p a b =>
          (tryPushdown sources cs allowRight g spec' p a b).getD (.keep n)
        | _ => .keep n
      | none => .keep n
    else .keep n
  | _ => .keep n

private theorem tryPushdownLeft_sound {sources : Schemas} {cs : TableConstraints}
    {db : DB} (hreq : db.Conforms sources ∧ cs.holds db) (g : Graph)
    {spec : Grouping} {p : Pred} {a b : Nat} {rep : Replacement}
    (h : tryPushdownLeft sources cs g spec p a b = some rep) :
    rep.result db g = spec.run (joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none) := by
  unfold tryPushdownLeft at h
  dsimp only at h
  set tab := tabulate (schemaWidthKeysFDsProperty sources cs).derive g
  cases hwA : ((DAG.read tab a).1.map List.length).or (DAG.read tab a).2.1 with
  | none => rw [hwA] at h; cases h
  | some wR =>
    rw [hwA] at h; dsimp only at h
    cases hex : extractJoinKeyEq wR (DAG.read tab b).2.2.1 p with
    | none => rw [hex] at h; cases h
    | some ext =>
      rcases ext with ⟨rFk, dPk, pR?, pD?⟩
      rw [hex] at h; dsimp only at h
      cases hplan : buildDimPushdownPlan spec wR rFk dPk pD? (DAG.read tab a).2.2.2 with
      | none => rw [hplan] at h; cases h
      | some built =>
        rcases built with ⟨specR, postPred, outEs⟩
        rw [hplan] at h; dsimp only at h
        injection h with hrep
        subst hrep
        rw [buildPushdownReplacement_result]
        obtain ⟨hrFk, hdPk_mem, _, hpD_ge, hp_split⟩ := extractJoinKeyEq_sound hex
        have hRlen := effectiveWidthFDs_sound hreq g a wR hwA
        have hPK : StrictKey (DAG.read (tables db g) b) [dPk] :=
          ((schemaWidthKeysFDsProperty sources cs).correct db hreq g b).2.2.1 [dPk] hdPk_mem
        have hFDs : (DAG.read tab a).2.2.2.holds (DAG.read (tables db g) a) :=
          ((schemaWidthKeysFDsProperty sources cs).correct db hreq g a).2.2.2
        exact dimJoinPushdown_core_eq hRlen hrFk hPK hpD_ge hp_split hplan hFDs

private theorem tryPushdown_left_sound {sources : Schemas} {cs : TableConstraints}
    {db : DB} (hreq : db.Conforms sources ∧ cs.holds db) (g : Graph)
    {spec : Grouping} {p : Pred} {a b : Nat} {rep : Replacement}
    (h : tryPushdown sources cs false g spec p a b = some rep) :
    rep.result db g = spec.run (joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none) := by
  unfold tryPushdown at h
  cases hL : tryPushdownLeft sources cs g spec p a b with
  | some repL =>
    rw [hL] at h
    injection h with hEq; subst hEq
    exact tryPushdownLeft_sound hreq g hL
  | none =>
    rw [hL] at h
    dsimp only at h
    cases h

private theorem tryPushdown_bag_sound {sources : Schemas} {cs : TableConstraints}
    {db : DB} (hreq : db.Conforms sources ∧ cs.holds db) (g : Graph)
    {spec : Grouping} (hne : spec.keys ≠ []) {p : Pred} {a b : Nat} {rep : Replacement}
    (h : tryPushdown sources cs true g spec p a b = some rep) :
    BagEq (rep.result db g)
      (spec.run (joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none)) := by
  unfold tryPushdown at h
  cases hL : tryPushdownLeft sources cs g spec p a b with
  | some repL =>
    rw [hL] at h
    injection h with hEq; subst hEq
    rw [tryPushdownLeft_sound hreq g hL]
    exact BagEq.refl _
  | none =>
    rw [hL] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    set tab := tabulate (schemaWidthKeysFDsProperty sources cs).derive g
    cases hwA : ((DAG.read tab a).1.map List.length).or (DAG.read tab a).2.1 with
    | none => rw [hwA] at h; cases h
    | some wD =>
      cases hwB : ((DAG.read tab b).1.map List.length).or (DAG.read tab b).2.1 with
      | none => rw [hwA, hwB] at h; cases h
      | some wR =>
        rw [hwA, hwB] at h; dsimp only at h
        set swapEs := swapRowExprs wD wR
        set pSwap := p.mapExpr (Expr.substCols swapEs)
        cases hsub : groupingSubstCols? swapEs spec with
        | none => rw [hsub] at h; cases h
        | some specSwap =>
          rw [hsub] at h; dsimp only at h
          cases hex : extractJoinKeyEq wR (DAG.read tab a).2.2.1 pSwap with
          | none => rw [hex] at h; cases h
          | some ext =>
            rcases ext with ⟨rFk, dPk, pR?, pD?⟩
            rw [hex] at h; dsimp only at h
            cases hplan : buildDimPushdownPlan specSwap wR rFk dPk pD? (DAG.read tab b).2.2.2 with
            | none => rw [hplan] at h; cases h
            | some built =>
              rcases built with ⟨specR, postPred, outEs⟩
              rw [hplan] at h; dsimp only at h
              injection h with hrep
              subst hrep
              rw [buildPushdownReplacement_result]
              dsimp only
              obtain ⟨hrFk, hdPk_mem, _, hpD_ge, hp_split⟩ := extractJoinKeyEq_sound hex
              have hDlen := effectiveWidthFDs_sound hreq g a wD hwA
              have hRlen := effectiveWidthFDs_sound hreq g b wR hwB
              have hPK : StrictKey (DAG.read (tables db g) a) [dPk] :=
                ((schemaWidthKeysFDsProperty sources cs).correct db hreq g a).2.2.1 [dPk] hdPk_mem
              have hFDs : (DAG.read tab b).2.2.2.holds (DAG.read (tables db g) b) :=
                ((schemaWidthKeysFDsProperty sources cs).correct db hreq g b).2.2.2
              have hcore := dimJoinPushdown_core_eq hRlen hrFk hPK hpD_ge hp_split hplan hFDs
              dsimp only at hcore
              rw [hcore, ← groupingSubstCols?_run hne hsub]
              exact (Grouping.run_bag_congr spec
                (joinRows_inner_comm_bagEq p hDlen hRlen)).symm

/-- Exact-equality (`=`) soundness for left-fact orientation (`R ⋈ D`), usable in
    exact `ConditionalExpansion` passes (lifts cleanly across `SORT ... LIMIT`). -/
def dimJoinPushdownLeftApply (sources : Schemas) (cs : TableConstraints) :
    Graph → Node → Replacement :=
  dimJoinPushdownApply sources cs false

theorem dimJoinPushdownLeftApply_sound (sources : Schemas) (cs : TableConstraints) :
    ∀ db, (db.Conforms sources ∧ cs.holds db) → ∀ g n,
      (dimJoinPushdownLeftApply sources cs g n).result db g =
        n.exec db (DAG.read (tables db g)) := by
  intro db hreq g n
  unfold dimJoinPushdownLeftApply dimJoinPushdownApply
  cases n with
  | aggregate spec i =>
    dsimp only
    split
    · next hguard =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hguard
      rcases hguard with ⟨_, hne⟩
      cases huw : unwrapProjects g i spec 8 with
      | none => rfl
      | some pair =>
        rcases pair with ⟨spec', j⟩
        dsimp only
        have hpriorJ : DAG.read (tables db g) j = (prior g j).exec db (DAG.read (tables db g)) :=
          (prior_exec db g j).symm
        cases hpJ : prior g j with
        | join kind p a b =>
          rw [hpJ] at hpriorJ
          cases kind with
          | inner =>
            dsimp only
            cases htry : tryPushdown sources cs false g spec' p a b with
            | none => rfl
            | some rep =>
              simp only [Option.getD_some]
              obtain ⟨hrun_eq, _⟩ := unwrapProjects_sound db g i spec 8 hne huw
              change rep.result db g = spec.run (DAG.read (tables db g) i)
              rw [hrun_eq, hpriorJ]
              exact tryPushdown_left_sound hreq g htry
          | _ => rfl
        | _ => rfl
    · rfl
  | _ => rfl

/-- Exact-equality (`=`) left-fact apply specialized to `EvidenceBundle`. -/
def dimJoinPushdownLeftApplyEv (ev : EvidenceBundle) (sources : Schemas) :
    Graph → Node → Replacement :=
  dimJoinPushdownLeftApply sources ev.toTableConstraints

theorem dimJoinPushdownLeftApplyEv_sound (ev : EvidenceBundle) (sources : Schemas) :
    ∀ db, (db.Conforms sources ∧ ev.holds db) → ∀ g n,
      (dimJoinPushdownLeftApplyEv ev sources g n).result db g =
        n.exec db (DAG.read (tables db g)) :=
  fun db h => dimJoinPushdownLeftApply_sound sources ev.toTableConstraints db
    ⟨h.1, ev.toTableConstraints_holds h.2⟩

/-- Certified `ConditionalBagExpansion` for dimension-join aggregate pushdown & FD grouping-key
    reduction (handling BOTH `R ⋈ D` and `D ⋈ R` orientations, with or without an intervening
    `.project`) under `db.Conforms sources ∧ cs.holds db`. -/
def dimJoinPushdownExpansion (sources : Schemas) (cs : TableConstraints) :
    ConditionalBagExpansion (fun db => db.Conforms sources ∧ cs.holds db) where
  apply := dimJoinPushdownApply sources cs true
  sound := by
    intro db hreq g n
    unfold dimJoinPushdownApply
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · next hguard =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hguard
        rcases hguard with ⟨_, hne⟩
        cases huw : unwrapProjects g i spec 8 with
        | none => exact BagEq.refl _
        | some pair =>
          rcases pair with ⟨spec', j⟩
          dsimp only
          have hpriorJ : DAG.read (tables db g) j = (prior g j).exec db (DAG.read (tables db g)) :=
            (prior_exec db g j).symm
          cases hpJ : prior g j with
          | join kind p a b =>
            rw [hpJ] at hpriorJ
            cases kind with
            | inner =>
              dsimp only
              cases htry : tryPushdown sources cs true g spec' p a b with
              | none => exact BagEq.refl _
              | some rep =>
                simp only [Option.getD_some]
                obtain ⟨hrun_eq, hne'⟩ := unwrapProjects_sound db g i spec 8 hne huw
                change BagEq (rep.result db g) (spec.run (DAG.read (tables db g) i))
                rw [hrun_eq, hpriorJ]
                exact tryPushdown_bag_sound hreq g hne' htry
            | _ => exact BagEq.refl _
          | _ => exact BagEq.refl _
      · exact BagEq.refl _
    | _ => exact BagEq.refl _

/-- Certified `ConditionalBagExpansion` specialized to `EvidenceBundle`. -/
def dimJoinPushdownExpansionEv (ev : EvidenceBundle) (sources : Schemas) :
    ConditionalBagExpansion (fun db => db.Conforms sources ∧ ev.holds db) where
  apply := dimJoinPushdownApply sources ev.toTableConstraints true
  sound db h := (dimJoinPushdownExpansion sources ev.toTableConstraints).sound db
    ⟨h.1, ev.toTableConstraints_holds h.2⟩

/-- Single-pass `MultiRoot` rewrite applying `dimJoinPushdownExpansion`. -/
def dimJoinPushdown (sources : Schemas) (cs : TableConstraints) (m : MultiRoot) : MultiRoot :=
  (dimJoinPushdownExpansion sources cs).rebuild none m

theorem dimJoinPushdown_refines_bag (sources : Schemas) (cs : TableConstraints) (m : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ cs.holds db) .bag
      (dimJoinPushdown sources cs m) m :=
  (dimJoinPushdownExpansion sources cs).rebuild_refines none m

/-- Bounded iterated `MultiRoot` rewrite pushing aggregates through chains of dimension joins. -/
def dimJoinPushdownFix (fuel : Nat) (sources : Schemas) (cs : TableConstraints) :
    MultiRoot → MultiRoot
  | m => match fuel with
    | 0 => m
    | k + 1 =>
      let m' := dimJoinPushdown sources cs m
      if m' == m then m else dimJoinPushdownFix k sources cs m'

theorem dimJoinPushdownFix_refines_bag (fuel : Nat) (sources : Schemas) (cs : TableConstraints)
    (m : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ cs.holds db) .bag
      (dimJoinPushdownFix fuel sources cs m) m := by
  induction fuel generalizing m with
  | zero => exact Refines.refl _ _ _
  | succ k ih =>
    unfold dimJoinPushdownFix
    dsimp only
    split
    · exact Refines.refl _ _ _
    · exact Refines.trans (ih _) (dimJoinPushdown_refines_bag sources cs m)

/-- Single-pass `EvidenceBundle` wrapper for `dimJoinPushdown`. -/
def dimJoinPushdownEv (ev : EvidenceBundle) (sources : Schemas) (m : MultiRoot) : MultiRoot :=
  (dimJoinPushdownExpansionEv ev sources).rebuild none m

theorem dimJoinPushdownEv_refines_bag (ev : EvidenceBundle) (sources : Schemas) (m : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag
      (dimJoinPushdownEv ev sources m) m :=
  (dimJoinPushdownExpansionEv ev sources).rebuild_refines none m

/-- Bounded iterated `EvidenceBundle` wrapper pushing aggregates through star-schema chains. -/
def dimJoinPushdownEvFix (fuel : Nat) (ev : EvidenceBundle) (sources : Schemas)
    (m : MultiRoot) : MultiRoot :=
  dimJoinPushdownFix fuel sources ev.toTableConstraints m

theorem dimJoinPushdownEvFix_refines_bag (fuel : Nat) (ev : EvidenceBundle) (sources : Schemas)
    (m : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag
      (dimJoinPushdownEvFix fuel ev sources m) m :=
  Refines.weaken_assumption (fun _ h => ⟨h.1, ev.toTableConstraints_holds h.2⟩)
    (dimJoinPushdownFix_refines_bag fuel sources ev.toTableConstraints m)

end SummonDB.Rules.Aggregate.DimJoinPushdown
