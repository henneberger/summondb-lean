import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import SummonDB.IR.Relational.Node
import SummonDB.Semantics.Evaluation
import SummonDB.Semantics.Aggregates
import SummonDB.Semantics.Joins
import SummonDB.DAG.Core
import SummonDB.Rewrite.Registry.Core

/-!
# Factorized Multi-Level Rollup & Join-Aggregate Pushdown

Ported and adapted from `cypher-lean`:
- `CypherLean/Optimize/JoinSum.lean`
- `CypherLean/Optimize/JoinAverage.lean`
- `CypherLean/Optimize/JoinAggregate.lean`

Built directly on `SummonDB`'s `Table`, `joinRows`, `Aggregate`, `Grouping`,
`DAG.Node`, `DAG.Expansion`, and `DAG.Rule` so every rewrite plugs directly
into the single existing `Optimizer.optimize` pipeline.
-/
namespace SummonDB.Factorization.Rollup

/-! ## Generic block factorization & weighted-pair counting -/

theorem sum_flatMap_blocks {β : Type} (xs : List β) (f : β → List ℚ) :
    (xs.flatMap f).sum = (xs.map fun b => (f b).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem length_flatMap_blocks {β γ : Type} (xs : List β) (f : β → List γ) :
    (xs.flatMap f).length = (xs.map fun b => (f b).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

def weightedPairs {α β : Type} (ls : List (α × Nat)) (rs : List (β × Nat))
    (p : α → β → Bool) : List ((α × Nat) × (β × Nat)) :=
  ls.flatMap fun a => (rs.filter fun b => p a.1 b.1).map fun b => (a, b)

theorem weightedPairs_count_eq {α β γ δ K : Type}
    (rawL : List γ) (rawR : List δ)
    (imgL : List (α × Nat)) (imgR : List (β × Nat))
    (kL : α → K) (kR : β → K) (rkL : γ → K) (rkR : δ → K)
    (hit : K → K → Bool)
    (hL : ∀ f : K → Nat, (imgL.map fun a => a.2 * f (kL a.1)).sum = (rawL.map fun a => f (rkL a)).sum)
    (hR : ∀ f : K → Nat, (imgR.map fun b => b.2 * f (kR b.1)).sum = (rawR.map fun b => f (rkR b)).sum) :
    ((weightedPairs imgL imgR fun a b => hit (kL a) (kR b)).map fun p => p.1.2 * p.2.2).sum =
      (rawL.map fun a => (rawR.map fun b => if hit (rkL a) (rkR b) then 1 else 0).sum).sum := by
  have inner (a : α × Nat) :
      (((imgR.filter fun b => hit (kL a.1) (kR b.1)).map fun b => a.2 * b.2).sum) =
        a.2 * (rawR.map fun b => if hit (kL a.1) (rkR b) then 1 else 0).sum := by
    have hr := hR (fun k => if hit (kL a.1) k then 1 else 0)
    have hmul :
        ((imgR.filter fun b => hit (kL a.1) (kR b.1)).map fun b => b.2).sum =
          (imgR.map fun b => b.2 * if hit (kL a.1) (kR b.1) then 1 else 0).sum := by
      clear hr hR hL
      induction imgR with
      | nil => rfl
      | cons b bs ih => cases hb : hit (kL a.1) (kR b.1) <;> simp [hb, ih]
    calc ((imgR.filter fun b => hit (kL a.1) (kR b.1)).map fun b => a.2 * b.2).sum
        = a.2 * ((imgR.filter fun b => hit (kL a.1) (kR b.1)).map fun b => b.2).sum := by
            clear hr hR hL hmul
            induction (imgR.filter fun b => hit (kL a.1) (kR b.1)) with
            | nil => simp
            | cons b bs ih => simp [Nat.mul_add, ih]
      _ = a.2 * (imgR.map fun b => b.2 * if hit (kL a.1) (kR b.1) then 1 else 0).sum := by rw [hmul]
      _ = a.2 * (rawR.map fun b => if hit (kL a.1) (rkR b) then 1 else 0).sum := by rw [hr]
  calc ((weightedPairs imgL imgR fun a b => hit (kL a) (kR b)).map fun p => p.1.2 * p.2.2).sum
      = (imgL.map fun a => ((imgR.filter fun b => hit (kL a.1) (kR b.1)).map fun b => a.2 * b.2).sum).sum := by
          simp only [weightedPairs, List.map_flatMap, List.map_map, Function.comp_def]
          clear hL hR inner
          induction imgL with
          | nil => rfl
          | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]
    _ = (imgL.map fun a => a.2 * (rawR.map fun b => if hit (kL a.1) (rkR b) then 1 else 0).sum).sum :=
          congrArg List.sum (List.map_congr_left fun a _ => inner a)
    _ = (rawL.map fun a => (rawR.map fun b => if hit (rkL a) (rkR b) then 1 else 0).sum).sum :=
          hL (fun k => (rawR.map fun b => if hit k (rkR b) then 1 else 0).sum)

theorem count_join_bounded {α β : Type} (l : List α) (r : List β) (p : α → β → Bool)
    {capL capR : Nat} (hl : l.length ≤ capL) (hr : r.length ≤ capR) :
    (l.map fun a => (r.map fun b => if p a b then 1 else 0).sum).sum ≤ capL * capR := by
  have bound {γ : Type} (xs : List γ) (f : γ → Nat) (cap : Nat) (h : ∀ x, f x ≤ cap) :
      (xs.map f).sum ≤ xs.length * cap := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (h x)
  refine Nat.le_trans (bound _ _ capR ?_) (Nat.mul_le_mul_right capR hl)
  intro a
  refine Nat.le_trans (bound _ _ 1 ?_) (by simpa using hr)
  intro b
  split <;> decide

/-! ## Inner-join rollup laws on `SummonDB.Table` -/

def matchingChildren (p : Pred) (child : Table) (a : Row) : Table :=
  child.filter fun b => test p (a ++ b)

theorem inner_join_eq_flatMap (p : Pred) (parent child : Table) :
    joinRows .inner p parent child =
      parent.flatMap fun a => (matchingChildren p child a).map (a ++ ·) := by
  simp only [joinRows, matchingChildren, List.filter_flatMap, List.filter_map, Function.comp_def]

theorem inner_join_count_eq_sum (p : Pred) (parent child : Table) :
    SummonDB.count (joinRows .inner p parent child) =
      (parent.map fun a => (matchingChildren p child a).length).sum := by
  rw [inner_join_eq_flatMap, SummonDB.count, length_flatMap_blocks]
  simp

def shiftRight (offset : Nat) : Expr → Expr
  | .abs x => .abs (shiftRight offset x)
  | .lit v => .lit v
  | .col i => .col (offset + i)
  | .add a b => .add (shiftRight offset a) (shiftRight offset b)
  | .mul a b => .mul (shiftRight offset a) (shiftRight offset b)
  | .call op a b => .call op (shiftRight offset a) (shiftRight offset b)

theorem shiftRight_eval {a b : Row} (e : Expr) :
    (shiftRight a.length e).eval (a ++ b) = e.eval b := by
  induction e with
  | abs x ih => simp [shiftRight, Expr.eval, ih]
  | lit _ => rfl
  | col i =>
    simp [shiftRight, Expr.eval, Row.atCol, List.getElem?_append_right (Nat.le_add_right a.length i)]
  | add _ _ ihx ihy => simp [shiftRight, Expr.eval, ihx, ihy]
  | mul _ _ ihx ihy => simp [shiftRight, Expr.eval, ihx, ihy]
  | call _ _ _ ihx ihy => simp [shiftRight, Expr.eval, ihx, ihy]

def BoundedCols (width : Nat) : Expr → Prop
  | .abs x => BoundedCols width x
  | .lit _ => True
  | .col i => i < width
  | .add a b => BoundedCols width a ∧ BoundedCols width b
  | .mul a b => BoundedCols width a ∧ BoundedCols width b
  | .call _ a b => BoundedCols width a ∧ BoundedCols width b

theorem eval_append_of_bounded {a b : Row} {e : Expr} (h : BoundedCols a.length e) :
    e.eval (a ++ b) = e.eval a := by
  induction e with
  | abs x ih => simp [Expr.eval, ih h]
  | lit _ => rfl
  | col i => simp [Expr.eval, Row.atCol, List.getElem?_append_left h]
  | add _ _ ihx ihy => simp [Expr.eval, ihx h.1, ihy h.2]
  | mul _ _ ihx ihy => simp [Expr.eval, ihx h.1, ihy h.2]
  | call _ _ _ ihx ihy => simp [Expr.eval, ihx h.1, ihy h.2]

private theorem numbers_map_shiftRight (a : Row) (bs : Table) (e : Expr) :
    numbers (shiftRight a.length e) (bs.map (a ++ ·)) = numbers e bs := by
  simp only [numbers, List.filterMap_map, Function.comp_def, shiftRight_eval]

private theorem numbers_join_len (p : Pred) (parent child : Table)
    (w : Nat) (hw : ∀ a ∈ parent, a.length = w) (e : Expr) :
    (numbers (shiftRight w e) (parent.flatMap fun a => (matchingChildren p child a).map (a ++ ·))).length =
      (parent.map fun a => (numbers e (matchingChildren p child a)).length).sum := by
  rw [numbers, List.filterMap_flatMap, length_flatMap_blocks]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [← hw a ha]
  exact congrArg List.length (numbers_map_shiftRight a (matchingChildren p child a) e)

private theorem numbers_join_sum (p : Pred) (parent child : Table)
    (w : Nat) (hw : ∀ a ∈ parent, a.length = w) (e : Expr) :
    (numbers (shiftRight w e) (parent.flatMap fun a => (matchingChildren p child a).map (a ++ ·))).sum =
      (parent.map fun a => (numbers e (matchingChildren p child a)).sum).sum := by
  induction parent with
  | nil => rfl
  | cons a as ih =>
    have ha : a.length = w := hw a (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    change (numbers (shiftRight w e) (((matchingChildren p child a).map (a ++ ·)) ++
      as.flatMap fun x => (matchingChildren p child x).map (x ++ ·))).sum = _
    simp only [numbers, List.filterMap_append, List.sum_append, List.map_cons, List.sum_cons]
    have hhead : ((matchingChildren p child a).map (a ++ ·)).filterMap
        (fun r => ((shiftRight w e).eval r).number?) = numbers e (matchingChildren p child a) := by
      rw [← ha]; exact numbers_map_shiftRight a (matchingChildren p child a) e
    rw [hhead]
    exact congrArg ((numbers e (matchingChildren p child a)).sum + ·) hrest

theorem inner_join_sum_rollup (p : Pred) (parent child : Table)
    (w : Nat) (hw : ∀ a ∈ parent, a.length = w) (e : Expr) :
    (Aggregate.sum (shiftRight w e)).eval (joinRows .inner p parent child) =
      finishSum
        (parent.map fun a => (numbers e (matchingChildren p child a)).length).sum
        (parent.map fun a => (numbers e (matchingChildren p child a)).sum).sum := by
  rw [inner_join_eq_flatMap]
  simp only [Aggregate.eval, numbers_join_len p parent child w hw e,
    numbers_join_sum p parent child w hw e]

theorem inner_join_avg_rollup (p : Pred) (parent child : Table)
    (w : Nat) (hw : ∀ a ∈ parent, a.length = w) (e : Expr) :
    (Aggregate.avg (shiftRight w e)).eval (joinRows .inner p parent child) =
      finishAvg
        (parent.map fun a => (numbers e (matchingChildren p child a)).length).sum
        (parent.map fun a => (numbers e (matchingChildren p child a)).sum).sum := by
  rw [inner_join_eq_flatMap]
  simp only [Aggregate.eval, SummonDB.avg, numbers_join_len p parent child w hw e,
    numbers_join_sum p parent child w hw e]

theorem inner_join_parent_sum_scale (p : Pred) (parent child : Table)
    (w : Nat) (hw : ∀ a ∈ parent, a.length = w)
    (e : Expr) (hb : BoundedCols w e) :
    (Aggregate.sum e).eval (joinRows .inner p parent child) =
      finishSum
        (parent.map fun a =>
          match (e.eval a).number? with
          | none => 0
          | some _ => (matchingChildren p child a).length).sum
        (parent.map fun a =>
          match (e.eval a).number? with
          | none => 0
          | some q => q * ((matchingChildren p child a).length : ℚ)).sum := by
  rw [inner_join_eq_flatMap]
  have blockLen (a : Row) (ha : a.length = w) :
      (numbers e ((matchingChildren p child a).map (a ++ ·))).length =
        match (e.eval a).number? with
        | none => 0
        | some _ => (matchingChildren p child a).length := by
    have hbd : BoundedCols a.length e := ha.symm ▸ hb
    simp only [numbers, List.filterMap_map, Function.comp_def, eval_append_of_bounded hbd]
    cases (e.eval a).number? <;> simp
  have blockSum (a : Row) (ha : a.length = w) :
      (numbers e ((matchingChildren p child a).map (a ++ ·))).sum =
        match (e.eval a).number? with
        | none => 0
        | some q => q * ((matchingChildren p child a).length : ℚ) := by
    have hbd : BoundedCols a.length e := ha.symm ▸ hb
    simp only [numbers, List.filterMap_map, Function.comp_def, eval_append_of_bounded hbd]
    cases (e.eval a).number? with
    | none =>
      induction (matchingChildren p child a) with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    | some q =>
      induction (matchingChildren p child a) with
      | nil => simp
      | cons _ bs ih =>
        simp only [List.filterMap_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
        rw [ih, mul_add, mul_one, add_comm]
  have hlen : ∀ ps : Table, (∀ a ∈ ps, a.length = w) →
      (numbers e (ps.flatMap fun a => (matchingChildren p child a).map (a ++ ·))).length =
        (ps.map fun a =>
          match (e.eval a).number? with
          | none => 0
          | some _ => (matchingChildren p child a).length).sum := by
    intro ps hps
    induction ps with
    | nil => rfl
    | cons a as ih =>
      have ha : a.length = w := hps a (by simp)
      change (numbers e (((matchingChildren p child a).map (a ++ ·)) ++
        as.flatMap fun x => (matchingChildren p child x).map (x ++ ·))).length = _
      simp only [numbers, List.filterMap_append, List.length_append, List.map_cons, List.sum_cons]
      rw [show (((matchingChildren p child a).map (a ++ ·)).filterMap fun r => (e.eval r).number?).length =
            (numbers e ((matchingChildren p child a).map (a ++ ·))).length from rfl,
          blockLen a ha]
      exact congrArg _ (ih (fun x hx => hps x (by simp [hx])))
  have hsum : ∀ ps : Table, (∀ a ∈ ps, a.length = w) →
      (numbers e (ps.flatMap fun a => (matchingChildren p child a).map (a ++ ·))).sum =
        (ps.map fun a =>
          match (e.eval a).number? with
          | none => 0
          | some q => q * ((matchingChildren p child a).length : ℚ)).sum := by
    intro ps hps
    induction ps with
    | nil => rfl
    | cons a as ih =>
      have ha : a.length = w := hps a (by simp)
      change (numbers e (((matchingChildren p child a).map (a ++ ·)) ++
        as.flatMap fun x => (matchingChildren p child x).map (x ++ ·))).sum = _
      simp only [numbers, List.filterMap_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [show (((matchingChildren p child a).map (a ++ ·)).filterMap fun r => (e.eval r).number?).sum =
            (numbers e ((matchingChildren p child a).map (a ++ ·))).sum from rfl,
          blockSum a ha]
      exact congrArg _ (ih (fun x hx => hps x (by simp [hx])))
  simp only [Aggregate.eval, hlen parent hw, hsum parent hw]

/-! ## Helpers for `eraseDups` and equijoin child rollup -/

private theorem nodup_reverse {α : Type} : ∀ (acc : List α), acc.Nodup → acc.reverse.Nodup := by
  intro acc
  induction acc with
  | nil => exact id
  | cons a as ih =>
    intro h
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    have hsub : ∀ (xs : List α) (y : α), xs.Nodup → y ∉ xs → (xs ++ [y]).Nodup := by
      intro xs y
      induction xs with
      | nil => intro _ _; exact List.nodup_singleton y
      | cons x xs ihx =>
        intro hxs hy
        rw [List.nodup_cons] at hxs
        rw [List.cons_append, List.nodup_cons]
        exact ⟨fun hm => (List.mem_append.mp hm).elim hxs.1 (fun h' => hy (by simp [List.mem_singleton.mp h'])),
               ihx hxs.2 (fun hm => hy (List.mem_cons_of_mem _ hm))⟩
    exact hsub as.reverse a (ih h.2) (by simpa using h.1)

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  have loop : ∀ (ys acc : List α), acc.Nodup → (List.eraseDups.loop ys acc).Nodup := by
    intro ys
    induction ys with
    | nil => intro acc hacc; simpa [List.eraseDups.loop] using nodup_reverse acc hacc
    | cons y ys ih =>
      intro acc hacc
      unfold List.eraseDups.loop
      split
      · exact ih acc hacc
      · next h => exact ih (y :: acc) (List.nodup_cons.mpr ⟨by simpa using h, hacc⟩)
  exact loop xs [] List.nodup_nil

private theorem mem_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (y : α) :
    y ∈ xs.eraseDups ↔ y ∈ xs := by
  have loop : ∀ (ys acc : List α), y ∈ List.eraseDups.loop ys acc ↔ y ∈ ys ∨ y ∈ acc := by
    intro ys
    induction ys with
    | nil => intro acc; simp [List.eraseDups.loop]
    | cons x xs ih =>
      intro acc
      unfold List.eraseDups.loop
      split
      · next h =>
        rw [ih acc]
        have hx : x ∈ acc := by simpa using h
        constructor
        · rintro (h1 | h2)
          · exact .inl (List.mem_cons_of_mem _ h1)
          · exact .inr h2
        · rintro (h1 | h2)
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact .inr hx
            · exact .inl h1'
          · exact .inr h2
      · rw [ih (x :: acc)]
        simp only [List.mem_cons, or_assoc, or_left_comm]
  simpa [List.eraseDups] using loop xs []

private theorem filter_nodup_eq {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (key : α)
    (hnd : xs.Nodup) (hmem : key ∈ xs) : xs.filter (· == key) = [key] := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hx : x = key
    · subst hx
      have hnone : xs.filter (· == x) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by
          simp only [beq_iff_eq]
          exact fun heq => hnd.1 (heq ▸ hy)
      simp [hnone]
    · simp only [beq_iff_eq, hx, ite_false]
      exact ih hnd.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm hx))

/-- Pre-aggregate child rows into `[fk, count(*)]` using `SummonDB.Grouping`. -/
def childCountGrouping (fk : Nat) : Grouping :=
  { keys := [.col fk], calls := [{ fn := .count }] }

/-- Exactness of pre-aggregating equijoin `COUNT(*)` over a child count rollup!
Works unconditionally even with duplicate parent keys, NULL join keys, and unmatched rows. -/
theorem equijoin_count_via_child_rollup (pk fk w : Nat) (parent child : Table)
    (hw : ∀ a ∈ parent, a.length = w) (hpk : pk < w) :
    let rollup := (childCountGrouping fk).run child
    let rolledJoin := joinRows .inner (.eq (.col pk) (.col w)) parent rollup
    ((Aggregate.sum (.col (w + 1))).eval rolledJoin).getD 0 =
      (SummonDB.count (joinRows .inner (.eq (.col pk) (.col (w + fk))) parent child) : ℚ) := by
  dsimp only
  have hrollup_eq :
      (childCountGrouping fk).run child =
        ((child.map fun r => Row.atCol r fk).eraseDups).map fun key =>
          [key, Cell.num ((child.filter fun r => Row.atCol r fk == key).length : ℚ)] := by
    have h1 : (child.map fun r => [Row.atCol r fk]).eraseDups =
        ((child.map fun r => Row.atCol r fk).eraseDups).map fun k => [k] := by
      have loop : ∀ (ys acc : List Cell),
          List.eraseDups.loop (ys.map fun k => [k]) (acc.map fun k => [k]) =
            (List.eraseDups.loop ys acc).map fun k => [k] := by
        intro ys
        induction ys with
        | nil => intro acc; simp [List.eraseDups.loop, List.map_reverse]
        | cons y ys ih =>
          intro acc
          have hmem : List.elem [y] (acc.map fun k => [k]) = List.elem y acc := by
            induction acc with
            | nil => rfl
            | cons a as iha => simp [List.elem_cons, iha]
          simp only [List.map_cons, List.eraseDups.loop, hmem]
          split
          · exact ih acc
          · exact ih (y :: acc)
      simpa [List.eraseDups] using loop (child.map fun r => Row.atCol r fk) []
    have hrun : (childCountGrouping fk).run child =
        ((child.map fun r => [Row.atCol r fk]).eraseDups).map fun k =>
          k ++ [Cell.num ((child.filter fun r => [Row.atCol r fk] == k).length : ℚ)] := by
      simp [childCountGrouping, Grouping.run, project, Expr.eval, AggCall.run, orderRows, test,
        Pred.eval, Truth.accept, Aggregate.eval, SummonDB.count]
    rw [hrun, h1, List.map_map]
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_def, List.cons_append, List.nil_append]
    have hlen_eq : (child.filter fun r => [Row.atCol r fk] == [k]).length =
        (child.filter fun r => Row.atCol r fk == k).length := by
      congr 1; exact congrArg (fun p => child.filter p) (funext fun r => by simp)
    rw [hlen_eq]
  have hblock (a : Row) (ha : a.length = w) :
      let matched := (matchingChildren (.eq (.col pk) (.col w)) ((childCountGrouping fk).run child) a).map (a ++ ·)
      (numbers (.col (w + 1)) matched).length =
        (if (matchingChildren (.eq (.col pk) (.col (w + fk))) child a).isEmpty then 0 else 1) ∧
      (numbers (.col (w + 1)) matched).sum =
        ((matchingChildren (.eq (.col pk) (.col (w + fk))) child a).length : ℚ) := by
    dsimp only
    by_cases hnn : Row.atCol a pk = .null
    · have hl : ∀ b : Row, test (.eq (.col pk) (.col w)) (a ++ b) = false := fun b => by
        have hcol : Row.atCol (a ++ b) pk = .null := by
          rw [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk)]
          exact hnn
        simp [test, Pred.eval, Expr.eval, hcol, Cell.sqlEq, Truth.accept]
      have hr : ∀ b : Row, test (.eq (.col pk) (.col (w + fk))) (a ++ b) = false := fun b => by
        have hcol : Row.atCol (a ++ b) pk = .null := by
          rw [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk)]
          exact hnn
        simp [test, Pred.eval, Expr.eval, hcol, Cell.sqlEq, Truth.accept]
      simp [matchingChildren, hl, hr, numbers]
    · set key := Row.atCol a pk
      have hr_eq : matchingChildren (.eq (.col pk) (.col (w + fk))) child a =
          child.filter fun b => Row.atCol b fk == key := by
        simp only [matchingChildren]
        congr 1; funext b
        have hl : Row.atCol (a ++ b) pk = key := by
          simp [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk), key]
        have hr : Row.atCol (a ++ b) (w + fk) = Row.atCol b fk := by
          rw [← ha]; simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right a.length fk)]
        simp only [test, Pred.eval, Expr.eval, hl, hr, Cell.sqlEq, Truth.accept]
        by_cases hb : Row.atCol b fk = .null
        · simp [hb, Ne.symm hnn]
        · simp only [hnn, hb, or_self, ite_false, Option.getD_some]
          exact Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (of_decide_eq_true h).symm,
                                      fun h => decide_eq_true (beq_iff_eq.mp h).symm⟩
      have hm_eq : matchingChildren (.eq (.col pk) (.col w)) ((childCountGrouping fk).run child) a =
          (((child.map fun r => Row.atCol r fk).eraseDups).filter (· == key)).map fun k =>
            [k, Cell.num ((child.filter fun r => Row.atCol r fk == k).length : ℚ)] := by
        rw [matchingChildren, hrollup_eq, List.filter_map]
        apply congrArg (List.map fun k => [k, Cell.num ((child.filter fun r => Row.atCol r fk == k).length : ℚ)])
        congr 1; funext k
        have hl : Row.atCol (a ++ [k, Cell.num ((child.filter fun r => Row.atCol r fk == k).length : ℚ)]) pk = key := by
          simp [Row.atCol, List.getElem?_append_left (ha.symm ▸ hpk), key]
        have hr : Row.atCol (a ++ [k, Cell.num ((child.filter fun r => Row.atCol r fk == k).length : ℚ)]) w = k := by
          rw [← ha]; simp [Row.atCol, List.getElem?_append_right (Nat.le_refl a.length)]
        simp only [Function.comp_def, test, Pred.eval, Expr.eval, hl, hr, Cell.sqlEq, Truth.accept]
        by_cases hk : k = .null
        · simp [hk, Ne.symm hnn]
        · simp only [hnn, hk, or_self, ite_false, Option.getD_some]
          exact Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (of_decide_eq_true h).symm,
                                      fun h => decide_eq_true (beq_iff_eq.mp h).symm⟩
      rw [hm_eq, hr_eq]
      by_cases hmem : key ∈ child.map (fun r => Row.atCol r fk)
      · have hfilt : ((child.map fun r => Row.atCol r fk).eraseDups).filter (· == key) = [key] :=
          filter_nodup_eq _ key (eraseDups_nodup _) ((mem_eraseDups_iff _ key).mpr hmem)
        have hnonempty : (child.filter fun b => Row.atCol b fk == key).isEmpty = false := by
          obtain ⟨r, hr, hrk⟩ := List.mem_map.mp hmem
          have hrin : r ∈ child.filter fun b => Row.atCol b fk == key :=
            List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hrk⟩
          cases h : child.filter (fun b => Row.atCol b fk == key) with
          | nil => simp [h] at hrin
          | cons _ _ => rfl
        have hcol1 : Row.atCol (a ++ [key, Cell.num ((child.filter fun r => Row.atCol r fk == key).length : ℚ)]) (w + 1) =
            Cell.num ((child.filter fun r => Row.atCol r fk == key).length : ℚ) := by
          rw [← ha]; simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right a.length 1)]
        rw [hfilt, hnonempty]
        simp only [List.map_cons, List.map_nil, numbers, List.filterMap_cons, List.filterMap_nil,
          Expr.eval, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
          Bool.false_eq_true, ite_false]
        rw [hcol1]
        simp [Cell.number?, Cell.num]
      · have hfilt : ((child.map fun r => Row.atCol r fk).eraseDups).filter (· == key) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by
            simp only [beq_iff_eq]; intro heq
            exact hmem (heq ▸ (mem_eraseDups_iff _ x).mp hx)
        have hempty : (child.filter fun b => Row.atCol b fk == key) = [] :=
          List.filter_eq_nil_iff.mpr fun r hr => by
            simp only [beq_iff_eq]; intro heq
            exact hmem (List.mem_map.mpr ⟨r, hr, heq⟩)
        simp [hfilt, hempty, numbers]
  have hsum_eq : ∀ ps : Table, (∀ a ∈ ps, a.length = w) →
      (numbers (.col (w + 1)) (joinRows .inner (.eq (.col pk) (.col w)) ps ((childCountGrouping fk).run child))).sum =
        (SummonDB.count (joinRows .inner (.eq (.col pk) (.col (w + fk))) ps child) : ℚ) := by
    intro ps hps
    induction ps with
    | nil => simp [joinRows, numbers, SummonDB.count]
    | cons a as ih =>
      have ha : a.length = w := hps a (by simp)
      have hrest := ih (fun x hx => hps x (by simp [hx]))
      rw [inner_join_eq_flatMap, List.flatMap_cons, numbers, List.filterMap_append, List.sum_append]
      rw [inner_join_eq_flatMap, SummonDB.count, List.flatMap_cons, List.length_append, Nat.cast_add]
      rw [show ((((matchingChildren (.eq (.col pk) (.col w)) ((childCountGrouping fk).run child) a).map (a ++ ·)).filterMap
            fun r => (Expr.eval r (.col (w + 1))).number?).sum) =
            (numbers (.col (w + 1)) ((matchingChildren (.eq (.col pk) (.col w)) ((childCountGrouping fk).run child) a).map (a ++ ·))).sum from rfl]
      rw [(hblock a ha).2]
      simp only [List.length_map]
      rw [← inner_join_eq_flatMap (.eq (.col pk) (.col w)) as ((childCountGrouping fk).run child),
          ← inner_join_eq_flatMap (.eq (.col pk) (.col (w + fk))) as child]
      exact congrArg _ hrest
  have hfin : ∀ (n : Nat) (s : ℚ), (n = 0 → s = 0) → (finishSum n s).getD 0 = s := by
    intro n s hz
    unfold finishSum
    split_ifs with h
    · exact (hz h).symm
    · rfl
  have hzero : (numbers (.col (w + 1)) (joinRows .inner (.eq (.col pk) (.col w)) parent ((childCountGrouping fk).run child))).length = 0 →
      (numbers (.col (w + 1)) (joinRows .inner (.eq (.col pk) (.col w)) parent ((childCountGrouping fk).run child))).sum = 0 := by
    intro h0
    simp [List.eq_nil_of_length_eq_zero h0]
  rw [Aggregate.eval, hfin _ _ hzero, hsum_eq parent hw]

/-! ## Directly composable `SummonDB.DAG.Expansion` / `DAG.Rule` rewrites -/

/-- Syntactic check that an expression always evaluates to `.num _` or `.null`. -/
def isNumExpr : Expr → Bool
  | .abs _ | .add _ _ | .mul _ _ | .lit (.scalar (.num _)) | .lit (.scalar .null) => true
  | .call op _ _ => op.result == .number
  | _ => false

theorem isNumExpr_sound {e : Expr} (h : isNumExpr e = true) (r : Row) :
    (e.eval r).number?.isSome = (e.eval r != .null) := by
  have checked_num : ∀ (x : Cell),
      (DataType.number.checked x).number?.isSome = (DataType.number.checked x != .null) := by
    intro x
    unfold DataType.checked
    split
    · next ha =>
      cases x with
      | scalar sa =>
        cases sa <;> simp [DataType.number, DataType.accepts, ScalarType.accepts, Atom.kind,
          Cell.number?, Cell.null] at ha ⊢
      | _ => simp [DataType.number, DataType.accepts, Cell.null] at ha
    · simp [Cell.number?, Cell.null]
  cases e with
  | abs x =>
    simp only [Expr.eval, Cell.absolute]
    cases (x.eval r).number? <;> simp [Cell.number?, Cell.num, Cell.null]
  | add a b =>
    simp only [Expr.eval, Cell.arith]
    cases (a.eval r).number? <;> cases (b.eval r).number? <;> simp [Cell.number?, Cell.num, Cell.null]
  | mul a b =>
    simp only [Expr.eval, Cell.arith]
    cases (a.eval r).number? <;> cases (b.eval r).number? <;> simp [Cell.number?, Cell.num, Cell.null]
  | lit v =>
    cases v with
    | scalar sa =>
      cases sa <;> simp [isNumExpr] at h <;> simp [Expr.eval, Cell.number?, Cell.num, Cell.null]
    | _ => simp [isNumExpr] at h
  | call op a b =>
    simp only [isNumExpr, beq_iff_eq] at h
    simp only [Expr.eval, Builtin.eval, h]
    exact checked_num (op.raw (a.eval r) (b.eval r))
  | col _ => simp [isNumExpr] at h

/-- `DAG.Expansion` rewriting global `AVG(e)` into `SUM(e) / COUNT(e)` using
`Builtin.divide` for unconditionally numeric expressions `e` (exact even on empty / all-NULL groups!). -/
private def avgToSumDiv (_g : DAG.Graph) (spec : Grouping) (i : Nat) : DAG.Replacement :=
  match spec with
  | ⟨[], none, [⟨.avg e, false, .const true, []⟩]⟩ =>
    if isNumExpr e then
      ⟨[.project [.call .divide (.col 0) (.col 1)] 0,
        .aggregate (DAG.globalGroup [.sum e, .countExpr e]) i], 0⟩
    else DAG.Replacement.keep (.aggregate spec i)
  | _ => DAG.Replacement.keep (.aggregate spec i)

def avgToSumDivExpansion : DAG.Expansion where
  apply g n := match n with
    | .aggregate spec i => avgToSumDiv g spec i
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      change (avgToSumDiv g spec i).result db g = spec.run (DAG.read (DAG.tables db g) i)
      unfold avgToSumDiv
      split
      · next e =>
        split
        · next he =>
          simp only [DAG.Replacement.result]
          change (DAG.Node.project [.call .divide (.col 0) (.col 1)] 0).exec db
              (DAG.read (DAG.Node.exec db (DAG.read (DAG.tables db g))
                (.aggregate (DAG.globalGroup [.sum e, .countExpr e]) i) :: DAG.tables db g)) = _
          have hglobal : ∀ (fs : List Aggregate) (t : Table),
              (DAG.globalGroup fs).run t =
                [fs.map fun f => ((f.eval t).map Cell.num).getD .null] := by
            intro fs t
            simp [DAG.globalGroup, Grouping.run, project, AggCall.run, orderRows, test,
              Pred.eval, Truth.accept]
          change ((DAG.globalGroup [.sum e, .countExpr e]).run (DAG.read (DAG.tables db g) i)).map
              (project [.call .divide (.col 0) (.col 1)]) =
            (DAG.globalGroup [.avg e]).run (DAG.read (DAG.tables db g) i)
          simp only [hglobal, List.map_cons, List.map_nil, project,
            Expr.eval, Row.atCol, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Builtin.eval, Builtin.result, Builtin.raw, DataType.checked]
          set t := DAG.read (DAG.tables db g) i
          set vs := numbers e t
          set ps := present e t
          have hlen : ps.length = vs.length := by
            change (t.filter fun r => e.eval r != .null).length =
              (t.filterMap fun r => (e.eval r).number?).length
            induction t with
            | nil => rfl
            | cons r rs ih =>
              have hpt := isNumExpr_sound he r
              simp only [List.filter_cons, List.filterMap_cons]
              cases hn : (e.eval r).number? with
              | none =>
                have hnull : e.eval r = .null := by
                  simp [hn] at hpt; exact hpt
                simp [hnull, ih]
              | some q =>
                have hnn : e.eval r ≠ .null := by
                  simp [hn] at hpt; exact hpt
                simp [hnn, ih]
          simp only [Aggregate.eval, SummonDB.avg, finishAvg, finishSum]
          by_cases h0 : vs.length = 0
          · have hv_nil : numbers e t = [] := List.eq_nil_of_length_eq_zero h0
            have hp_nil : present e t = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
            simp [hv_nil, hp_nil, SummonDB.count, Cell.number?, Cell.num, DataType.number,
              DataType.accepts, Cell.null]
          · have hv_ne : numbers e t ≠ [] := fun h => h0 (by simp [vs, h])
            have hp_ne : present e t ≠ [] := fun h => h0 (by rw [← hlen]; simp [ps, h])
            have hne : ((present e t).length : ℚ) ≠ 0 := by
              rw [show (present e t).length = (numbers e t).length from hlen]
              exact Nat.cast_ne_zero.mpr h0
            have hq : ((present e t).length : ℚ) = ((numbers e t).length : ℚ) := by
              exact_mod_cast hlen
            simp [hv_ne, hp_ne, SummonDB.count, Cell.number?, Cell.num, Cell.arith, hne, hq,
              DataType.number, DataType.accepts, ScalarType.accepts, Atom.kind]
        · rfl
      · rfl
    | _ => rfl

def avgToSumDivRule : DAG.Rule :=
  .ofExpansion
    ⟨"factor.avg-to-sum-div", "aggregate", [.explore], 27,
      fun | .aggregate ⟨[], none, [⟨.avg e, false, .const true, []⟩]⟩ _ => isNumExpr e | _ => false⟩
    avgToSumDivExpansion

/-- `DAG.Expansion` pushing child `COUNT(*)` rollup below an equijoin when the parent
node is a `.project` fixing the parent width `w := es.length`. -/
private def equijoinCountRollup (g : DAG.Graph) (spec : Grouping) (i : Nat) : DAG.Replacement :=
  let keep := DAG.Replacement.keep (.aggregate spec i)
  if spec = DAG.globalGroup [.count] then
    match DAG.prior g i with
    | .join .inner (.eq (.col pk) (.col fk)) a b =>
      match DAG.prior g a with
      | .project es _ =>
        let w := es.length
        if pk < w && w ≤ fk then
          ⟨[.project [.call (.coalesce .number) (.col 0) (.lit (.num 0))] 0,
            .aggregate (DAG.globalGroup [.sum (.col (w + 1))]) 0,
            .join .inner (.eq (.col pk) (.col w)) (a + 1) 0,
            .aggregate (childCountGrouping (fk - w)) b], 0⟩
        else keep
      | _ => keep
    | _ => keep
  else keep

def equijoinCountRollupExpansion : DAG.Expansion where
  apply g n := match n with
    | .aggregate spec i => equijoinCountRollup g spec i
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      change (equijoinCountRollup g spec i).result db g = spec.run (DAG.read (DAG.tables db g) i)
      unfold equijoinCountRollup
      dsimp only
      split
      · next hspec =>
        subst spec
        split
        · next pk fk a b hi =>
          split
          · next es p' ha =>
            split
            · next hcond =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨hpk, hfk⟩ := hcond
              set w := es.length
              set fk' := fk - w
              have hwf : w + fk' = fk := Nat.add_sub_of_le hfk
              have hlen : ∀ r ∈ DAG.read (DAG.tables db g) a, r.length = w := by
                intro r hr
                rw [← DAG.prior_exec db g a, ha] at hr
                obtain ⟨src, _, rfl⟩ := List.mem_map.mp hr
                simp [project, w]
              rw [← DAG.prior_exec db g i, hi]
              let rolled := (childCountGrouping fk').run (DAG.read (DAG.tables db g) b)
              let rolledJoin := joinRows .inner (.eq (.col pk) (.col w)) (DAG.read (DAG.tables db g) a) rolled
              have hres := equijoin_count_via_child_rollup pk fk' w
                (DAG.read (DAG.tables db g) a) (DAG.read (DAG.tables db g) b) hlen hpk
              dsimp only at hres
              rw [hwf] at hres
              change ((DAG.globalGroup [.sum (.col (w + 1))]).run rolledJoin).map
                  (project [.call (.coalesce .number) (.col 0) (.lit (.num 0))]) =
                (DAG.globalGroup [.count]).run (joinRows .inner (.eq (.col pk) (.col fk))
                  (DAG.read (DAG.tables db g) a) (DAG.read (DAG.tables db g) b))
              have hglobal : ∀ (f : Aggregate) (t : Table),
                  (DAG.globalGroup [f]).run t = [[((f.eval t).map Cell.num).getD .null]] := by
                intro f t
                simp [DAG.globalGroup, Grouping.run, project, AggCall.run, orderRows, test,
                  Pred.eval, Truth.accept]
              rw [hglobal, hglobal]
              simp only [List.map_cons, List.map_nil, project, Expr.eval, Row.atCol,
                List.getElem?_cons_zero, Option.getD_some, Builtin.eval, Builtin.result,
                Builtin.raw, DataType.checked]
              cases hsum : (Aggregate.sum (.col (w + 1))).eval rolledJoin with
              | none =>
                rw [hsum] at hres
                change (0 : ℚ) = (SummonDB.count (joinRows .inner (.eq (.col pk) (.col fk))
                  (DAG.read (DAG.tables db g) a) (DAG.read (DAG.tables db g) b)) : ℚ) at hres
                have hz : SummonDB.count (joinRows .inner (.eq (.col pk) (.col fk))
                    (DAG.read (DAG.tables db g) a) (DAG.read (DAG.tables db g) b)) = 0 := by
                  exact_mod_cast hres.symm
                simp [Aggregate.eval, hz, DataType.number, DataType.accepts, ScalarType.accepts,
                  Atom.kind, Cell.null, Cell.num]
              | some q =>
                rw [hsum] at hres
                change q = (SummonDB.count (joinRows .inner (.eq (.col pk) (.col fk))
                  (DAG.read (DAG.tables db g) a) (DAG.read (DAG.tables db g) b)) : ℚ) at hres
                simp [Aggregate.eval, hres, DataType.number, DataType.accepts, ScalarType.accepts,
                  Atom.kind, Cell.null, Cell.num]
            · rfl
          · rfl
        · rfl
      · rfl
    | _ => rfl

def equijoinCountRollupRule : DAG.Rule :=
  .ofExpansion
    ⟨"factor.equijoin-count-rollup", "aggregate", [.explore], 31,
      fun | .aggregate spec _ => spec == DAG.globalGroup [.count] | _ => false⟩
    equijoinCountRollupExpansion

/-- Combined factorized rollup rules ready for direct registration in `DAG.aggregateFamily` /
`Optimizer.optimize`. -/
def rollupRules : List DAG.Rule :=
  [avgToSumDivRule, equijoinCountRollupRule]

end SummonDB.Factorization.Rollup
