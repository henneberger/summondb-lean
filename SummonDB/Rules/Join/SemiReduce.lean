import SummonDB.Rewrite.Expansion
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Predicate.Remap
import SummonDB.Metadata.Width

namespace SummonDB.DAG

/-!
# Verified Semi-Join Reduction (`join.semi-reduce`)

Converts `.join .inner p l r` to `.join .semi p l r` when row multiplicity from `r`
is irrelevant and no outer expression references right-hand columns:

1. **Duplicate-insensitive aggregation (`calls = []`)**:
   - `aggregate spec (join .inner p l r)` → `aggregate spec (join .semi p l r)`
     when `spec.calls = []`, `l` has certified uniform width `wl`, and all grouping keys
     only reference columns `< wl`.
   - `aggregate spec (project es (join .inner p l r))` →
     `aggregate spec (project es (join .semi p l r))`
     when `spec.calls = []` and `es` only references columns `< wl`.
2. **Existence joins (`semi` / `anti`) on the right child**:
   - `join k q outer (join .inner p l r)` → `join k q outer (join .semi p l r)`
     for `k ∈ {.semi, .anti}` when `outer` has width `wo`, `l` has width `wl`, and `q`
     only references columns `< wo + wl`.
   - Same for `correlate k q fetch outer (join .inner p l r)` (for any `fetch`).
3. **Existence joins (`semi` / `anti`) on the left child under `aggregate` (`calls = []`)**:
   - `aggregate spec (join k q (join .inner p l r) right)` →
     `aggregate spec (join k (predShiftOutMiddle wl wr q) (join .semi p l r) right)`
     when `spec.calls = []`, `l` has width `wl`, `r` has width `wr`, `spec.keys` only
     references columns `< wl`, and `q` does not reference columns `[wl, wl + wr)`.
   - Same with an intervening `project es` whose expressions only reference columns `< wl`.

All rewrites preserve exact ordered output (`=`), with zero `sorry` and no `native_decide`.
-/

/-! ## 1. Middle-column exclusion and index shifting -/

/-- Whether every column index in `e` lies outside `[lo, lo + span)`. -/
def exprColsOutside (lo span : Nat) : Expr → Bool
  | .abs x => exprColsOutside lo span x
  | .lit _ => true
  | .col i => decide (i < lo ∨ lo + span ≤ i)
  | .add a b | .mul a b | .call _ a b =>
    exprColsOutside lo span a && exprColsOutside lo span b

/-- Whether every column index in `p` lies outside `[lo, lo + span)`. -/
def predColsOutside (lo span : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprColsOutside lo span a
  | .notDistinct a b | .gt a b | .eq a b =>
    exprColsOutside lo span a && exprColsOutside lo span b
  | .and a b | .or a b => predColsOutside lo span a && predColsOutside lo span b
  | .neg p => predColsOutside lo span p

/-- Shift column references at or above `lo + span` down by `span`. -/
def exprShiftOutMiddle (lo span : Nat) : Expr → Expr
  | .abs x => .abs (exprShiftOutMiddle lo span x)
  | .lit v => .lit v
  | .col i => .col (if i < lo then i else i - span)
  | .add a b => .add (exprShiftOutMiddle lo span a) (exprShiftOutMiddle lo span b)
  | .mul a b => .mul (exprShiftOutMiddle lo span a) (exprShiftOutMiddle lo span b)
  | .call op a b => .call op (exprShiftOutMiddle lo span a) (exprShiftOutMiddle lo span b)

/-- Shift predicate column references outside `[lo, lo + span)` down by `span`. -/
def predShiftOutMiddle (lo span : Nat) (p : Pred) : Pred :=
  p.mapExpr (exprShiftOutMiddle lo span)

theorem expr_eval_shiftOutMiddle (a b c : Row) :
    ∀ e : Expr, exprColsOutside a.length b.length e = true →
      (exprShiftOutMiddle a.length b.length e).eval (a ++ c) = e.eval ((a ++ b) ++ c)
  | .abs x, h => by
    simp [exprShiftOutMiddle, Expr.eval, expr_eval_shiftOutMiddle a b c x h]
  | .lit _, _ => rfl
  | .col i, h => by
    have hi : i < a.length ∨ a.length + b.length ≤ i := of_decide_eq_true h
    simp only [exprShiftOutMiddle, Expr.eval, Row.atCol]
    rcases hi with hlt | hge
    · simp only [if_pos hlt]
      rw [List.getElem?_append_left hlt, List.append_assoc, List.getElem?_append_left hlt]
    · have hnlt : ¬ i < a.length := by omega
      simp only [if_neg hnlt]
      rw [List.getElem?_append_right (by omega : a.length ≤ i - b.length),
        List.getElem?_append_right (by simp; omega : (a ++ b).length ≤ i)]
      simp only [List.length_append]
      have hidx : i - b.length - a.length = i - (a.length + b.length) := by omega
      rw [hidx]
  | .add x y, h => by
    simp only [exprColsOutside, Bool.and_eq_true] at h
    simp [exprShiftOutMiddle, Expr.eval,
      expr_eval_shiftOutMiddle a b c x h.1, expr_eval_shiftOutMiddle a b c y h.2]
  | .mul x y, h => by
    simp only [exprColsOutside, Bool.and_eq_true] at h
    simp [exprShiftOutMiddle, Expr.eval,
      expr_eval_shiftOutMiddle a b c x h.1, expr_eval_shiftOutMiddle a b c y h.2]
  | .call op x y, h => by
    simp only [exprColsOutside, Bool.and_eq_true] at h
    simp [exprShiftOutMiddle, Expr.eval,
      expr_eval_shiftOutMiddle a b c x h.1, expr_eval_shiftOutMiddle a b c y h.2]

theorem pred_eval_shiftOutMiddle (a b c : Row) (p : Pred)
    (h : predColsOutside a.length b.length p = true) :
    (predShiftOutMiddle a.length b.length p).eval (a ++ c) = p.eval ((a ++ b) ++ c) := by
  induction p with
  | const _ | unknown => rfl
  | isNull x =>
    simp [predShiftOutMiddle, Pred.mapExpr, Pred.eval,
      expr_eval_shiftOutMiddle a b c x h]
  | notDistinct x y | gt x y | eq x y =>
    simp only [predColsOutside, Bool.and_eq_true] at h
    simp [predShiftOutMiddle, Pred.mapExpr, Pred.eval,
      expr_eval_shiftOutMiddle a b c x h.1, expr_eval_shiftOutMiddle a b c y h.2]
  | and p q ihp ihq =>
    simp only [predColsOutside, Bool.and_eq_true] at h
    unfold predShiftOutMiddle at ihp ihq ⊢
    simp only [Pred.mapExpr, Pred.eval, ihp h.1, ihq h.2]
  | or p q ihp ihq =>
    simp only [predColsOutside, Bool.and_eq_true] at h
    unfold predShiftOutMiddle at ihp ihq ⊢
    simp only [Pred.mapExpr, Pred.eval, ihp h.1, ihq h.2]
  | neg p ih =>
    unfold predShiftOutMiddle at ih ⊢
    simp only [Pred.mapExpr, Pred.eval, ih h]

theorem test_shiftOutMiddle (a b c : Row) (p : Pred)
    (h : predColsOutside a.length b.length p = true) :
    test (predShiftOutMiddle a.length b.length p) (a ++ c) = test p ((a ++ b) ++ c) :=
  congrArg Truth.accept (pred_eval_shiftOutMiddle a b c p h)

/-! ## 2. Duplicate-insensitive / `eraseDups` factorization lemmas -/

private theorem eraseDups_loop_skip_replicate {β : Type} [BEq β] [LawfulBEq β]
    (v : β) (l r : List β) (h : v ∈ r) :
    ∀ k : Nat, List.eraseDups.loop (List.replicate k v ++ l) r = List.eraseDups.loop l r
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, List.eraseDups.loop]
    simp only [List.elem_eq_contains, List.contains_iff_mem.mpr h]
    exact eraseDups_loop_skip_replicate v l r h k

private theorem eraseDups_loop_flatMap_replicate {β γ : Type} [BEq β] [LawfulBEq β]
    (xs : List γ) (f : γ → β) (n : γ → Nat) (acc : List β) :
    List.eraseDups.loop (xs.flatMap fun x => List.replicate (n x) (f x)) acc =
      List.eraseDups.loop (xs.flatMap fun x => if n x = 0 then [] else [f x]) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases hn : n x with
    | zero => simpa using ih acc
    | succ k =>
      simp only [List.replicate_succ, List.cons_append, Nat.succ_ne_zero, ↓reduceIte,
        List.singleton_append]
      rw [List.eraseDups.loop, List.eraseDups.loop]
      by_cases h : f x ∈ acc
      · simp only [List.elem_eq_contains, List.contains_iff_mem.mpr h, List.nil_append]
        rw [eraseDups_loop_skip_replicate (f x) _ acc h k, ih acc]
      · have hf : acc.contains (f x) = false :=
          Bool.eq_false_iff.mpr (List.contains_iff_mem.not.mpr h)
        simp only [List.elem_eq_contains, hf, List.nil_append]
        rw [eraseDups_loop_skip_replicate (f x) _ (f x :: acc) (List.mem_cons_self ..) k,
          ih (f x :: acc)]

theorem eraseDups_flatMap_replicate {β γ : Type} [BEq β] [LawfulBEq β]
    (xs : List γ) (f : γ → β) (n : γ → Nat) :
    (xs.flatMap fun x => List.replicate (n x) (f x)).eraseDups =
      (xs.flatMap fun x => if n x = 0 then [] else [f x]).eraseDups :=
  eraseDups_loop_flatMap_replicate xs f n []

private theorem inner_flatMap_eq (p : Pred) (l r : Table) :
    joinRows .inner p l r none =
      l.flatMap (fun a => (r.filter fun b => test p (a ++ b)).map (a ++ ·)) := by
  simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl

private theorem limitRows_isEmpty (fetch : Option Nat) (xs : Table) :
    (limitRows fetch xs).isEmpty = (fetch == some 0 || xs.isEmpty) := by
  cases fetch with
  | none => simp [limitRows]
  | some n =>
    cases n with
    | zero => simp [limitRows]
    | succ k => cases xs <;> simp [limitRows]

private theorem project_append_left_eq (es : List Expr) (a b : Row)
    (hes : es.all (exprColsBelow a.length) = true) :
    SummonDB.project es (a ++ b) = SummonDB.project es a := by
  unfold SummonDB.project
  apply List.map_congr_left
  intro e he
  exact expr_eval_append_left a b e (List.all_eq_true.mp hes e he)

private theorem eraseDups_map_inner_eq_semi (p : Pred) (l r : Table) (f : Row → Row)
    (hf : ∀ a ∈ l, ∀ b ∈ r, f (a ++ b) = f a) :
    ((joinRows .inner p l r none).map f).eraseDups =
      ((joinRows .semi p l r none).map f).eraseDups := by
  rw [inner_flatMap_eq]
  simp only [joinRows, limitRows, List.map_flatMap]
  let n : Row → Nat := fun a => (r.filter fun b => test p (a ++ b)).length
  have hlhs :
      (l.flatMap fun a => ((r.filter fun b => test p (a ++ b)).map (a ++ ·)).map f) =
        l.flatMap fun a => List.replicate (n a) (f a) := by
    apply List.flatMap_congr
    intro a ha
    rw [List.map_map]
    have hconst : ∀ ys : Table, (∀ y ∈ ys, y ∈ r) →
        ys.map (f ∘ (a ++ ·)) = List.replicate ys.length (f a) := by
      intro ys hys
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.map_cons, Function.comp_apply, List.length_cons, List.replicate_succ,
          hf a ha y (hys y (List.mem_cons_self ..)),
          ih (fun z hz => hys z (List.mem_cons_of_mem y hz))]
    exact hconst _ (fun y hy => (List.mem_filter.mp hy).1)
  have hrhs :
      (l.filter fun a => !(r.filter fun b => test p (a ++ b)).isEmpty).map f =
        l.flatMap fun a => if n a = 0 then [] else [f a] := by
    clear hlhs hf
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      have hcond : (!(r.filter fun b => test p (a ++ b)).isEmpty) = true ↔ n a ≠ 0 := by
        simp only [n]
        cases r.filter (fun b => test p (a ++ b)) <;> simp
      by_cases hz : n a = 0
      · have hf : (!(r.filter fun b => test p (a ++ b)).isEmpty) = false := by
          cases hv : (!(r.filter fun b => test p (a ++ b)).isEmpty)
          · rfl
          · exact absurd hz (hcond.mp hv)
        simp [hf, hz, ih]
      · have ht : (!(r.filter fun b => test p (a ++ b)).isEmpty) = true := hcond.mpr hz
        simp [ht, hz, ih]
  rw [hlhs, hrhs]
  exact eraseDups_flatMap_replicate l f n

/-! ## 3. Core exact-equality semi-join reduction theorems -/

/-- Exact order-preserving reduction of `aggregate` with `calls = []` over `join .inner`
to `join .semi` when all grouping keys only read left columns. -/
theorem aggregate_calls_nil_inner_eq_semi (spec : Grouping) (p : Pred) (l r : Table) (wl : Nat)
    (hcalls : spec.calls = [])
    (hl : ∀ a ∈ l, a.length = wl)
    (hkeys : spec.keys.all (exprColsBelow wl) = true) :
    spec.run (joinRows .inner p l r none) = spec.run (joinRows .semi p l r none) := by
  unfold Grouping.run
  apply List.flatMap_congr
  intro indices _
  let keyFn : Row → Row := fun row =>
    (SummonDB.project spec.keys row).zipIdx.map fun (x, i) =>
      if indices.contains i then x else Cell.null
  have hdedup : ((joinRows .inner p l r none).map keyFn).eraseDups =
      ((joinRows .semi p l r none).map keyFn).eraseDups :=
    eraseDups_map_inner_eq_semi p l r keyFn fun a ha b _ => by
      simp only [keyFn, project_append_left_eq spec.keys a b (hl a ha ▸ hkeys)]
  simp only [hcalls, List.map_nil, List.append_nil]
  congr 1
  split
  · rfl
  · exact hdedup

/-- Exact order-preserving reduction when a left-only `project es` sits between
`aggregate` (`calls = []`) and `join .inner`. -/
theorem aggregate_calls_nil_project_inner_eq_semi (spec : Grouping) (es : List Expr)
    (p : Pred) (l r : Table) (wl : Nat)
    (hcalls : spec.calls = [])
    (hl : ∀ a ∈ l, a.length = wl)
    (hes : es.all (exprColsBelow wl) = true) :
    spec.run ((joinRows .inner p l r none).map (SummonDB.project es)) =
      spec.run ((joinRows .semi p l r none).map (SummonDB.project es)) := by
  unfold Grouping.run
  apply List.flatMap_congr
  intro indices _
  let keyFn : Row → Row := fun row =>
    (SummonDB.project spec.keys (SummonDB.project es row)).zipIdx.map fun (x, i) =>
      if indices.contains i then x else Cell.null
  have hdedup :
      (((joinRows .inner p l r none).map (SummonDB.project es)).map
        fun row => (SummonDB.project spec.keys row).zipIdx.map fun (x, i) =>
          if indices.contains i then x else Cell.null).eraseDups =
      (((joinRows .semi p l r none).map (SummonDB.project es)).map
        fun row => (SummonDB.project spec.keys row).zipIdx.map fun (x, i) =>
          if indices.contains i then x else Cell.null).eraseDups := by
    rw [List.map_map, List.map_map]
    exact eraseDups_map_inner_eq_semi p l r keyFn fun a ha b _ => by
      change (SummonDB.project spec.keys (SummonDB.project es (a ++ b))).zipIdx.map _ =
        (SummonDB.project spec.keys (SummonDB.project es a)).zipIdx.map _
      rw [project_append_left_eq es a b (hl a ha ▸ hes)]
  simp only [hcalls, List.map_nil, List.append_nil]
  congr 1
  split
  · rfl
  · exact hdedup

/-- Exact order-preserving reduction of `semi`/`anti` join (or `correlate` with any `fetch`)
when its right child is `join .inner p l r` and `q` only references columns of `outer` and `l`. -/
theorem join_existence_right_inner_eq_semi (k : JoinKind) (hk : k = .semi ∨ k = .anti)
    (q p : Pred) (outer l r : Table) (wo wl : Nat) (fetch : Option Nat := none)
    (ho : ∀ o ∈ outer, o.length = wo)
    (hl : ∀ a ∈ l, a.length = wl)
    (hq : predColsBelow (wo + wl) q = true) :
    joinRows k q outer (joinRows .inner p l r none) fetch =
      joinRows k q outer (joinRows .semi p l r none) fetch := by
  have hempty : ∀ o ∈ outer,
      ((joinRows .inner p l r none).filter fun x => test q (o ++ x)).isEmpty =
        ((joinRows .semi p l r none).filter fun a => test q (o ++ a)).isEmpty := by
    intro o ho_mem
    have hlen_o : o.length = wo := ho o ho_mem
    have hisEmpty_iff : ∀ xs : Table, xs.isEmpty = true ↔ ∀ x, x ∈ xs → False := by
      intro xs; cases xs with
      | nil => simp
      | cons a tl => exact ⟨fun h => by simp at h, fun h => absurd (List.mem_cons_self ..) (h a)⟩
    apply Bool.eq_iff_iff.mpr
    rw [hisEmpty_iff, hisEmpty_iff]
    constructor
    · intro hno a ha
      have ha_mem := List.mem_filter.mp ha
      simp only [joinRows, limitRows, List.mem_filter] at ha_mem
      rcases ha_mem with ⟨⟨ha_l, hne⟩, hqa⟩
      cases hfilt : r.filter (fun b => test p (a ++ b)) with
      | nil => simp [hfilt] at hne
      | cons b rest =>
        have hb := List.mem_filter.mp (hfilt ▸ List.mem_cons_self ..)
        have hmem_in : a ++ b ∈ joinRows .inner p l r none := by
          simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map]
          exact ⟨⟨a, ha_l, b, hb.1, rfl⟩, hb.2⟩
        have hqab : test q (o ++ (a ++ b)) = true := by
          rw [← List.append_assoc]
          have hpref : predColsBelow (o ++ a).length q = true := by
            rw [List.length_append, hlen_o, hl a ha_l]; exact hq
          have heq := congrArg Truth.accept (pred_eval_append_left (o ++ a) b q hpref)
          exact heq.trans hqa
        exact hno (a ++ b) (List.mem_filter.mpr ⟨hmem_in, hqab⟩)
    · intro hno ab hab
      have hab_mem := List.mem_filter.mp hab
      simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hab_mem
      rcases hab_mem with ⟨⟨⟨a, ha_l, b, hb_r, rfl⟩, hpab⟩, hqab⟩
      have hne : !(r.filter fun y => test p (a ++ y)).isEmpty = true := by
        have hmem : b ∈ r.filter (fun y => test p (a ++ y)) := List.mem_filter.mpr ⟨hb_r, hpab⟩
        cases hfilt : r.filter (fun y => test p (a ++ y)) with
        | nil => rw [hfilt] at hmem; cases hmem
        | cons _ _ => rfl
      have hmem_semi : a ∈ joinRows .semi p l r none := by
        simp only [joinRows, limitRows, List.mem_filter]
        exact ⟨ha_l, by simpa using hne⟩
      have hqa : test q (o ++ a) = true := by
        rw [← List.append_assoc] at hqab
        have hpref : predColsBelow (o ++ a).length q = true := by
          rw [List.length_append, hlen_o, hl a ha_l]; exact hq
        have heq := congrArg Truth.accept (pred_eval_append_left (o ++ a) b q hpref)
        exact heq.symm.trans hqab
      exact hno a (List.mem_filter.mpr ⟨hmem_semi, hqa⟩)
  have he' : ∀ o ∈ outer,
      (limitRows fetch ((joinRows .inner p l r none).filter fun x => test q (o ++ x))).isEmpty =
        (limitRows fetch ((joinRows .semi p l r none).filter fun x => test q (o ++ x))).isEmpty := by
    intro o ho_mem
    rw [limitRows_isEmpty, limitRows_isEmpty, hempty o ho_mem]
  rcases hk with rfl | rfl
  · simp only [joinRows]
    exact List.filter_congr fun o ho_mem => congrArg (!·) (he' o ho_mem)
  · simp only [joinRows]
    exact List.filter_congr fun o ho_mem => he' o ho_mem

/-- Exact order-preserving reduction when `aggregate` (`calls = []`) sits over
`join k q (join .inner p l r) right` (`k ∈ {.semi, .anti}`), `spec.keys` only references
columns of `l`, and `q` avoids columns of `r` (shifting `right` column indices down by `wr`). -/
theorem aggregate_calls_nil_existence_left_inner_eq_semi
    (k : JoinKind) (hk : k = .semi ∨ k = .anti)
    (spec : Grouping) (q p : Pred) (l r right : Table) (wl wr : Nat)
    (hcalls : spec.calls = [])
    (hl : ∀ a ∈ l, a.length = wl)
    (hr : ∀ b ∈ r, b.length = wr)
    (hkeys : spec.keys.all (exprColsBelow wl) = true)
    (hq : predColsOutside wl wr q = true) :
    spec.run (joinRows k q (joinRows .inner p l r none) right none) =
      spec.run (joinRows k (predShiftOutMiddle wl wr q) (joinRows .semi p l r none) right none) := by
  let q' := predShiftOutMiddle wl wr q
  have htest : ∀ a ∈ l, ∀ b ∈ r, ∀ c ∈ right,
      test q' (a ++ c) = test q ((a ++ b) ++ c) := by
    intro a ha b hb c _
    have hq_ab : predColsOutside a.length b.length q = true := by
      rw [hl a ha, hr b hb]; exact hq
    simpa [q', hl a ha, hr b hb] using test_shiftOutMiddle a b c q hq_ab
  have hflat_filter : ∀ (xs : Table) (cond : Row → Bool) (fn : Row → Table),
      (xs.filter cond).flatMap fn = xs.flatMap fun a => if cond a then fn a else [] := by
    intro xs cond fn
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      cases cond a <;> simp [ih]
  let keepL : Row → Bool := fun a =>
    let em := (right.filter fun c => test q' (a ++ c)).isEmpty
    match k with | .semi => !em | _ => em
  have hleft_filt :
      joinRows k q (joinRows .inner p l r none) right none =
        joinRows .inner p (l.filter keepL) r none := by
    rw [inner_flatMap_eq, inner_flatMap_eq]
    rcases hk with rfl | rfl
    · simp only [joinRows, limitRows, List.filter_flatMap, hflat_filter]
      apply List.flatMap_congr
      intro a ha
      rw [List.filter_map]
      cases hkeep : keepL a with
      | true =>
        simp only [↓reduceIte]
        congr 1
        rw [List.filter_eq_self]
        intro b hb
        have hbf := (List.mem_filter.mp hb).1
        have heq : (right.filter fun c => test q ((a ++ b) ++ c)) =
            right.filter fun c => test q' (a ++ c) :=
          List.filter_congr fun c hc => (htest a ha b hbf c hc).symm
        dsimp only [Function.comp_apply]
        rw [heq]; exact hkeep
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnil : (r.filter (fun b => test p (a ++ b))).filter
            ((fun x => !(right.filter fun c => test q (x ++ c)).isEmpty) ∘ (a ++ ·)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb
          have hbf := (List.mem_filter.mp hb).1
          have heq : (right.filter fun c => test q ((a ++ b) ++ c)) =
              right.filter fun c => test q' (a ++ c) :=
            List.filter_congr fun c hc => (htest a ha b hbf c hc).symm
          simp only [Function.comp_apply, heq]
          simpa [keepL] using hkeep
        simp [hnil]
    · simp only [joinRows, limitRows, List.filter_flatMap, hflat_filter]
      apply List.flatMap_congr
      intro a ha
      rw [List.filter_map]
      cases hkeep : keepL a with
      | true =>
        simp only [↓reduceIte]
        congr 1
        rw [List.filter_eq_self]
        intro b hb
        have hbf := (List.mem_filter.mp hb).1
        have heq : (right.filter fun c => test q ((a ++ b) ++ c)) =
            right.filter fun c => test q' (a ++ c) :=
          List.filter_congr fun c hc => (htest a ha b hbf c hc).symm
        change (right.filter fun c => test q ((a ++ b) ++ c)).isEmpty = true
        rw [heq]; exact hkeep
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnil : (r.filter (fun b => test p (a ++ b))).filter
            ((fun x => (right.filter fun c => test q (x ++ c)).isEmpty) ∘ (a ++ ·)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb
          have hbf := (List.mem_filter.mp hb).1
          have heq : (right.filter fun c => test q ((a ++ b) ++ c)) =
              right.filter fun c => test q' (a ++ c) :=
            List.filter_congr fun c hc => (htest a ha b hbf c hc).symm
          simp only [Function.comp_apply, heq]
          simpa [keepL] using hkeep
        simp [hnil]
  have hsemi_comm :
      joinRows k q' (joinRows .semi p l r none) right none =
        joinRows .semi p (l.filter keepL) r none := by
    rcases hk with rfl | rfl <;>
      simp only [joinRows, limitRows, List.filter_filter, keepL] <;>
      exact List.filter_congr fun _ _ => Bool.and_comm ..
  rw [hleft_filt, hsemi_comm]
  exact aggregate_calls_nil_inner_eq_semi spec p (l.filter keepL) r wl hcalls
    (fun a ha => hl a (List.mem_filter.mp ha).1) hkeys

/-! ## 4. Executable `Expansion`, `Pass`, and `Rule` (`join.semi-reduce`) -/

private def semiWidthAt (g : Graph) (idx : Nat) : Option Nat :=
  read (tabulate rowWidthProperty.derive g) idx

private theorem read_res_agg_join_left (db : DB) (g : Graph) (spec : Grouping)
    (k : JoinKind) (q p : Pred) (right l r : Nat) :
    Replacement.result ⟨[.aggregate spec 0, .join k q 0 (right + 1), .join .semi p l r], 0⟩ db g =
      spec.run (joinRows k q (joinRows .semi p (read (tables db g) l) (read (tables db g) r))
        (read (tables db g) right)) := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, Node.exec, read_cons]
  rfl

private theorem read_res_join_right (db : DB) (g : Graph) (k : JoinKind) (q p : Pred)
    (i l r : Nat) :
    Replacement.result ⟨[.join k q (i + 1) 0, .join .semi p l r], 0⟩ db g =
      joinRows k q (read (tables db g) i)
        (joinRows .semi p (read (tables db g) l) (read (tables db g) r)) := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, Node.exec, read_cons]
  rfl

private theorem read_res_corr_right (db : DB) (g : Graph) (k : JoinKind) (q p : Pred)
    (fetch : Option Nat) (i l r : Nat) :
    Replacement.result ⟨[.correlate k q fetch (i + 1) 0, .join .semi p l r], 0⟩ db g =
      joinRows k q (read (tables db g) i)
        (joinRows .semi p (read (tables db g) l) (read (tables db g) r)) fetch := by
  simp [Replacement.result, List.cons_append, List.nil_append, tables_cons, Node.exec, read_cons]
  rfl

/-- `Expansion` implementing verified semi-join reduction (`join.semi-reduce`). -/
def semiReduceExpansion : Expansion where
  apply g n := match n with
    | .aggregate spec idx =>
      if spec.calls.isEmpty then
        match prior g idx with
        | .join k q left right =>
          match k with
          | .inner =>
            match semiWidthAt g left with
            | some wl =>
              if spec.keys.all (exprColsBelow wl) then
                ⟨[.aggregate spec 0, .join .semi q left right], 0⟩
              else .keep n
            | none => .keep n
          | .semi | .anti =>
            match prior g left with
            | .join .inner p l r =>
              match semiWidthAt g l, semiWidthAt g r with
              | some wl, some wr =>
                if spec.keys.all (exprColsBelow wl) && predColsOutside wl wr q then
                  ⟨[.aggregate spec 0,
                    .join k (predShiftOutMiddle wl wr q) 0 (right + 1),
                    .join .semi p l r], 0⟩
                else .keep n
              | _, _ => .keep n
            | _ => .keep n
          | _ => .keep n
        | .project es j =>
          match prior g j with
          | .join .inner p l r =>
            match semiWidthAt g l with
            | some wl =>
              if es.all (exprColsBelow wl) then
                ⟨[.aggregate spec 0, .project es 0, .join .semi p l r], 0⟩
              else .keep n
            | none => .keep n
          | _ => .keep n
        | _ => .keep n
      else .keep n
    | .join k q i j =>
      match k with
      | .semi | .anti =>
        match prior g j with
        | .join .inner p l r =>
          match semiWidthAt g i, semiWidthAt g l with
          | some wo, some wl =>
            if predColsBelow (wo + wl) q then
              ⟨[.join k q (i + 1) 0, .join .semi p l r], 0⟩
            else .keep n
          | _, _ => .keep n
        | _ => .keep n
      | _ => .keep n
    | .correlate k q fetch i j =>
      match k with
      | .semi | .anti =>
        match prior g j with
        | .join .inner p l r =>
          match semiWidthAt g i, semiWidthAt g l with
          | some wo, some wl =>
            if predColsBelow (wo + wl) q then
              ⟨[.correlate k q fetch (i + 1) 0, .join .semi p l r], 0⟩
            else .keep n
          | _, _ => .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | aggregate spec idx =>
      dsimp only
      split
      · next hcalls_b =>
        have hcalls : spec.calls = [] := List.isEmpty_iff.mp hcalls_b
        have hidx : read (tables db g) idx = (prior g idx).exec db (read (tables db g)) :=
          (prior_exec db g idx).symm
        cases hpi : prior g idx with
        | join k q left right =>
          rw [hpi] at hidx
          cases k with
          | inner =>
            dsimp only
            cases hw : semiWidthAt g left with
            | none => rfl
            | some wl =>
              dsimp only
              split
              · next hkeys =>
                have hl := rowWidthProperty.correct db trivial g left wl hw
                change spec.run (joinRows .semi q (read (tables db g) left) (read (tables db g) right)) =
                  spec.run (read (tables db g) idx)
                rw [hidx]
                exact (aggregate_calls_nil_inner_eq_semi spec q _ _ wl hcalls hl hkeys).symm
              · rfl
          | semi =>
            dsimp only
            have hleft : read (tables db g) left = (prior g left).exec db (read (tables db g)) :=
              (prior_exec db g left).symm
            cases hpl : prior g left with
            | join k2 p2 l2 r2 =>
              cases k2 with
              | inner =>
                rw [hpl] at hleft
                dsimp only
                cases hwl : semiWidthAt g l2 with
                | none => rfl
                | some wl =>
                  cases hwr : semiWidthAt g r2 with
                  | none => rfl
                  | some wr =>
                    dsimp only
                    split
                    · next hc =>
                      simp only [Bool.and_eq_true] at hc
                      have hl2 := rowWidthProperty.correct db trivial g l2 wl hwl
                      have hr2 := rowWidthProperty.correct db trivial g r2 wr hwr
                      rw [read_res_agg_join_left]
                      change _ = spec.run (read (tables db g) idx)
                      rw [hidx]
                      change _ = spec.run (joinRows .semi q (read (tables db g) left) (read (tables db g) right))
                      rw [hleft]
                      exact (aggregate_calls_nil_existence_left_inner_eq_semi .semi (Or.inl rfl)
                        spec q p2 _ _ _ wl wr hcalls hl2 hr2 hc.1 hc.2).symm
                    · rfl
              | _ => rfl
            | _ => rfl
          | anti =>
            dsimp only
            have hleft : read (tables db g) left = (prior g left).exec db (read (tables db g)) :=
              (prior_exec db g left).symm
            cases hpl : prior g left with
            | join k2 p2 l2 r2 =>
              cases k2 with
              | inner =>
                rw [hpl] at hleft
                dsimp only
                cases hwl : semiWidthAt g l2 with
                | none => rfl
                | some wl =>
                  cases hwr : semiWidthAt g r2 with
                  | none => rfl
                  | some wr =>
                    dsimp only
                    split
                    · next hc =>
                      simp only [Bool.and_eq_true] at hc
                      have hl2 := rowWidthProperty.correct db trivial g l2 wl hwl
                      have hr2 := rowWidthProperty.correct db trivial g r2 wr hwr
                      rw [read_res_agg_join_left]
                      change _ = spec.run (read (tables db g) idx)
                      rw [hidx]
                      change _ = spec.run (joinRows .anti q (read (tables db g) left) (read (tables db g) right))
                      rw [hleft]
                      exact (aggregate_calls_nil_existence_left_inner_eq_semi .anti (Or.inr rfl)
                        spec q p2 _ _ _ wl wr hcalls hl2 hr2 hc.1 hc.2).symm
                    · rfl
              | _ => rfl
            | _ => rfl
          | _ => rfl
        | project es j =>
          rw [hpi] at hidx
          dsimp only
          have hj : read (tables db g) j = (prior g j).exec db (read (tables db g)) :=
            (prior_exec db g j).symm
          cases hpj : prior g j with
          | join k p l r =>
            cases k with
            | inner =>
              rw [hpj] at hj
              dsimp only
              cases hw : semiWidthAt g l with
              | none => rfl
              | some wl =>
                dsimp only
                split
                · next hes =>
                  have hl := rowWidthProperty.correct db trivial g l wl hw
                  change spec.run ((joinRows .semi p (read (tables db g) l)
                      (read (tables db g) r)).map (SummonDB.project es)) =
                    spec.run (read (tables db g) idx)
                  rw [hidx]
                  change _ = spec.run ((read (tables db g) j).map (SummonDB.project es))
                  rw [hj]
                  exact (aggregate_calls_nil_project_inner_eq_semi spec es p _ _ wl
                    hcalls hl hes).symm
                · rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      · rfl
    | join k q i j =>
      cases k with
      | semi =>
        dsimp only
        have hj : read (tables db g) j = (prior g j).exec db (read (tables db g)) :=
          (prior_exec db g j).symm
        cases hpj : prior g j with
        | join k2 p l r =>
          cases k2 with
          | inner =>
            rw [hpj] at hj
            dsimp only
            cases hwo : semiWidthAt g i with
            | none => rfl
            | some wo =>
              cases hwl : semiWidthAt g l with
              | none => rfl
              | some wl =>
                dsimp only
                split
                · next hq =>
                  have ho := rowWidthProperty.correct db trivial g i wo hwo
                  have hl := rowWidthProperty.correct db trivial g l wl hwl
                  rw [read_res_join_right]
                  change _ = joinRows .semi q (read (tables db g) i) (read (tables db g) j)
                  rw [hj]
                  exact (join_existence_right_inner_eq_semi .semi (Or.inl rfl) q p _ _ _ wo wl none ho hl hq).symm
                · rfl
          | _ => rfl
        | _ => rfl
      | anti =>
        dsimp only
        have hj : read (tables db g) j = (prior g j).exec db (read (tables db g)) :=
          (prior_exec db g j).symm
        cases hpj : prior g j with
        | join k2 p l r =>
          cases k2 with
          | inner =>
            rw [hpj] at hj
            dsimp only
            cases hwo : semiWidthAt g i with
            | none => rfl
            | some wo =>
              cases hwl : semiWidthAt g l with
              | none => rfl
              | some wl =>
                dsimp only
                split
                · next hq =>
                  have ho := rowWidthProperty.correct db trivial g i wo hwo
                  have hl := rowWidthProperty.correct db trivial g l wl hwl
                  rw [read_res_join_right]
                  change _ = joinRows .anti q (read (tables db g) i) (read (tables db g) j)
                  rw [hj]
                  exact (join_existence_right_inner_eq_semi .anti (Or.inr rfl) q p _ _ _ wo wl none ho hl hq).symm
                · rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | correlate k q fetch i j =>
      cases k with
      | semi =>
        dsimp only
        have hj : read (tables db g) j = (prior g j).exec db (read (tables db g)) :=
          (prior_exec db g j).symm
        cases hpj : prior g j with
        | join k2 p l r =>
          cases k2 with
          | inner =>
            rw [hpj] at hj
            dsimp only
            cases hwo : semiWidthAt g i with
            | none => rfl
            | some wo =>
              cases hwl : semiWidthAt g l with
              | none => rfl
              | some wl =>
                dsimp only
                split
                · next hq =>
                  have ho := rowWidthProperty.correct db trivial g i wo hwo
                  have hl := rowWidthProperty.correct db trivial g l wl hwl
                  rw [read_res_corr_right]
                  change _ = joinRows .semi q (read (tables db g) i) (read (tables db g) j) fetch
                  rw [hj]
                  exact (join_existence_right_inner_eq_semi .semi (Or.inl rfl) q p _ _ _ wo wl fetch ho hl hq).symm
                · rfl
          | _ => rfl
        | _ => rfl
      | anti =>
        dsimp only
        have hj : read (tables db g) j = (prior g j).exec db (read (tables db g)) :=
          (prior_exec db g j).symm
        cases hpj : prior g j with
        | join k2 p l r =>
          cases k2 with
          | inner =>
            rw [hpj] at hj
            dsimp only
            cases hwo : semiWidthAt g i with
            | none => rfl
            | some wo =>
              cases hwl : semiWidthAt g l with
              | none => rfl
              | some wl =>
                dsimp only
                split
                · next hq =>
                  have ho := rowWidthProperty.correct db trivial g i wo hwo
                  have hl := rowWidthProperty.correct db trivial g l wl hwl
                  rw [read_res_corr_right]
                  change _ = joinRows .anti q (read (tables db g) i) (read (tables db g) j) fetch
                  rw [hj]
                  exact (join_existence_right_inner_eq_semi .anti (Or.inr rfl) q p _ _ _ wo wl fetch ho hl hq).symm
                · rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

def semiReducePass : Pass := semiReduceExpansion.toPass "join.semi-reduce"

/-- Registered optimizer rule for verified semi-join reduction (`join.semi-reduce`). -/
def semiReduceRule : Rule :=
  Rule.ofExpansion
    ⟨"join.semi-reduce", "join", cleanupPhases, 32,
     fun
       | .aggregate spec _ => spec.calls.isEmpty
       | .join .semi .. | .join .anti ..
       | .correlate .semi .. | .correlate .anti .. => true
       | _ => false⟩
    semiReduceExpansion

theorem semiReducePass_sound (db : DB) (g : Graph) :
    eval db (semiReducePass.apply g) = eval db g :=
  semiReducePass.sound db g

theorem step_semiReduce_valid (g : Graph) (h : valid g) :
    valid (step semiReducePass g) :=
  step_valid semiReducePass g h

end SummonDB.DAG
