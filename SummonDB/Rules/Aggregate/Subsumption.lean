import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Metadata.Properties.Keys
import SummonDB.Rules.Factorization.SumRollupRule
import SummonDB.Rules.Aggregate.Simplify
import SummonDB.DAG.BagReplacement
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Aggregate.Partial
import SummonDB.Rules.Aggregate.ArgmaxJoin
import SummonDB.Semantics.Refinement.Sets
import SummonDB.Semantics.Refinement.Aggregates

namespace SummonDB.DAG

/-!
# Aggregate Subsumption Through Coarser Grouping (`agg.coarse-subsumption`)

Whenever two grouped aggregates share an equivalent input relation `R` (either
the same DAG node or structurally equivalent sub-DAGs via `sameSubdag`):
- `A₁ = γ_{G₁, F₁}(R)` with `grp1.sets = none` and `G₁ ≠ []`
- `A₂ = γ_{G₂, F₂}(R)` with `grp2.sets = none`, `G₂ ≠ []`, and `G₂ ⊆ G₁`
  (every key expression in `G₂` occurs in `G₁` at some position `keyMap`),

and every aggregate call `c ∈ F₂` (`distinct = false`, `filter = .const true`,
`order = []`) is derivable from a matching call in `F₁` via mergeable aggregate
rollup:
- `SUM(e)` ← `SUM(e)` via `SUM(.col p)`
- `MIN(e)` ← `MIN(e)` via `MIN(.col p)`
- `MAX(e)` ← `MAX(e)` via `MAX(.col p)`
- `COUNT(*)` ← `COUNT(*)` via `SUM(.col p)` (every coarse group has ≥ 1 fine group)
- `COUNT(e)` ← `COUNT(e)` via `SUM(.col p)` (every coarse group has ≥ 1 fine group),

then `A₂` is bag-equivalent to a coarser rollup aggregate directly over `A₁`:
```
  Aggregate({ keys := keyMap.map .col, sets := none, calls := rolledCalls }, A₁)
```

We also prove the algebraic `AVG` rollup theorem (`avg_rollup_from_sum_count`):
when all non-null evaluations of `e` on `R` are numeric, combining per-group
`SUM(e)` and `COUNT(e)` via `SUM(group_sums) / SUM(group_counts)` reproduces
`AVG(e)` on `R` via `AggState`.
-/

/-! ## 1. Rollup Algebra & Partitioning Lemmas -/

private theorem read_tables_at (db : DB) :
    ∀ (g : Graph) (i : Nat) (n : Node), g[i]? = some n →
      read (tables db g) i = n.exec db (fun k => read (tables db g) (i + 1 + k))
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [tables_cons, read, Nat.add_comm]; rfl
  | _ :: g, i + 1, n, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := read_tables_at db g i n h
    simpa [tables_cons, read, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem perm_filter_append_filter_not {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons x)
    · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons x

private theorem partition_flatten_perm {α β : Type*} [BEq β] [LawfulBEq β]
    (key : α → β) :
    ∀ (ks : List β) (t : List α),
      ks.Nodup → (∀ r ∈ t, key r ∈ ks) →
      (ks.map (fun k => t.filter (fun r => key r == k))).flatten.Perm t
  | [], t, _, hmem => by
    cases t with
    | nil => simp
    | cons r _ => exact absurd (hmem r (by simp)) (by simp)
  | k :: ks, t, hnodup, hmem => by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hk_not_mem, hks_nodup⟩
    let t₁ := t.filter (fun r => key r == k)
    let t₂ := t.filter (fun r => !(key r == k))
    have hmap :
        ks.map (fun k' => t.filter (fun r => key r == k')) =
        ks.map (fun k' => t₂.filter (fun r => key r == k')) := by
      apply List.map_congr_left
      intro k' hk'
      have hne : k' ≠ k := fun heq => hk_not_mem (heq ▸ hk')
      simp only [t₂, List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases hr : key r = k'
      · simp [hr, hne]
      · simp [hr]
    have hmem₂ : ∀ r ∈ t₂, key r ∈ ks := by
      intro r hr
      simp only [t₂, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hr
      rcases List.mem_cons.mp (hmem r hr.1) with heq | htail
      · exact absurd heq hr.2
      · exact htail
    have ih := partition_flatten_perm key ks t₂ hks_nodup hmem₂
    simp only [List.map_cons, List.flatten_cons, hmap]
    exact (ih.append_left t₁).trans (perm_filter_append_filter_not (fun r => key r == k) t)

private theorem zipIdx_map_range_contains (xs : List Cell) :
    xs.zipIdx.map (fun x => if (List.range xs.length).contains x.2 then x.1 else Cell.null) =
      xs := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      List.contains_iff_mem, List.mem_range, hi2, ↓reduceIte]

private theorem grouping_run_none_nonempty (grp : Grouping)
    (hsets : grp.sets = none) (hne : grp.keys ≠ []) (t : Table) :
    grp.run t =
      (t.map (project grp.keys)).eraseDups.map fun gk =>
        gk ++ grp.calls.map fun call => call.run (t.filter fun r => project grp.keys r == gk) := by
  have hlen : grp.keys.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  have hrange : (List.range grp.keys.length).isEmpty = false := by
    cases h : grp.keys.length with
    | zero => exact absurd h hlen
    | succ n => simp [List.range_succ]
  have hkey : ∀ r : Row,
      ((project grp.keys r).zipIdx.map fun x =>
        if (List.range grp.keys.length).contains x.2 then x.1 else Cell.null) =
      project grp.keys r := fun r => by
    have hplen : (project grp.keys r).length = grp.keys.length := by simp [project]
    rw [← hplen]
    exact zipIdx_map_range_contains (project grp.keys r)
  unfold Grouping.run
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hrange, Bool.false_eq_true, ↓reduceIte, hkey]

private theorem cell_num_getD_number? (v : Option ℚ) :
    ((v.map Cell.num).getD .null).number? = v := by
  cases v <;> rfl

private theorem aggCall_run_simple (c : AggCall)
    (hdist : c.distinct = false) (hfilt : c.filter = .const true) (t : Table) :
    c.run t = ((c.fn.eval t).map Cell.num).getD .null := by
  have hfilter : t.filter (test (.const true)) = t := by
    simp [test, Pred.eval, Truth.accept]
  unfold AggCall.run
  simp only [hdist, hfilt, hfilter, Bool.false_eq_true, ↓reduceIte]
  rw [Aggregate.eval_bag_congr c.fn (orderRows_perm c.order t)]

/-! ## 2. Per-Aggregate Rollup Soundness via `AggState` -/

private theorem rollup_sum_eval (e : Expr) :
    ∀ (ps : List Table),
      let vs := ps.filterMap fun g => (Aggregate.sum e).eval g
      finishSum vs.length vs.sum = (Aggregate.sum e).eval ps.flatten
  | [] => by simp [Aggregate.eval, finishSum, numbers]
  | g :: ps => by
    have ih := rollup_sum_eval e ps
    dsimp only at ih ⊢
    cases hg : (Aggregate.sum e).eval g with
    | none =>
      have hnil : numbers e g = [] := by
        simp only [Aggregate.eval, finishSum] at hg
        split at hg
        · exact List.eq_nil_of_length_eq_zero ‹_›
        · contradiction
      simp only [List.filterMap_cons, hg, List.flatten_cons, Aggregate.eval, numbers,
        List.filterMap_append] at ih ⊢
      have hnil' : g.filterMap (fun r => (e.eval r).number?) = [] := hnil
      rw [hnil', List.nil_append]
      exact ih
    | some s =>
      have hne : (numbers e g).length ≠ 0 ∧ (numbers e g).sum = s := by
        simp only [Aggregate.eval, finishSum] at hg
        split at hg
        · contradiction
        · exact ⟨‹_›, Option.some.inj hg⟩
      simp only [List.filterMap_cons, hg, List.length_cons, List.sum_cons, finishSum,
        Nat.succ_ne_zero, ↓reduceIte, List.flatten_cons]
      have hlen_app : (numbers e (g ++ ps.flatten)).length ≠ 0 := by
        simp only [numbers, List.filterMap_append, List.length_append]
        have := hne.1
        simp only [numbers] at this
        omega
      simp only [Aggregate.eval, finishSum, hlen_app, ↓reduceIte, Option.some.injEq]
      have hsum_app : (numbers e (g ++ ps.flatten)).sum =
          (numbers e g).sum + (numbers e ps.flatten).sum := by
        simp [numbers, List.sum_append]
      rw [hsum_app, hne.2]
      congr 1
      simp only [Aggregate.eval, finishSum] at ih
      split at ih
      · next hvs =>
        split at ih
        · next hps_nil =>
          rw [List.eq_nil_of_length_eq_zero hvs, List.eq_nil_of_length_eq_zero hps_nil]
        · contradiction
      · split at ih
        · contradiction
        · exact Option.some.inj ih

private theorem numbers_col0_map_num (xs : List ℚ) :
    numbers (.col 0) (xs.map fun q => [.num q]) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, numbers, List.filterMap_cons]
    change x :: numbers (.col 0) (xs.map fun q => [.num q]) = x :: xs
    rw [ih]

private theorem min?_cons_eq_optCombine (m : ℚ) (xs : List ℚ) :
    (m :: xs).min? = AggState.optCombine Min.min (some m) xs.min? := by
  have h := AggState.init_append (.min (.col 0)) [[.num m]] (xs.map fun q => [.num q])
  have h1 : numbers (.col 0) [[.num m]] = [m] := rfl
  have h2 : numbers (.col 0) (xs.map fun q => [.num q]) = xs := numbers_col0_map_num xs
  have h3 : numbers (.col 0) ([[.num m]] ++ xs.map fun q => [.num q]) = m :: xs := by
    change numbers (.col 0) ((m :: xs).map fun q => [.num q]) = m :: xs
    exact numbers_col0_map_num (m :: xs)
  simp only [AggState.init, AggState.merge, h1, h2, h3, AggState.min.injEq] at h
  simpa [List.min?] using h

private theorem max?_cons_eq_optCombine (m : ℚ) (xs : List ℚ) :
    (m :: xs).max? = AggState.optCombine Max.max (some m) xs.max? := by
  have h := AggState.init_append (.max (.col 0)) [[.num m]] (xs.map fun q => [.num q])
  have h1 : numbers (.col 0) [[.num m]] = [m] := rfl
  have h2 : numbers (.col 0) (xs.map fun q => [.num q]) = xs := numbers_col0_map_num xs
  have h3 : numbers (.col 0) ([[.num m]] ++ xs.map fun q => [.num q]) = m :: xs := by
    change numbers (.col 0) ((m :: xs).map fun q => [.num q]) = m :: xs
    exact numbers_col0_map_num (m :: xs)
  simp only [AggState.init, AggState.merge, h1, h2, h3, AggState.max.injEq] at h
  simpa [List.max?] using h

private theorem eval_min_append (e : Expr) (xs ys : Table) :
    (Aggregate.min e).eval (xs ++ ys) =
      AggState.optCombine Min.min ((Aggregate.min e).eval xs) ((Aggregate.min e).eval ys) := by
  have h := AggState.init_append (.min e) xs ys
  simp only [AggState.init, AggState.merge, AggState.min.injEq] at h
  exact h

private theorem eval_max_append (e : Expr) (xs ys : Table) :
    (Aggregate.max e).eval (xs ++ ys) =
      AggState.optCombine Max.max ((Aggregate.max e).eval xs) ((Aggregate.max e).eval ys) := by
  have h := AggState.init_append (.max e) xs ys
  simp only [AggState.init, AggState.merge, AggState.max.injEq] at h
  exact h

private theorem rollup_min_eval (e : Expr) :
    ∀ (ps : List Table),
      (ps.filterMap fun g => (Aggregate.min e).eval g).min? = (Aggregate.min e).eval ps.flatten
  | [] => rfl
  | g :: ps => by
    have ih := rollup_min_eval e ps
    simp only [List.filterMap_cons, List.flatten_cons, eval_min_append]
    cases hg : (Aggregate.min e).eval g with
    | none => simpa [AggState.optCombine] using ih
    | some m => rw [min?_cons_eq_optCombine, ih]

private theorem rollup_max_eval (e : Expr) :
    ∀ (ps : List Table),
      (ps.filterMap fun g => (Aggregate.max e).eval g).max? = (Aggregate.max e).eval ps.flatten
  | [] => rfl
  | g :: ps => by
    have ih := rollup_max_eval e ps
    simp only [List.filterMap_cons, List.flatten_cons, eval_max_append]
    cases hg : (Aggregate.max e).eval g with
    | none => simpa [AggState.optCombine] using ih
    | some m => rw [max?_cons_eq_optCombine, ih]

private theorem sum_map_count_nat (ps : List Table) :
    (ps.filterMap fun g => (Aggregate.count).eval g).sum = (ps.flatten.length : ℚ) := by
  induction ps with
  | nil => simp
  | cons g ps ih =>
    simp only [List.filterMap_cons, List.flatten_cons, List.length_append, Nat.cast_add]
    change (g.length : ℚ) + (ps.filterMap fun g => (Aggregate.count).eval g).sum = _
    rw [ih]

private theorem length_filterMap_count (ps : List Table) :
    (ps.filterMap fun g => (Aggregate.count).eval g).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons g ps ih => simp [Aggregate.eval, ih]

private theorem rollup_count_eval (ps : List Table) (hne : ps ≠ []) :
    let vs := ps.filterMap fun g => (Aggregate.count).eval g
    finishSum vs.length vs.sum = (Aggregate.count).eval ps.flatten := by
  dsimp only
  have hlen : (ps.filterMap fun g => (Aggregate.count).eval g).length ≠ 0 := by
    rw [length_filterMap_count]
    exact fun h => hne (List.eq_nil_of_length_eq_zero h)
  rw [finishSum, if_neg hlen, sum_map_count_nat]
  rfl

private theorem sum_map_countExpr_nat (e : Expr) (ps : List Table) :
    (ps.filterMap fun g => (Aggregate.countExpr e).eval g).sum =
      ((present e ps.flatten).length : ℚ) := by
  induction ps with
  | nil => simp [present]
  | cons g ps ih =>
    simp only [List.filterMap_cons, List.flatten_cons]
    change ((present e g).length : ℚ) +
      (ps.filterMap fun g => (Aggregate.countExpr e).eval g).sum =
      ((present e (g ++ ps.flatten)).length : ℚ)
    rw [ih]
    simp [present, List.filter_append]

private theorem length_filterMap_countExpr (e : Expr) (ps : List Table) :
    (ps.filterMap fun g => (Aggregate.countExpr e).eval g).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons g ps ih => simp [Aggregate.eval, ih]

private theorem rollup_countExpr_eval (e : Expr) (ps : List Table) (hne : ps ≠ []) :
    let vs := ps.filterMap fun g => (Aggregate.countExpr e).eval g
    finishSum vs.length vs.sum = (Aggregate.countExpr e).eval ps.flatten := by
  dsimp only
  have hlen : (ps.filterMap fun g => (Aggregate.countExpr e).eval g).length ≠ 0 := by
    rw [length_filterMap_countExpr]
    exact fun h => hne (List.eq_nil_of_length_eq_zero h)
  rw [finishSum, if_neg hlen, sum_map_countExpr_nat]
  rfl

/-! ## 3. Algebraic `AVG` Rollup Theorem (`SUM(group_sums) / SUM(group_counts) = AVG(R)`) -/

/-- Safe SQL division over `Option ℚ`: yields `none` (`NULL`) if either operand is `none`
or the divisor is `0`. -/
def optDiv (num den : Option ℚ) : Option ℚ :=
  match num, den with
  | some s, some c => if c = 0 then none else some (s / c)
  | _, _ => none

private theorem present_length_eq_numbers_length (e : Expr) :
    ∀ (t : Table),
      (∀ r ∈ t, e.eval r ≠ .null → (e.eval r).number?.isSome) →
      (present e t).length = (numbers e t).length
  | [], _ => rfl
  | r :: rs, hnum => by
    have ih := present_length_eq_numbers_length e rs (fun x hx => hnum x (by simp [hx]))
    have hr := hnum r (by simp)
    simp only [present, numbers, List.filter_cons, List.filterMap_cons] at ih ⊢
    cases he : e.eval r with
    | scalar a =>
      cases a with
      | null =>
        have hnull : (Cell.scalar .null != Cell.null) = false := rfl
        have hnone : (Cell.scalar .null).number? = none := rfl
        simp only [hnull, hnone, Bool.false_eq_true, ↓reduceIte]
        exact ih
      | num q =>
        have hne : (Cell.scalar (.num q) != Cell.null) = true := rfl
        have hsome : (Cell.scalar (.num q)).number? = some q := rfl
        simp only [hne, hsome, ↓reduceIte, List.length_cons]
        rw [ih]
      | bool b =>
        have hne : Cell.scalar (.bool b) ≠ Cell.null := by intro h; cases h
        have hsome := hr (he ▸ hne)
        simp [he, Cell.number?] at hsome
      | text s =>
        have hne : Cell.scalar (.text s) ≠ Cell.null := by intro h; cases h
        have hsome := hr (he ▸ hne)
        simp [he, Cell.number?] at hsome
      | binary bs =>
        have hne : Cell.scalar (.binary bs) ≠ Cell.null := by intro h; cases h
        have hsome := hr (he ▸ hne)
        simp [he, Cell.number?] at hsome
      | date d =>
        have hne : Cell.scalar (.date d) ≠ Cell.null := by intro h; cases h
        have hsome := hr (he ▸ hne)
        simp [he, Cell.number?] at hsome
      | timestamp ts =>
        have hne : Cell.scalar (.timestamp ts) ≠ Cell.null := by intro h; cases h
        have hsome := hr (he ▸ hne)
        simp [he, Cell.number?] at hsome
      | interval iv =>
        have hne : Cell.scalar (.interval iv) ≠ Cell.null := by intro h; cases h
        have hsome := hr (he ▸ hne)
        simp [he, Cell.number?] at hsome
    | array xs =>
      have hne : Cell.array xs ≠ Cell.null := by intro h; cases h
      have hsome := hr (he ▸ hne)
      simp [he, Cell.number?] at hsome
    | record fs =>
      have hne : Cell.record fs ≠ Cell.null := by intro h; cases h
      have hsome := hr (he ▸ hne)
      simp [he, Cell.number?] at hsome
    | map es =>
      have hne : Cell.map es ≠ Cell.null := by intro h; cases h
      have hsome := hr (he ▸ hne)
      simp [he, Cell.number?] at hsome

/-- `AggState`-level bridge showing `combinePartitions (.sum e)` and
`combinePartitions (.countExpr e)` yield the exact total state for `AVG(e)` whenever
every non-null evaluation of `e` is numeric. -/
theorem aggState_avg_from_sum_count (e : Expr) (ps : List Table)
    (hnum : ∀ r ∈ ps.flatten, e.eval r ≠ .null → (e.eval r).number?.isSome) :
    match AggState.combinePartitions (.sum e) ps,
          AggState.combinePartitions (.countExpr e) ps with
    | .total _ s, .count c => finishAvg c s = (Aggregate.avg e).eval ps.flatten
    | _, _ => False := by
  rw [AggState.combinePartitions_eq_init_flatten, AggState.combinePartitions_eq_init_flatten]
  simp only [AggState.init, SummonDB.count, Aggregate.eval, SummonDB.avg]
  rw [present_length_eq_numbers_length e ps.flatten hnum]

/-- Algebraic `AVG` rollup theorem: for any partition `ps` of `R` (`ps.flatten.Perm R`),
if all non-null evaluations of `e` on `R` are numeric, then dividing the rolled-up
`SUM(group_sums)` by `SUM(group_counts)` equals `AVG(R)` (including empty and all-null
groups). Reuses `AggState.multiPartition_sound` from `SummonDB.Rules.Aggregate.Partial`. -/
theorem avg_rollup_from_sum_count (e : Expr) (ps : List Table) (R : Table)
    (hperm : ps.flatten.Perm R)
    (hnum : ∀ r ∈ R, e.eval r ≠ .null → (e.eval r).number?.isSome) :
    let groupSums := ps.filterMap fun g => (Aggregate.sum e).eval g
    let groupCounts := ps.filterMap fun g => (Aggregate.countExpr e).eval g
    optDiv (finishSum groupSums.length groupSums.sum)
           (finishSum groupCounts.length groupCounts.sum) =
      (Aggregate.avg e).eval R := by
  dsimp only
  have hnum_flat : ∀ r ∈ ps.flatten, e.eval r ≠ .null → (e.eval r).number?.isSome :=
    fun r hr => hnum r (hperm.subset hr)
  have havg_eq : (Aggregate.avg e).eval R = (Aggregate.avg e).eval ps.flatten :=
    (Aggregate.eval_bag_congr (.avg e) hperm).symm
  rw [havg_eq, ← AggState.multiPartition_sound (.avg e) ps,
    AggState.combinePartitions_eq_init_flatten]
  simp only [AggState.init, AggState.finish]
  rw [rollup_sum_eval e ps]
  cases ps with
  | nil =>
    simp [Aggregate.eval, finishSum, finishAvg, numbers, optDiv]
  | cons g ps' =>
    have hne : g :: ps' ≠ [] := List.cons_ne_nil g ps'
    rw [rollup_countExpr_eval e (g :: ps') hne]
    simp only [Aggregate.eval, SummonDB.count]
    rw [present_length_eq_numbers_length e (g :: ps').flatten hnum_flat]
    simp only [finishSum, finishAvg]
    by_cases hzero : (numbers e (g :: ps').flatten).length = 0
    · have hnil : numbers e (g ++ ps'.flatten) = [] := List.eq_nil_of_length_eq_zero hzero
      simp [hnil, optDiv]
    · have hne_nil : numbers e (g ++ ps'.flatten) ≠ [] :=
        fun h => hzero (by simpa [List.flatten_cons] using congrArg List.length h)
      have hcast : ((numbers e (g ++ ps'.flatten)).length : ℚ) ≠ 0 := by
        exact_mod_cast (show (numbers e (g ++ ps'.flatten)).length ≠ 0 by
          simpa [List.flatten_cons] using hzero)
      simp [hne_nil, optDiv, hcast]

/-! ## 4. Coarse Grouping Key Map & Rollup Call Specification -/

/-- Find the first index of `e` in `fineKeys`. -/
def findExprPos (e : Expr) : List Expr → Option Nat
  | [] => none
  | x :: xs => if x == e then some 0 else (findExprPos e xs).map (· + 1)

private theorem findExprPos_spec (e : Expr) :
    ∀ (xs : List Expr) (pos : Nat), findExprPos e xs = some pos → xs[pos]? = some e
  | [], _, h => by simp [findExprPos] at h
  | x :: xs, pos, h => by
    simp only [findExprPos] at h
    split at h
    · next hxe =>
      simp only [Option.some.injEq] at h
      subst h
      simp [beq_iff_eq.mp hxe]
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨p, hp, rfl⟩
      simpa using findExprPos_spec e xs p hp

/-- Map each coarse grouping key expression to its column index in the fine grouping keys. -/
def findKeyMap (fineKeys : List Expr) : List Expr → Option (List Nat)
  | [] => some []
  | e :: rest =>
    match findExprPos e fineKeys, findKeyMap fineKeys rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

private theorem findKeyMap_spec (fineKeys : List Expr) :
    ∀ (coarseKeys : List Expr) (keyMap : List Nat),
      findKeyMap fineKeys coarseKeys = some keyMap →
      keyMap.map (fun k => fineKeys[k]?) = coarseKeys.map some
  | [], _, h => by
    simp only [findKeyMap, Option.some.injEq] at h
    subst h
    rfl
  | e :: rest, keyMap, h => by
    simp only [findKeyMap] at h
    cases hk : findExprPos e fineKeys with
    | none => simp [hk] at h
    | some k =>
      cases hks : findKeyMap fineKeys rest with
      | none => simp [hk, hks] at h
      | some ks =>
        simp only [hk, hks, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, findExprPos_spec e fineKeys k hk,
          findKeyMap_spec fineKeys rest ks hks]

/-- Aggregate functions supported by coarse grouping rollup (`SUM`, `MIN`, `MAX`,
`COUNT(*)`, `COUNT(e)`). -/
def isCoarseRollupable : Aggregate → Bool
  | .sum _ | .min _ | .max _ | .count | .countExpr _ => true
  | .avg _ => false

/-- Rollup aggregate call operating on column `outCol` of the finer aggregate's output. -/
def coarseRollupCall (fn : Aggregate) (outCol : Nat) : AggCall :=
  { fn := match fn with
    | .sum _ | .count | .countExpr _ => .sum (.col outCol)
    | .min _ => .min (.col outCol)
    | .max _ => .max (.col outCol)
    | f => f }

/-- Find a simple (non-distinct, unfiltered) call in `fineCalls` with the same `Aggregate`
function as `fn`. -/
def findMatchingCallPos (fn : Aggregate) : List AggCall → Option Nat
  | [] => none
  | c :: cs =>
    if !c.distinct && c.filter == .const true && c.fn == fn then some 0
    else (findMatchingCallPos fn cs).map (· + 1)

private theorem findMatchingCallPos_spec (fn : Aggregate) :
    ∀ (calls : List AggCall) (pos : Nat),
      findMatchingCallPos fn calls = some pos →
      ∃ c1, calls[pos]? = some c1 ∧ c1.distinct = false ∧ c1.filter = .const true ∧ c1.fn = fn
  | [], _, h => by simp [findMatchingCallPos] at h
  | c :: cs, pos, h => by
    simp only [findMatchingCallPos] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      exact ⟨c, by simp, hc.1.1, hc.1.2, hc.2⟩
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨p, hp, rfl⟩
      rcases findMatchingCallPos_spec fn cs p hp with ⟨c1, hget, hd, hf, hfn⟩
      exact ⟨c1, by simpa using hget, hd, hf, hfn⟩

/-- Witness that rolled-up call `rc` faithfully derives `c2` from some call in `fineCalls`
offset by `keyOffset` fine-key columns. -/
def RollupCallMatches (keyOffset : Nat) (fineCalls : List AggCall) (rc c2 : AggCall) : Prop :=
  ∃ (pos : Nat) (c1 : AggCall),
    fineCalls[pos]? = some c1 ∧
    c1.distinct = false ∧
    c1.filter = .const true ∧
    c2.distinct = false ∧
    c2.filter = .const true ∧
    c1.fn = c2.fn ∧
    isCoarseRollupable c2.fn = true ∧
    rc = coarseRollupCall c2.fn (keyOffset + pos)

/-- Derive rollup aggregate calls for all calls in `coarseCalls` from `fineCalls`. -/
def findRollupCalls (keyOffset : Nat) (fineCalls : List AggCall) :
    List AggCall → Option (List AggCall)
  | [] => some []
  | c :: rest =>
    if !c.distinct && c.filter == .const true && c.order.isEmpty && isCoarseRollupable c.fn then
      match findMatchingCallPos c.fn fineCalls, findRollupCalls keyOffset fineCalls rest with
      | some pos, some rolledRest =>
        some (coarseRollupCall c.fn (keyOffset + pos) :: rolledRest)
      | _, _ => none
    else none

private theorem findRollupCalls_spec (keyOffset : Nat) (fineCalls : List AggCall) :
    ∀ (coarseCalls rolledCalls : List AggCall),
      findRollupCalls keyOffset fineCalls coarseCalls = some rolledCalls →
      List.Forall₂ (RollupCallMatches keyOffset fineCalls) rolledCalls coarseCalls
  | [], _, h => by
    simp only [findRollupCalls, Option.some.injEq] at h
    subst h
    exact .nil
  | c :: rest, rolledCalls, h => by
    simp only [findRollupCalls] at h
    split at h
    · next hc =>
      cases hpos : findMatchingCallPos c.fn fineCalls with
      | none => simp [hpos] at h
      | some pos =>
        cases hrest : findRollupCalls keyOffset fineCalls rest with
        | none => simp [hpos, hrest] at h
        | some rolledRest =>
          simp only [hpos, hrest, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          rcases findMatchingCallPos_spec c.fn fineCalls pos hpos with ⟨c1, hget, hd1, hf1, hfn1⟩
          exact .cons ⟨pos, c1, hget, hd1, hf1, hc.1.1.1, hc.1.1.2, hfn1, hc.2, rfl⟩
            (findRollupCalls_spec keyOffset fineCalls rest rolledRest hrest)
    · simp at h

/-! ## 5. Main Semantic Theorem: `coarseSubsumption_bagEq` -/

private theorem keyMap_lt_length (fineKeys coarseKeys : List Expr) (keyMap : List Nat)
    (hkm : keyMap.map (fun k => fineKeys[k]?) = coarseKeys.map some) :
    ∀ k ∈ keyMap, k < fineKeys.length := by
  intro k hk
  have hmem : fineKeys[k]? ∈ coarseKeys.map some := by
    rw [← hkm]
    exact List.mem_map_of_mem hk
  rcases List.mem_map.mp hmem with ⟨e, _, he⟩
  by_contra hge
  have hnone : fineKeys[k]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  rw [hnone] at he
  cases he

private theorem project_keyMap_append_prefix (fineKeys coarseKeys : List Expr) (keyMap : List Nat)
    (hkm : keyMap.map (fun k => fineKeys[k]?) = coarseKeys.map some)
    (gk1 suffix : List Cell) (hlen : gk1.length = fineKeys.length) :
    project (keyMap.map Expr.col) (gk1 ++ suffix) = project (keyMap.map Expr.col) gk1 := by
  have hbound := keyMap_lt_length fineKeys coarseKeys keyMap hkm
  simp only [project, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hlt : k < gk1.length := hlen ▸ hbound k hk
  simp [Function.comp_apply, Expr.eval, Row.atCol, List.getElem?_append_left hlt]

private theorem project_keyMap_of_project (fineKeys : List Expr) :
    ∀ (coarseKeys : List Expr) (keyMap : List Nat),
      keyMap.map (fun k => fineKeys[k]?) = coarseKeys.map some →
      ∀ (r : Row), project (keyMap.map Expr.col) (project fineKeys r) = project coarseKeys r
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | e :: es, k :: ks, h, r => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases h with ⟨hk, hks⟩
    have ih := project_keyMap_of_project fineKeys es ks hks r
    have hcell : Row.atCol (project fineKeys r) k = e.eval r := by
      simp only [Row.atCol, project, List.getElem?_map, hk, Option.map, Option.getD_some]
    change Row.atCol (project fineKeys r) k :: project (ks.map Expr.col) (project fineKeys r) =
      e.eval r :: project es r
    rw [hcell, ih]

private theorem coarseRollupCall_sound
    (grp1 : Grouping) (t : Table)
    (fineKeys : List Row) (coarseGroup : Table)
    (hks1_sub : ∀ gk1 ∈ fineKeys, gk1 ∈ t.map (project grp1.keys))
    (hne_fk : fineKeys ≠ [])
    (hperm : (fineKeys.map fun gk1 => t.filter fun r => project grp1.keys r == gk1).flatten.Perm
      coarseGroup)
    (rc c2 : AggCall)
    (hmatch : RollupCallMatches grp1.keys.length grp1.calls rc c2) :
    let fineRows := fineKeys.map fun gk1 =>
      gk1 ++ grp1.calls.map fun call => call.run (t.filter fun r => project grp1.keys r == gk1)
    rc.run fineRows = c2.run coarseGroup := by
  dsimp only
  rcases hmatch with ⟨pos, c1, hget1, hd1, hf1, hd2, hf2, hfn, hroll, rfl⟩
  let outCol := grp1.keys.length + pos
  let fineGroups := fineKeys.map fun gk1 => t.filter fun r => project grp1.keys r == gk1
  have hne_fg : fineGroups ≠ [] := by
    intro h
    exact hne_fk (List.map_eq_nil_iff.mp h)
  have hrc_d : (coarseRollupCall c2.fn outCol).distinct = false := rfl
  have hrc_f : (coarseRollupCall c2.fn outCol).filter = .const true := rfl
  rw [aggCall_run_simple (coarseRollupCall c2.fn outCol) hrc_d hrc_f]
  rw [aggCall_run_simple c2 hd2 hf2]
  congr 1; congr 1
  have hnums :
      numbers (.col outCol)
        (fineKeys.map fun gk1 =>
          gk1 ++ grp1.calls.map fun call => call.run (t.filter fun r => project grp1.keys r == gk1)) =
      fineGroups.filterMap (fun g => c2.fn.eval g) := by
    simp only [numbers, fineGroups, List.filterMap_map]
    apply List.filterMap_congr
    intro gk1 hgk1
    rcases List.mem_map.mp (hks1_sub gk1 hgk1) with ⟨r0, _, hr0⟩
    have hgk1_len : gk1.length = grp1.keys.length := by rw [← hr0]; simp [project]
    have hge : gk1.length ≤ outCol := by omega
    have hsub : outCol - gk1.length = pos := by omega
    simp only [Function.comp_apply, Expr.eval, Row.atCol,
      List.getElem?_append_right hge, hsub, List.getElem?_map, hget1, Option.map,
      Option.getD_some]
    rw [aggCall_run_simple c1 hd1 hf1, cell_num_getD_number?, hfn]
  cases hcfn : c2.fn with
  | sum e =>
    rw [hcfn] at hnums
    change finishSum (numbers (.col outCol) _).length (numbers (.col outCol) _).sum =
      (Aggregate.sum e).eval coarseGroup
    rw [hnums]
    exact (rollup_sum_eval e fineGroups).trans (Aggregate.eval_bag_congr (.sum e) hperm)
  | min e =>
    rw [hcfn] at hnums
    change (numbers (.col outCol) _).min? = (Aggregate.min e).eval coarseGroup
    rw [hnums]
    exact (rollup_min_eval e fineGroups).trans (Aggregate.eval_bag_congr (.min e) hperm)
  | max e =>
    rw [hcfn] at hnums
    change (numbers (.col outCol) _).max? = (Aggregate.max e).eval coarseGroup
    rw [hnums]
    exact (rollup_max_eval e fineGroups).trans (Aggregate.eval_bag_congr (.max e) hperm)
  | count =>
    rw [hcfn] at hnums
    change finishSum (numbers (.col outCol) _).length (numbers (.col outCol) _).sum =
      (Aggregate.count).eval coarseGroup
    rw [hnums]
    exact (rollup_count_eval fineGroups hne_fg).trans (Aggregate.eval_bag_congr .count hperm)
  | countExpr e =>
    rw [hcfn] at hnums
    change finishSum (numbers (.col outCol) _).length (numbers (.col outCol) _).sum =
      (Aggregate.countExpr e).eval coarseGroup
    rw [hnums]
    exact (rollup_countExpr_eval e fineGroups hne_fg).trans
      (Aggregate.eval_bag_congr (.countExpr e) hperm)
  | avg _ =>
    simp [isCoarseRollupable, hcfn] at hroll

/-- Main semantic soundness theorem for **Aggregate Subsumption Through Coarser Grouping**:
rolling up a finer grouped aggregate `grp1` via `keyMap` and `rolledCalls` is bag-equivalent
to evaluating the coarser grouped aggregate `grp2` directly on `t`. -/
theorem coarseSubsumption_bagEq (grp1 grp2 : Grouping) (keyMap : List Nat)
    (rolledCalls : List AggCall) (t : Table)
    (hsets1 : grp1.sets = none) (hne1 : grp1.keys ≠ [])
    (hsets2 : grp2.sets = none) (hne2 : grp2.keys ≠ [])
    (hkm : keyMap.map (fun k => grp1.keys[k]?) = grp2.keys.map some)
    (hcalls : List.Forall₂ (RollupCallMatches grp1.keys.length grp1.calls) rolledCalls grp2.calls) :
    BagEq
      (Grouping.run { keys := keyMap.map Expr.col, sets := none, calls := rolledCalls } (grp1.run t))
      (grp2.run t) := by
  let rolledSpec : Grouping := { keys := keyMap.map Expr.col, sets := none, calls := rolledCalls }
  have hne_km : keyMap ≠ [] := by
    intro h
    rw [h] at hkm
    simp only [List.map_nil] at hkm
    exact hne2 (List.map_eq_nil_iff.mp hkm.symm)
  have hne_rolled : rolledSpec.keys ≠ [] := by
    intro h
    exact hne_km (List.map_eq_nil_iff.mp h)
  let t1 := grp1.run t
  let ks1 := (t.map (project grp1.keys)).eraseDups
  let f1 : Row → Row := fun gk1 =>
    gk1 ++ grp1.calls.map fun call => call.run (t.filter fun r => project grp1.keys r == gk1)
  have ht1 : t1 = ks1.map f1 := grouping_run_none_nonempty grp1 hsets1 hne1 t
  have hproj_f1 : ∀ gk1 ∈ ks1,
      project (keyMap.map Expr.col) (f1 gk1) = project (keyMap.map Expr.col) gk1 := by
    intro gk1 hgk1
    rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hgk1) with ⟨r0, _, hr0⟩
    have hlen : gk1.length = grp1.keys.length := by rw [← hr0]; simp [project]
    exact project_keyMap_append_prefix grp1.keys grp2.keys keyMap hkm gk1 _ hlen
  let ks2' := (t1.map (project (keyMap.map Expr.col))).eraseDups
  let ks2 := (t.map (project grp2.keys)).eraseDups
  have hrolled_run :
      rolledSpec.run t1 =
        ks2'.map fun gk2 =>
          gk2 ++ rolledCalls.map fun rc =>
            rc.run (t1.filter fun row1 => project (keyMap.map Expr.col) row1 == gk2) :=
    grouping_run_none_nonempty rolledSpec rfl hne_rolled t1
  have hgrp2_run :
      grp2.run t =
        ks2.map fun gk2 =>
          gk2 ++ grp2.calls.map fun c =>
            c.run (t.filter fun r => project grp2.keys r == gk2) :=
    grouping_run_none_nonempty grp2 hsets2 hne2 t
  have hks_mem : ∀ gk2, gk2 ∈ ks2' ↔ gk2 ∈ ks2 := by
    intro gk2
    constructor
    · intro h
      have hmem1 : gk2 ∈ t1.map (project (keyMap.map Expr.col)) := SetEq.mem_eraseDups.mp h
      rw [ht1, List.map_map] at hmem1
      rcases List.mem_map.mp hmem1 with ⟨gk1, hgk1, hgk1_eq⟩
      simp only [Function.comp_apply, hproj_f1 gk1 hgk1] at hgk1_eq
      rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hgk1) with ⟨r, hr, rfl⟩
      rw [project_keyMap_of_project grp1.keys grp2.keys keyMap hkm r] at hgk1_eq
      rw [← hgk1_eq]
      exact SetEq.mem_eraseDups.mpr (List.mem_map_of_mem hr)
    · intro h
      rcases List.mem_map.mp (SetEq.mem_eraseDups.mp h) with ⟨r, hr, rfl⟩
      let gk1 := project grp1.keys r
      have hgk1 : gk1 ∈ ks1 := SetEq.mem_eraseDups.mpr (List.mem_map_of_mem hr)
      have hrow1 : f1 gk1 ∈ t1 := by rw [ht1]; exact List.mem_map_of_mem hgk1
      have heq : project (keyMap.map Expr.col) (f1 gk1) = project grp2.keys r := by
        rw [hproj_f1 gk1 hgk1]
        exact project_keyMap_of_project grp1.keys grp2.keys keyMap hkm r
      rw [← heq]
      exact SetEq.mem_eraseDups.mpr (List.mem_map_of_mem hrow1)
  have hks_perm : ks2'.Perm ks2 :=
    (List.perm_ext_iff_of_nodup (SetEq.nodup_eraseDups _) (SetEq.nodup_eraseDups _)).mpr hks_mem
  have hrow_eq : ∀ gk2 ∈ ks2,
      gk2 ++ rolledCalls.map (fun rc =>
        rc.run (t1.filter fun row1 => project (keyMap.map Expr.col) row1 == gk2)) =
      gk2 ++ grp2.calls.map (fun c =>
        c.run (t.filter fun r => project grp2.keys r == gk2)) := by
    intro gk2 hgk2
    congr 1
    let fineKeys := ks1.filter fun gk1 => project (keyMap.map Expr.col) gk1 == gk2
    let coarseGroup := t.filter fun r => project grp2.keys r == gk2
    have hfineRows :
        t1.filter (fun row1 => project (keyMap.map Expr.col) row1 == gk2) =
          fineKeys.map f1 := by
      rw [ht1, List.filter_map]
      congr 1
      apply List.filter_congr
      intro gk1 hgk1
      simp only [Function.comp_apply, hproj_f1 gk1 hgk1]
    have hfk_sub : ∀ gk1 ∈ fineKeys, gk1 ∈ t.map (project grp1.keys) := by
      intro gk1 hgk1
      exact SetEq.mem_eraseDups.mp (List.mem_filter.mp hgk1).1
    have hne_fk : fineKeys ≠ [] := by
      rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hgk2) with ⟨r, hr, hr_eq⟩
      let gk1 := project grp1.keys r
      have hgk1_ks1 : gk1 ∈ ks1 := SetEq.mem_eraseDups.mpr (List.mem_map_of_mem hr)
      have hgk1_pred : (project (keyMap.map Expr.col) gk1 == gk2) = true := by
        rw [beq_iff_eq, project_keyMap_of_project grp1.keys grp2.keys keyMap hkm r, hr_eq]
      have hmem_fk : gk1 ∈ fineKeys := List.mem_filter.mpr ⟨hgk1_ks1, hgk1_pred⟩
      exact List.ne_nil_of_mem hmem_fk
    have hperm_part :
        (fineKeys.map fun gk1 => t.filter fun r => project grp1.keys r == gk1).flatten.Perm
          coarseGroup := by
      have hbase := partition_flatten_perm (project grp1.keys) fineKeys coarseGroup
        (List.Nodup.filter _ (SetEq.nodup_eraseDups _))
        (by
          intro r hr
          rcases List.mem_filter.mp hr with ⟨hr_t, hr_gk2⟩
          rw [beq_iff_eq] at hr_gk2
          refine List.mem_filter.mpr ⟨SetEq.mem_eraseDups.mpr (List.mem_map_of_mem hr_t), ?_⟩
          rw [beq_iff_eq, project_keyMap_of_project grp1.keys grp2.keys keyMap hkm r, hr_gk2])
      have hmap_eq :
          fineKeys.map (fun gk1 => coarseGroup.filter fun r => project grp1.keys r == gk1) =
          fineKeys.map (fun gk1 => t.filter fun r => project grp1.keys r == gk1) := by
        apply List.map_congr_left
        intro gk1 hgk1
        have hgk1_eq : project (keyMap.map Expr.col) gk1 = gk2 :=
          beq_iff_eq.mp (List.mem_filter.mp hgk1).2
        simp only [coarseGroup, List.filter_filter]
        apply List.filter_congr
        intro r _
        by_cases h : project grp1.keys r = gk1
        · have h2 : project grp2.keys r = gk2 := by
            rw [← project_keyMap_of_project grp1.keys grp2.keys keyMap hkm r, h, hgk1_eq]
          simp [h, h2]
        · simp [h]
      rw [← hmap_eq]
      exact hbase
    rw [hfineRows]
    have hmap_calls :
        ∀ {rcs cs : List AggCall},
          List.Forall₂ (RollupCallMatches grp1.keys.length grp1.calls) rcs cs →
          rcs.map (fun rc => rc.run (fineKeys.map f1)) =
          cs.map (fun c => c.run coarseGroup) := by
      intro rcs cs h
      induction h with
      | nil => rfl
      | cons hhd _ ih =>
        exact congrArg₂ List.cons
          (coarseRollupCall_sound grp1 t fineKeys coarseGroup hfk_sub hne_fk hperm_part _ _ hhd)
          ih
    exact hmap_calls hcalls
  change (rolledSpec.run t1).Perm (grp2.run t)
  rw [hrolled_run, hgrp2_run]
  have h1 := hks_perm.map (fun gk2 =>
    gk2 ++ rolledCalls.map fun rc =>
      rc.run (t1.filter fun row1 => project (keyMap.map Expr.col) row1 == gk2))
  rw [List.map_congr_left hrow_eq] at h1
  exact h1

/-! ## 6. DAG Matcher, `tryCoarseSubsumption`, `BagExpansion`, and `Rule` -/

/-- Scan `rest` (a suffix of `g` starting at `offset`) for a finer grouped aggregate
sharing an equivalent input sub-DAG (`sameSubdag`) with `i` whose keys and aggregate
calls subsume `grp2`. -/
def findCoarseSource (g : Graph) (grp2 : Grouping) (i : Nat) :
    Graph → Nat → Option (Nat × Grouping × Nat × List Nat × List AggCall)
  | [], _ => none
  | n :: rest, offset =>
    match n with
    | .aggregate grp1 j =>
      if grp1.sets.isNone && !grp1.keys.isEmpty && sameSubdag 16 g (offset + 1 + j) i then
        match findKeyMap grp1.keys grp2.keys,
              findRollupCalls grp1.keys.length grp1.calls grp2.calls with
        | some keyMap, some rolledCalls => some (offset, grp1, j, keyMap, rolledCalls)
        | _, _ => findCoarseSource g grp2 i rest (offset + 1)
      else
        findCoarseSource g grp2 i rest (offset + 1)
    | _ => findCoarseSource g grp2 i rest (offset + 1)

private theorem findCoarseSource_spec (g : Graph) (grp2 : Grouping) (i : Nat) :
    ∀ (rest : Graph) (offset hIdx : Nat) (grp1 : Grouping) (j : Nat)
      (keyMap : List Nat) (rolledCalls : List AggCall),
      findCoarseSource g grp2 i rest offset = some (hIdx, grp1, j, keyMap, rolledCalls) →
      offset ≤ hIdx ∧
      rest[hIdx - offset]? = some (.aggregate grp1 j) ∧
      sameSubdag 16 g (hIdx + 1 + j) i = true ∧
      grp1.sets = none ∧
      grp1.keys ≠ [] ∧
      keyMap.map (fun k => grp1.keys[k]?) = grp2.keys.map some ∧
      List.Forall₂ (RollupCallMatches grp1.keys.length grp1.calls) rolledCalls grp2.calls
  | [], _, _, _, _, _, _, h => by simp [findCoarseSource] at h
  | n :: rest, offset, hIdx, grp1, j, keyMap, rolledCalls, h => by
    have step_rest
        (hrec : findCoarseSource g grp2 i rest (offset + 1) =
          some (hIdx, grp1, j, keyMap, rolledCalls)) :
        offset ≤ hIdx ∧
        (n :: rest)[hIdx - offset]? = some (.aggregate grp1 j) ∧
        sameSubdag 16 g (hIdx + 1 + j) i = true ∧
        grp1.sets = none ∧
        grp1.keys ≠ [] ∧
        keyMap.map (fun k => grp1.keys[k]?) = grp2.keys.map some ∧
        List.Forall₂ (RollupCallMatches grp1.keys.length grp1.calls) rolledCalls grp2.calls := by
      rcases findCoarseSource_spec g grp2 i rest (offset + 1) hIdx grp1 j keyMap rolledCalls hrec with
        ⟨hle, hget, hsame, hsets, hne, hkm, hcalls⟩
      refine ⟨by omega, ?_, hsame, hsets, hne, hkm, hcalls⟩
      have hsub : hIdx - offset = (hIdx - (offset + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact hget
    cases n with
    | aggregate grp0 j0 =>
      simp only [findCoarseSource] at h
      split at h
      · next hcond =>
        cases hkm0 : findKeyMap grp0.keys grp2.keys with
        | none =>
          simp only [hkm0] at h
          exact step_rest h
        | some km0 =>
          cases hrc0 : findRollupCalls grp0.keys.length grp0.calls grp2.calls with
          | none =>
            simp only [hkm0, hrc0] at h
            exact step_rest h
          | some rc0 =>
            simp only [hkm0, hrc0, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,
              Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
            exact ⟨Nat.le_refl _, by simp, hcond.2, hcond.1.1, hcond.1.2,
              findKeyMap_spec grp0.keys grp2.keys km0 hkm0,
              findRollupCalls_spec grp0.keys.length grp0.calls grp2.calls rc0 hrc0⟩
      · exact step_rest h
    | _ =>
      simp only [findCoarseSource] at h
      exact step_rest h

/-- A prior aggregate on the same input can serve this consumer directly.
    Compare complete calls, including distinctness, filters and ordering.
    This avoids a rollup (including SUM over SUM) for identical grouping. -/
private def coversGrouping (g : Graph) (wanted : Grouping) (i off : Nat) : Bool :=
  match prior g off with
  | .aggregate prev j =>
    wanted.keys == prev.keys && wanted.sets == prev.sets &&
      wanted.calls.all (prev.calls.contains ·) && sameSubdag 16 g j i
  | _ => false

private def reuseGroupedResults : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      match (List.range g.length).find? (coversGrouping g spec i) with
      | some off =>
        match prior g off with
        | .aggregate prev _ =>
          if spec == prev then .bypass off
          else .keep (.project (spec.callsProjection prev.calls) off)
        | _ => .keep n
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next spec i =>
      split
      · next off h =>
        have hc := List.find?_some h
        split
        · next prev j hprev =>
          simp only [coversGrouping, hprev, Bool.and_eq_true, beq_iff_eq,
            List.all_eq_true, List.contains_iff_mem] at hc
          obtain ⟨⟨⟨hk,hs⟩,hsub⟩,he⟩ := hc
          have hout : read (tables db g) off = prev.run (read (tables db g) i) := by
            rw [← prior_exec db g off, hprev]
            exact congrArg prev.run (sameSubdag_sound db g 16 j i he)
          split
          · next hEq =>
            rw [eq_of_beq hEq]
            exact hout
          · change (read (tables db g) off).map _ = spec.run _
            rw [hout]
            have hprev' : prev = { spec with calls := prev.calls } := by
              cases prev; cases spec; simp_all
            exact (congrArg (fun s : Grouping =>
              (s.run (read (tables db g) i)).map (project (spec.callsProjection prev.calls)))
              hprev').trans (spec.callsProjection_sound _ hsub _)
        · rfl
      · rfl
    · rfl

private theorem joinKey_test {w k : Nat} {a : Row} (hw : a.length = w) (hk : k < w) (b : Row) :
    test (.eq (.col k) (.col w)) (a ++ b) = true ↔
      Row.atCol a k ≠ .null ∧ Row.atCol a k = Row.atCol b 0 := by
  subst w
  have ht := Pred.eq_spec (a ++ b) (.col k) (.col a.length)
  simp only [Expr.eval, Row.atCol, List.getElem?_append_left hk,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ht
  rw [← show (Pred.eq (.col k) (.col a.length)).eval (a ++ b) = some true ↔
    Row.atCol a k ≠ .null ∧ Row.atCol a k = Row.atCol b 0 from ht]
  unfold test
  cases (Pred.eq (.col k) (.col a.length)).eval (a ++ b) <;> simp [Truth.accept]

/-- The semi join checks existence of the same key later consumed by the
    inner join. A strict key makes the qualifying row unique, so filtering
    the grouped input directly preserves even the original output order. -/
private theorem joinFilteredKey (L R : Table) (q : Pred) (w k : Nat)
    (hw : ∀ a ∈ L, a.length = w) (hk : k < w) (hu : StrictKey R [0]) :
    let p := Pred.eq (.col k) (.col w)
    joinRows .inner p L (R.filter (test q)) =
      joinRows .inner p (joinRows .semi p L ((R.filter (test q)).map (project [.col 0]))) R := by
  intro p
  let selected := R.filter (test q)
  let keep := fun a : Row => !((selected.map (project [.col 0])).filter
    (fun b => test p (a ++ b))).isEmpty
  have hkeep (a : Row) (ha : a ∈ L) (b : Row) (hb : b ∈ R)
      (ht : test p (a ++ b) = true) : keep a = test q b := by
    have he := (joinKey_test (hw a ha) hk b).mp ht
    apply Bool.eq_iff_iff.mpr
    simp only [keep, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    constructor
    · intro h
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨hm,hpm⟩ := List.mem_filter.mp hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      have hkey := ((joinKey_test (hw a ha) hk _).mp hpm).2
      have heq : b = z := hu.determines hb (List.mem_filter.mp hz).1 (by
        simp only [List.map_cons,List.map_nil]
        rw [← he.2,hkey]
        rfl)
      exact heq.symm ▸ (List.mem_filter.mp hz).2
    · intro h
      have hm : project [.col 0] b ∈ selected.map (project [.col 0]) :=
        List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,h⟩,rfl⟩
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hm,(joinKey_test (hw a ha) hk _).mpr he⟩)
  simp only [joinRows, limitRows, List.filter_flatMap]
  change L.flatMap _ = (L.filter keep).flatMap _
  simp only [List.filter_map,Function.comp_def]
  induction L with
  | nil => rfl
  | cons a ls ih =>
    have hi := ih (fun x hx => hw x (by simp [hx])) (fun x hx => hkeep x (by simp [hx]))
    rw [List.flatMap_cons, List.filter_cons, hi]
    cases hka : keep a with
    | false =>
      have he : (R.filter (test q)).filter (fun b => test p (a ++ b)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb ht
        have ha := hkeep a (by simp) b (List.mem_filter.mp hb).1 ht
        rw [hka, (List.mem_filter.mp hb).2] at ha
        contradiction
      simp [he]
    | true =>
      have he : (R.filter (test q)).filter (fun b => test p (a ++ b)) =
          R.filter (fun b => test p (a ++ b)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro b hb
        cases ht : test p (a ++ b) with
        | false => simp
        | true => simp [← hkeep a (by simp) b hb ht,hka]
      simp [he,List.flatMap_cons]

private def eligibilityInput (g : Graph) (i : Nat) : Option (Pred × Nat) :=
  match prior g i with
  | .calc q [.col 0] a => some (q,a)
  | .project [.col 0] j =>
    match prior g j with
    | .filter q a => some (q,a)
    | _ => none
  | _ => none

private theorem eligibilityInput_sound (db : DB) (g : Graph) {i a : Nat} {q : Pred}
    (h : eligibilityInput g i = some (q,a)) :
    read (tables db g) i = ((read (tables db g) a).filter (test q)).map (project [.col 0]) := by
  rw [← prior_exec db g i]
  unfold eligibilityInput at h
  split at h
  · next q' a' he =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [he,h.1,h.2]; rfl
  · next j he =>
    split at h
    · next q' a' hj =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [he, h.1.symm, h.2.symm]
      change (read (tables db g) j).map _ = _
      rw [← prior_exec db g j,hj]; rfl
    · contradiction
  · contradiction

private def consumeFilteredGroup : Expansion where
  apply g n := match n with
    | .join .inner (.eq (.col k) (.col w)) i r =>
      match prior g i with
      | .join .semi p l j =>
        match eligibilityInput g j with
        | some (q,a) =>
          if k < w ∧ p = .eq (.col k) (.col w) ∧
             read (tabulate rowWidthProperty.derive g) l = some w ∧
             [0] ∈ read (tabulate (keysProperty .none).derive g) r ∧ sameSubdag 16 g a r then
            ⟨[.join .inner p (l+1) 0,.filter q r],0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next k w i r =>
      split
      · next p l j hi =>
        split
        · next q a hj =>
          split
          · next h =>
            obtain ⟨hk,rfl,hw,hu,he⟩ := h
            have hl := rowWidthProperty.correct db trivial g l w hw
            have hr := (keysProperty .none).correct db (TableConstraints.holds_none db) g r [0] hu
            have heq := eligibilityInput_sound db g hj
            rw [sameSubdag_sound db g 16 a r he] at heq
            simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
              Node.exec, read_cons, ← prior_exec db g i, hi, heq]
            exact joinFilteredKey _ _ q w k hl hk hr
          · rfl
        · rfl
      · rfl
    · rfl


private def aggregateInput : Node → Bool
  | .aggregate .. => true
  | _ => false

/-- A newly consumed qualifying group can restrict the middle input before
    joining the leading relation. Preserve the original left-to-right row
    order even when the result is subsequently limited. -/
private def joinFilteredFirst : Expansion where
  apply g n := match n with
    | .join .inner (.eq (.col k) (.col w)) i r =>
      match prior g i, prior g r with
      | .join .inner p l m, .filter _ a =>
        let widths := tabulate rowWidthProperty.derive g
        match read widths l, read widths m with
        | some u, some v =>
          if aggregateInput (prior g a) ∧ u ≤ k ∧ k < w ∧ u + v = w ∧ predColsBelow w p then
            ⟨[.join .inner p (l+1) 0, .join .inner (.eq (.col (k-u)) (.col v)) m r],0⟩
          else .keep n
        | _, _ => .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next k w i r =>
      split
      · next p l m _ _ hi _ =>
        dsimp only
        split
        · next u v hu hv =>
          split
          · next h =>
            obtain ⟨_,hk,_,rfl,hp⟩ := h
            have ha := joinRows_inner_assoc_push_bc u v p
              (.eq (.col (k-u)) (.col v)) (.const true) _ _ (read (tables db g) r)
              (rowWidthProperty.correct db trivial g l u hu)
              (rowWidthProperty.correct db trivial g m v hv) hp
            have ht (p : Pred) : test (.and p (.const true)) = test p := by
              funext x
              rw [test_and, show test (.const true) x = true from rfl, Bool.and_true]
            simp only [predShiftCols, Pred.mapExpr, exprShiftCols, Nat.add_sub_of_le hk,
              joinRows, ht] at ha
            simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
              Node.exec, read_cons, ← prior_exec db g i, hi]
            exact ha.symm
          · rfl
        · rfl
      · rfl
    · rfl

/-- After semi-join placement, offer a rollup and reuse together. A standalone
    rollup can look expensive until its child aggregate is shared with the
    eligibility branch. Keep the original direct reuse alternative as well. -/
def reuseGroupedResultsRule : Rule where
  toRuleDescriptor := ⟨"agg.reuse-grouped", "aggregate", [.explore], 34,
    fun | .aggregate .. => true | _ => false⟩
  generate p :=
    let reuse := reuseGroupedResults.toPass "agg.reuse-grouped"
    let consume := consumeFilteredGroup.toPass "agg.consume-filtered-group"
    let qualify := fun (a : Alternative p) =>
      match Alternative.fromPass a.output (joinFilteredFirst.toPass "agg.join-filtered-first") with
      | some b => [a, a.thenDo b]
      | none => [a]
    let finish := fun (a : Alternative p) =>
      match Alternative.fromPass a.output consume with
      | some b => a :: qualify (a.thenDo b)
      | none => [a]
    let direct := (Alternative.fromPass p reuse).toList.flatMap finish
    let hasSemi := p.dag.graph.any fun | .join .semi .. => true | _ => false
    let direct := if hasSemi then direct ++ (Alternative.fromPass p consume).toList.flatMap qualify else direct
    let eligible := p.dag.graph.filter Factorization.SumRollupRule.equijoinSumRollupAccepts
    if eligible.length < 2 then direct else
    let rolled := Factorization.SumRollupRule.equijoinSumRollupExpansion.toPass
      "factor.equijoin-sum-rollup"
    match Alternative.fromPass p rolled with
    | none => direct
    | some a =>
      let shared := ((Alternative.fromPass a.output reuse).map a.thenDo).toList
      direct ++ shared.flatMap finish

/-- Attempt to subsume a grouped aggregate node `n` by rolling up an existing finer
grouped aggregate in `g` over the same or `sameSubdag`-equivalent input relation. -/
def tryCoarseSubsumption (g : Graph) (n : Node) : Option Replacement :=
  match n with
  | .aggregate grp2 i =>
    if grp2.sets.isNone && !grp2.keys.isEmpty then
      match findCoarseSource g grp2 i g 0 with
      | some (hIdx, _, _, keyMap, rolledCalls) =>
        some ⟨[.aggregate { keys := keyMap.map Expr.col, sets := none, calls := rolledCalls } hIdx], 0⟩
      | none => none
    else none
  | _ => none

theorem tryCoarseSubsumption_sound (db : DB) (g : Graph) (n : Node) (rep : Replacement)
    (h : tryCoarseSubsumption g n = some rep) :
    BagEq (rep.result db g) (n.exec db (read (tables db g))) := by
  cases n with
  | aggregate grp2 i =>
    unfold tryCoarseSubsumption at h
    dsimp only at h
    split at h
    · next hgrp2 =>
      cases hfind : findCoarseSource g grp2 i g 0 with
      | none => simp [hfind] at h
      | some res =>
        rcases res with ⟨hIdx, grp1, j, keyMap, rolledCalls⟩
        simp only [hfind, Option.some.injEq] at h
        subst h
        rcases findCoarseSource_spec g grp2 i g 0 hIdx grp1 j keyMap rolledCalls hfind with
          ⟨_, hget, hsame, hsets1, hne1, hkm, hcalls⟩
        simp only [Nat.sub_zero] at hget
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,
          Bool.not_eq_true', List.isEmpty_eq_false_iff] at hgrp2
        have hread1 : read (tables db g) hIdx = grp1.run (read (tables db g) (hIdx + 1 + j)) := by
          have hr := read_tables_at db g hIdx (.aggregate grp1 j) hget
          simpa [Node.exec] using hr
        have hsub : read (tables db g) (hIdx + 1 + j) = read (tables db g) i :=
          sameSubdag_sound db g 16 (hIdx + 1 + j) i hsame
        rw [hsub] at hread1
        change BagEq
          (Grouping.run { keys := keyMap.map Expr.col, sets := none, calls := rolledCalls }
            (read (tables db g) hIdx))
          (grp2.run (read (tables db g) i))
        rw [hread1]
        exact coarseSubsumption_bagEq grp1 grp2 keyMap rolledCalls (read (tables db g) i)
          hsets1 hne1 hgrp2.1 hgrp2.2 hkm hcalls
    · simp at h
  | _ => simp [tryCoarseSubsumption] at h

/-- Verified `BagExpansion` for **Aggregate Subsumption Through Coarser Grouping**
(`agg.coarse-subsumption`). -/
def coarseSubsumptionExpansion : BagExpansion where
  apply g n := (tryCoarseSubsumption g n).getD (.keep n)
  sound db g n := by
    cases h : tryCoarseSubsumption g n with
    | none => exact BagEq.refl _
    | some rep =>
      simp only [Option.getD_some]
      exact tryCoarseSubsumption_sound db g n rep h

/-- Verified bag-preserving rule for aggregate subsumption through coarser grouping
(`agg.coarse-subsumption`). -/
def coarseSubsumptionRule : Rule :=
  .ofBagExpansion ⟨"agg.coarse-subsumption", "aggregate", [.explore], 47,
    fun | .aggregate .. => true | _ => false⟩ coarseSubsumptionExpansion

end SummonDB.DAG
