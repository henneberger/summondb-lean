import SummonDB.Rewrite.Expansion
import SummonDB.Rules.Aggregate.Partial
import SummonDB.Semantics.Refinement.Sets

namespace SummonDB.DAG

/-!
# Global Aggregate Rollup from Existing Grouped Aggregate (`agg.global-from-grouped`)

Derives a single-call global aggregate (`SUM`, `MIN`, `MAX`) directly from an
existing grouped aggregate over the same input table:

```
  g[hIdx] = Aggregate(grp, j)      (grp.sets = none, grp.keys ≠ [], grp.calls[pos] = c)
  n       = Aggregate(glob, i)     (glob = { keys := [], sets := none, calls := [c] }, hIdx + 1 + j = i)
    ==>
  Aggregate({ keys := [], calls := [rollup(c.fn, grp.keys.length + pos)] }, hIdx)
```

Because `grp.keys ≠ []` and `grp.sets = none`, `grp.run t` partitions `t` into
disjoint groups whose concatenation is a permutation of `t`. Rolling up `SUM`,
`MIN`, or `MAX` over the per-group results produces the exact same scalar cell
as evaluating `c` directly on `t` (including when `t = []` or all groups yield
`NULL`).
-/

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

private theorem aggState_init_perm (a : Aggregate) {xs ys : Table} (h : xs.Perm ys) :
    AggState.init a xs = AggState.init a ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    change AggState.init a ([x] ++ _) = AggState.init a ([x] ++ _)
    rw [AggState.init_append, AggState.init_append, ih]
  | swap x y l =>
    change AggState.init a (([y] ++ [x]) ++ l) = AggState.init a (([x] ++ [y]) ++ l)
    rw [AggState.init_append, AggState.init_append,
      AggState.init_append, AggState.init_append, AggState.merge_comm_init]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem aggregate_eval_perm (a : Aggregate) {xs ys : Table} (h : xs.Perm ys) :
    a.eval xs = a.eval ys := by
  rw [← AggState.finish_init, ← AggState.finish_init, aggState_init_perm a h]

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

private def isRollupable : Aggregate → Bool
  | .sum _ | .min _ | .max _ => true
  | _ => false

private def rollupCall (fn : Aggregate) (outCol : Nat) : AggCall :=
  { fn := match fn with
    | .sum _ => .sum (.col outCol)
    | .min _ => .min (.col outCol)
    | .max _ => .max (.col outCol)
    | f => f }

private def findCallPos (c : AggCall) : List AggCall → Option Nat
  | [] => none
  | x :: xs => if x == c then some 0 else (findCallPos c xs).map (· + 1)

private theorem findCallPos_spec (c : AggCall) :
    ∀ (calls : List AggCall) (pos : Nat),
      findCallPos c calls = some pos → calls[pos]? = some c
  | [], _, h => by simp [findCallPos] at h
  | x :: xs, pos, h => by
    simp only [findCallPos] at h
    split at h
    · next hxc =>
      simp only [Option.some.injEq] at h
      subst h
      simp [beq_iff_eq.mp hxc]
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨p, hp, rfl⟩
      simpa using findCallPos_spec c xs p hp

private def findGroupedSource (c : AggCall) (i : Nat) :
    Graph → Nat → Option (Nat × Grouping × Nat × Nat)
  | [], _ => none
  | n :: rest, idx =>
    match n with
    | .aggregate grp j =>
      if idx + 1 + j == i && grp.sets.isNone && !grp.keys.isEmpty then
        match findCallPos c grp.calls with
        | some pos => some (idx, grp, j, pos)
        | none => findGroupedSource c i rest (idx + 1)
      else
        findGroupedSource c i rest (idx + 1)
    | _ => findGroupedSource c i rest (idx + 1)

private theorem findGroupedSource_spec (c : AggCall) (i : Nat) :
    ∀ (rest : Graph) (offset hIdx : Nat) (grp : Grouping) (j pos : Nat),
      findGroupedSource c i rest offset = some (hIdx, grp, j, pos) →
      offset ≤ hIdx ∧
      rest[hIdx - offset]? = some (.aggregate grp j) ∧
      hIdx + 1 + j = i ∧
      grp.sets = none ∧
      grp.keys ≠ [] ∧
      grp.calls[pos]? = some c
  | [], _, _, _, _, _, h => by simp [findGroupedSource] at h
  | n :: rest, offset, hIdx, grp, j, pos, h => by
    have step_rest (hrec : findGroupedSource c i rest (offset + 1) = some (hIdx, grp, j, pos)) :
        offset ≤ hIdx ∧
        (n :: rest)[hIdx - offset]? = some (.aggregate grp j) ∧
        hIdx + 1 + j = i ∧
        grp.sets = none ∧
        grp.keys ≠ [] ∧
        grp.calls[pos]? = some c := by
      rcases findGroupedSource_spec c i rest (offset + 1) hIdx grp j pos hrec with
        ⟨hle, hget, hij, hsets, hne, hpos⟩
      refine ⟨by omega, ?_, hij, hsets, hne, hpos⟩
      have hsub : hIdx - offset = (hIdx - (offset + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact hget
    cases n with
    | aggregate grp0 j0 =>
      simp only [findGroupedSource] at h
      split at h
      · next hcond =>
        cases hfind : findCallPos c grp0.calls with
        | none =>
          simp only [hfind] at h
          exact step_rest h
        | some pos0 =>
          simp only [hfind, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
            Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
          exact ⟨Nat.le_refl _, by simp, hcond.1.1, hcond.1.2, hcond.2,
            findCallPos_spec c grp0.calls pos0 hfind⟩
      · exact step_rest h
    | _ =>
      simp only [findGroupedSource] at h
      exact step_rest h

private theorem aggCall_run_simple (c : AggCall)
    (hdist : c.distinct = false) (hfilt : c.filter = .const true) (t : Table) :
    c.run t = ((c.fn.eval t).map Cell.num).getD .null := by
  have hfilter : t.filter (test (.const true)) = t := by
    simp [test, Pred.eval, Truth.accept]
  unfold AggCall.run
  simp only [hdist, hfilt, hfilter, Bool.false_eq_true, ↓reduceIte]
  rw [aggregate_eval_perm c.fn (orderRows_perm c.order t)]

private theorem globalRollup_sound (grp : Grouping) (c : AggCall) (pos : Nat) (t : Table)
    (hsets : grp.sets = none) (hne : grp.keys ≠ [])
    (hpos : grp.calls[pos]? = some c)
    (hdist : c.distinct = false) (hfilt : c.filter = .const true)
    (hroll : isRollupable c.fn = true) :
    Grouping.run { keys := [], calls := [rollupCall c.fn (grp.keys.length + pos)] } (grp.run t) =
      Grouping.run { keys := [], sets := none, calls := [c] } t := by
  have hsingle_out :
      Grouping.run { keys := [], calls := [rollupCall c.fn (grp.keys.length + pos)] } (grp.run t) =
        [[(rollupCall c.fn (grp.keys.length + pos)).run (grp.run t)]] := by
    simp [Grouping.run, project]
  have hsingle_glob :
      Grouping.run { keys := [], sets := none, calls := [c] } t = [[c.run t]] := by
    simp [Grouping.run, project]
  rw [hsingle_out, hsingle_glob]
  congr 1; congr 1
  rw [aggCall_run_simple c hdist hfilt t]
  rw [aggCall_run_simple (rollupCall c.fn (grp.keys.length + pos)) rfl rfl (grp.run t)]
  congr 1; congr 1
  let outCol := grp.keys.length + pos
  let ks := (t.map (project grp.keys)).eraseDups
  let ps := ks.map fun gk => t.filter fun r => project grp.keys r == gk
  have hnums :
      numbers (.col outCol) (grp.run t) = ps.filterMap (fun g => c.fn.eval g) := by
    rw [grouping_run_none_nonempty grp hsets hne t]
    simp only [numbers, ps, ks, List.filterMap_map]
    apply List.filterMap_congr
    intro gk hgk
    have hmem_map : gk ∈ t.map (project grp.keys) := SetEq.mem_eraseDups.mp hgk
    rcases List.mem_map.mp hmem_map with ⟨r0, _, hr0⟩
    have hgk_len : gk.length = grp.keys.length := by
      rw [← hr0]; simp [project]
    have hge : gk.length ≤ outCol := by omega
    have hsub : outCol - gk.length = pos := by omega
    simp only [Function.comp_apply, Expr.eval, Row.atCol,
      List.getElem?_append_right hge, hsub, List.getElem?_map, hpos, Option.map,
      Option.getD_some]
    rw [aggCall_run_simple c hdist hfilt, cell_num_getD_number?]
  have hperm : ps.flatten.Perm t := by
    apply partition_flatten_perm (project grp.keys) ks t
    · exact SetEq.nodup_eraseDups _
    · intro r hr
      exact SetEq.mem_eraseDups.mpr (List.mem_map_of_mem hr)
  dsimp only [outCol] at hnums
  cases hfn : c.fn with
  | sum e =>
    rw [hfn] at hnums
    change finishSum (numbers (.col (grp.keys.length + pos)) (grp.run t)).length
        (numbers (.col (grp.keys.length + pos)) (grp.run t)).sum = (Aggregate.sum e).eval t
    rw [hnums]
    exact (rollup_sum_eval e ps).trans (aggregate_eval_perm (.sum e) hperm)
  | min e =>
    rw [hfn] at hnums
    change (numbers (.col (grp.keys.length + pos)) (grp.run t)).min? = (Aggregate.min e).eval t
    rw [hnums]
    exact (rollup_min_eval e ps).trans (aggregate_eval_perm (.min e) hperm)
  | max e =>
    rw [hfn] at hnums
    change (numbers (.col (grp.keys.length + pos)) (grp.run t)).max? = (Aggregate.max e).eval t
    rw [hnums]
    exact (rollup_max_eval e ps).trans (aggregate_eval_perm (.max e) hperm)
  | count | countExpr _ | avg _ =>
    simp [isRollupable, hfn] at hroll

/-- Derive a single-call global aggregate (`SUM`, `MIN`, `MAX`) directly from an
existing grouped aggregate over the same input table. -/
def globalFromGroupedRule : Expansion where
  apply g n := match n with
    | .aggregate glob i =>
      if glob.keys.isEmpty && glob.sets.isNone then
        match glob.calls with
        | [c] =>
          if !c.distinct && c.filter == .const true && isRollupable c.fn then
            match findGroupedSource c i g 0 with
            | some (hIdx, grp, _, pos) =>
              let outCol := grp.keys.length + pos
              ⟨[.aggregate { keys := [], calls := [rollupCall c.fn outCol] } hIdx], 0⟩
            | none => .keep n
          else .keep n
        | _ => .keep n
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate glob i =>
      dsimp only
      split
      · next hglob =>
        cases hcalls : glob.calls with
        | nil => rfl
        | cons c rest =>
          cases rest with
          | cons _ _ => rfl
          | nil =>
            dsimp only
            split
            · next hc =>
              cases hfind : findGroupedSource c i g 0 with
              | none => rfl
              | some res =>
                rcases res with ⟨hIdx, grp, j, pos⟩
                rcases findGroupedSource_spec c i g 0 hIdx grp j pos hfind with
                  ⟨_, hget, hij, hgrp_sets, hgrp_ne, hpos⟩
                simp only [Nat.sub_zero] at hget
                simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hglob
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                have hread : read (tables db g) hIdx = grp.run (read (tables db g) i) := by
                  have h := read_tables_at db g hIdx (.aggregate grp j) hget
                  simpa [Node.exec, hij] using h
                have hglob_eq : glob = { keys := [], sets := none, calls := [c] } := by
                  cases glob
                  simp only at hglob hcalls
                  simp [hglob.1, hglob.2, hcalls]
                change Grouping.run { keys := [], calls := [rollupCall c.fn (grp.keys.length + pos)] }
                    (read (tables db g) hIdx) = glob.run (read (tables db g) i)
                rw [hread, hglob_eq]
                exact globalRollup_sound grp c pos (read (tables db g) i)
                  hgrp_sets hgrp_ne hpos hc.1.1 hc.1.2 hc.2
            · rfl
      · rfl
    | _ => rfl

end SummonDB.DAG
