import SummonDB.Rewrite.Expansion
import SummonDB.Rules.Aggregate.Partial
import SummonDB.Semantics.Refinement.Sets
import SummonDB.Semantics.Substitution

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

/-- Bounded structural equivalence check between two DAG node references in `g`.
Handles shared node indices, equal shifted `prior` nodes, transparent spool/exchange
wrappers, and recursively identical sub-DAGs. -/
private def sameSubdag : Nat → Graph → Nat → Nat → Bool
  | 0, _, x, y => x == y
  | fuel + 1, g, x, y =>
    if x == y then true
    else
      let nx := prior g x
      let ny := prior g y
      if nx == ny then true
      else match nx, ny with
        | .tableSpool a1, _ => sameSubdag fuel g a1 y
        | _, .tableSpool a2 => sameSubdag fuel g x a2
        | .exchange _ a1, _ => sameSubdag fuel g a1 y
        | _, .exchange _ a2 => sameSubdag fuel g x a2
        | .filter p1 a1, .filter p2 a2 => p1 == p2 && sameSubdag fuel g a1 a2
        | .project e1 a1, .project e2 a2 => e1 == e2 && sameSubdag fuel g a1 a2
        | .calc p1 e1 a1, .calc p2 e2 a2 => p1 == p2 && e1 == e2 && sameSubdag fuel g a1 a2
        | .aggregate s1 a1, .aggregate s2 a2 => s1 == s2 && sameSubdag fuel g a1 a2
        | .sort k1 o1 f1 a1, .sort k2 o2 f2 a2 =>
          k1 == k2 && o1 == o2 && f1 == f2 && sameSubdag fuel g a1 a2
        | .window w1 a1, .window w2 a2 => w1 == w2 && sameSubdag fuel g a1 a2
        | .join k1 p1 l1 r1, .join k2 p2 l2 r2 =>
          k1 == k2 && p1 == p2 && sameSubdag fuel g l1 l2 && sameSubdag fuel g r1 r2
        | .union u1 l1 r1, .union u2 l2 r2 =>
          u1 == u2 && sameSubdag fuel g l1 l2 && sameSubdag fuel g r1 r2
        | .intersect u1 l1 r1, .intersect u2 l2 r2 =>
          u1 == u2 && sameSubdag fuel g l1 l2 && sameSubdag fuel g r1 r2
        | .minus u1 l1 r1, .minus u2 l2 r2 =>
          u1 == u2 && sameSubdag fuel g l1 l2 && sameSubdag fuel g r1 r2
        | _, _ => false

private theorem sameSubdag_sound (db : DB) (g : Graph) :
    ∀ (fuel x y : Nat), sameSubdag fuel g x y = true →
      read (tables db g) x = read (tables db g) y
  | 0, x, y, h => by
    simp only [sameSubdag, beq_iff_eq] at h
    rw [h]
  | fuel + 1, x, y, h => by
    unfold sameSubdag at h
    split at h
    · next hxy => rw [beq_iff_eq.mp hxy]
    · dsimp only at h
      split at h
      · next hpr =>
        rw [← prior_exec db g x, ← prior_exec db g y, beq_iff_eq.mp hpr]
      · split at h
        · next a1 hnx =>
          rw [← prior_exec db g x, hnx]
          exact sameSubdag_sound db g fuel a1 y h
        · next a2 hny _ =>
          rw [← prior_exec db g y, hny]
          exact sameSubdag_sound db g fuel x a2 h
        · next _ a1 hnx _ =>
          rw [← prior_exec db g x, hnx]
          exact sameSubdag_sound db g fuel a1 y h
        · next _ a2 hny _ _ =>
          rw [← prior_exec db g y, hny]
          exact sameSubdag_sound db g fuel x a2 h
        · next p1 a1 p2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1, sameSubdag_sound db g fuel a1 a2 h.2]
        · next e1 a1 e2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1, sameSubdag_sound db g fuel a1 a2 h.2]
        · next p1 e1 a1 p2 e2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1, h.1.2, sameSubdag_sound db g fuel a1 a2 h.2]
        · next s1 a1 s2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1, sameSubdag_sound db g fuel a1 a2 h.2]
        · next k1 o1 f1 a1 k2 o2 f2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1.1, h.1.1.2, h.1.2, sameSubdag_sound db g fuel a1 a2 h.2]
        · next w1 a1 w2 a2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1, sameSubdag_sound db g fuel a1 a2 h.2]
        · next k1 p1 l1 r1 k2 p2 l2 r2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1.1, h.1.1.2,
            sameSubdag_sound db g fuel l1 l2 h.1.2, sameSubdag_sound db g fuel r1 r2 h.2]
        · next u1 l1 r1 u2 l2 r2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1,
            sameSubdag_sound db g fuel l1 l2 h.1.2, sameSubdag_sound db g fuel r1 r2 h.2]
        · next u1 l1 r1 u2 l2 r2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1,
            sameSubdag_sound db g fuel l1 l2 h.1.2, sameSubdag_sound db g fuel r1 r2 h.2]
        · next u1 l1 r1 u2 l2 r2 hnx hny =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [← prior_exec db g x, ← prior_exec db g y, hnx, hny]
          simp only [Node.exec, h.1.1,
            sameSubdag_sound db g fuel l1 l2 h.1.2, sameSubdag_sound db g fuel r1 r2 h.2]
        · contradiction

private inductive RollupKind
  | sum | min | max
  deriving DecidableEq

private def aggKindExpr : Aggregate → Option (RollupKind × Expr)
  | .sum e => some (.sum, e)
  | .min e => some (.min, e)
  | .max e => some (.max, e)
  | _ => none

private theorem aggKindExpr_props {f1 f2 : Aggregate} {k : RollupKind} {e1 e2 : Expr}
    (h1 : aggKindExpr f1 = some (k, e1)) (h2 : aggKindExpr f2 = some (k, e2)) :
    isRollupable f1 = true ∧
    (∀ outCol, rollupCall f1 outCol = rollupCall f2 outCol) ∧
    (∀ t1 t2, numbers e1 t1 = numbers e2 t2 → f1.eval t1 = f2.eval t2) := by
  cases f1 <;> cases f2 <;> simp [aggKindExpr] at h1 h2
  all_goals (rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨hk, rfl⟩; cases hk)
  all_goals exact ⟨rfl, fun _ => rfl, fun t1 t2 h => by simp [Aggregate.eval, h]⟩

private theorem numbers_map_project (es : List Expr) (e : Expr) (t : Table) :
    numbers e (t.map (SummonDB.project es)) = numbers (e.substCols es) t := by
  simp only [numbers, List.filterMap_map]
  congr 1
  funext r
  simp [Expr.subst_eval]

/-- Unwrap transparent spool/exchange and pure projection layers above an aggregate
input, substituting column references through each projection list. -/
private def unwrapProjExpr : Nat → Graph → Nat → Expr → Nat × Expr
  | 0, _, idx, e => (idx, e)
  | fuel + 1, g, idx, e =>
    match prior g idx with
    | .tableSpool sub | .exchange _ sub => unwrapProjExpr fuel g sub e
    | .project es sub => unwrapProjExpr fuel g sub (e.substCols es)
    | .calc p es sub =>
      if p == .const true then unwrapProjExpr fuel g sub (e.substCols es)
      else (idx, e)
    | _ => (idx, e)

private theorem unwrapProjExpr_numbers (db : DB) (g : Graph) :
    ∀ (fuel idx : Nat) (e : Expr),
      let (sub, e') := unwrapProjExpr fuel g idx e
      numbers e (read (tables db g) idx) = numbers e' (read (tables db g) sub)
  | 0, _, _ => rfl
  | fuel + 1, idx, e => by
    unfold unwrapProjExpr
    cases hpr : prior g idx with
    | tableSpool sub =>
      rw [← prior_exec db g idx, hpr]
      exact unwrapProjExpr_numbers db g fuel sub e
    | exchange _ sub =>
      rw [← prior_exec db g idx, hpr]
      exact unwrapProjExpr_numbers db g fuel sub e
    | project es sub =>
      rw [← prior_exec db g idx, hpr]
      dsimp only [Node.exec]
      rw [numbers_map_project]
      exact unwrapProjExpr_numbers db g fuel sub (e.substCols es)
    | «calc» p es sub =>
      dsimp only
      split
      · next hp =>
        rw [← prior_exec db g idx, hpr]
        have hfilt : (read (tables db g) sub).filter (test p) = read (tables db g) sub := by
          simp [beq_iff_eq.mp hp, test, Pred.eval, Truth.accept]
        dsimp only [Node.exec]
        rw [hfilt, numbers_map_project]
        exact unwrapProjExpr_numbers db g fuel sub (e.substCols es)
      · rfl
    | _ => rfl

private theorem cell_arith_number? (f : ℚ → ℚ → ℚ) (x y : Cell) :
    (Cell.arith f x y).number? =
      match x.number?, y.number? with
      | some a, some b => some (f a b)
      | _, _ => none := by
  unfold Cell.arith
  cases x.number? <;> cases y.number? <;> rfl

private theorem cell_absolute_number? (x : Cell) :
    x.absolute.number? =
      match x.number? with
      | some a => some (if a < 0 then -a else a)
      | none => none := by
  unfold Cell.absolute
  cases x.number? <;> rfl

private theorem checked_number_number? (x : Cell) :
    (DataType.number.checked x).number? = x.number? := by
  cases x with
  | scalar a => cases a <;> rfl
  | _ => rfl

/-- Strip redundant `.call (.cast .number)` wrappers inside numeric expressions. -/
private def stripNumCast : Expr → Expr
  | .call (.cast .number) a _ => stripNumCast a
  | .mul a b => .mul (stripNumCast a) (stripNumCast b)
  | .add a b => .add (stripNumCast a) (stripNumCast b)
  | .abs a => .abs (stripNumCast a)
  | e => e

private theorem stripNumCast_number? (e : Expr) (r : Row) :
    ((stripNumCast e).eval r).number? = (e.eval r).number? := by
  induction e with
  | col _ | lit _ => rfl
  | abs a ih =>
    simp only [stripNumCast, Expr.eval, cell_absolute_number?, ih]
  | add a b iha ihb =>
    simp only [stripNumCast, Expr.eval, cell_arith_number?, iha, ihb]
  | mul a b iha ihb =>
    simp only [stripNumCast, Expr.eval, cell_arith_number?, iha, ihb]
  | call op a b iha _ =>
    cases op with
    | cast dt =>
      cases dt with
      | scalar k =>
        cases k <;> try rfl
        simp only [stripNumCast]
        change ((stripNumCast a).eval r).number? =
          (DataType.number.checked (a.eval r)).number?
        rw [iha, checked_number_number?]
      | _ => rfl
    | _ => rfl

/-- Structural equivalence of numeric expressions modulo commutativity of `+` and `*`. -/
private def sameNumExprCore : Expr → Expr → Bool
  | .mul a1 b1, .mul a2 b2 =>
    (sameNumExprCore a1 a2 && sameNumExprCore b1 b2) ||
    (sameNumExprCore a1 b2 && sameNumExprCore b1 a2)
  | .add a1 b1, .add a2 b2 =>
    (sameNumExprCore a1 a2 && sameNumExprCore b1 b2) ||
    (sameNumExprCore a1 b2 && sameNumExprCore b1 a2)
  | .abs a1, .abs a2 => sameNumExprCore a1 a2
  | e1, e2 => e1 == e2

private theorem sameNumExprCore_number? :
    ∀ (e1 e2 : Expr), sameNumExprCore e1 e2 = true →
      ∀ r, (e1.eval r).number? = (e2.eval r).number?
  | .mul a1 b1, .mul a2 b2, h, r => by
    simp only [sameNumExprCore, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Expr.eval, cell_arith_number?]
    rcases h with ⟨ha, hb⟩ | ⟨hab, hba⟩
    · rw [sameNumExprCore_number? a1 a2 ha r, sameNumExprCore_number? b1 b2 hb r]
    · rw [sameNumExprCore_number? a1 b2 hab r, sameNumExprCore_number? b1 a2 hba r]
      cases (b2.eval r).number? <;> cases (a2.eval r).number? <;> simp [Rat.mul_comm]
  | .add a1 b1, .add a2 b2, h, r => by
    simp only [sameNumExprCore, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Expr.eval, cell_arith_number?]
    rcases h with ⟨ha, hb⟩ | ⟨hab, hba⟩
    · rw [sameNumExprCore_number? a1 a2 ha r, sameNumExprCore_number? b1 b2 hb r]
    · rw [sameNumExprCore_number? a1 b2 hab r, sameNumExprCore_number? b1 a2 hba r]
      cases (b2.eval r).number? <;> cases (a2.eval r).number? <;> simp [Rat.add_comm]
  | .abs a1, .abs a2, h, r => by
    simp only [sameNumExprCore] at h
    simp only [Expr.eval, cell_absolute_number?, sameNumExprCore_number? a1 a2 h r]
  | .col _, e2, h, r
  | .lit _, e2, h, r
  | .call _ _ _, e2, h, r
  | .mul _ _, .col _, h, r
  | .mul _ _, .lit _, h, r
  | .mul _ _, .add _ _, h, r
  | .mul _ _, .abs _, h, r
  | .mul _ _, .call _ _ _, h, r
  | .add _ _, .col _, h, r
  | .add _ _, .lit _, h, r
  | .add _ _, .mul _ _, h, r
  | .add _ _, .abs _, h, r
  | .add _ _, .call _ _ _, h, r
  | .abs _, .col _, h, r
  | .abs _, .lit _, h, r
  | .abs _, .mul _ _, h, r
  | .abs _, .add _ _, h, r
  | .abs _, .call _ _ _, h, r => by
    simp only [sameNumExprCore, beq_iff_eq] at h
    rw [h]

private def sameNumExpr (e1 e2 : Expr) : Bool :=
  sameNumExprCore (stripNumCast e1) (stripNumCast e2)

private theorem sameNumExpr_numbers {e1 e2 : Expr} (h : sameNumExpr e1 e2 = true) (t : Table) :
    numbers e1 t = numbers e2 t := by
  simp only [numbers]
  congr 1
  funext r
  rw [← stripNumCast_number? e1 r, ← stripNumCast_number? e2 r]
  exact sameNumExprCore_number? (stripNumCast e1) (stripNumCast e2) h r

/-- Check whether two already-unwrapped `(subdag, expr)` pairs yield the exact same
numeric stream, including when both sit on matching `calc`/`filter` nodes over
structurally identical sub-DAGs or differ only by numeric casts / `+`,`*` commutativity. -/
private def sameUnwrappedInput (g : Graph) (s1 : Nat) (e1 : Expr) (s2 : Nat) (e2 : Expr) : Bool :=
  if sameNumExpr e1 e2 && sameSubdag 16 g s1 s2 then true
  else
    match prior g s1, prior g s2 with
    | .calc p1 es1 b1, .calc p2 es2 b2 =>
      p1 == p2 && sameNumExpr (e1.substCols es1) (e2.substCols es2) && sameSubdag 16 g b1 b2
    | .calc p1 es1 b1, .filter p2 b2 =>
      p1 == p2 && sameNumExpr (e1.substCols es1) e2 && sameSubdag 16 g b1 b2
    | .filter p1 b1, .calc p2 es2 b2 =>
      p1 == p2 && sameNumExpr e1 (e2.substCols es2) && sameSubdag 16 g b1 b2
    | _, _ => false

private theorem sameUnwrappedInput_sound (db : DB) (g : Graph)
    (s1 : Nat) (e1 : Expr) (s2 : Nat) (e2 : Expr)
    (h : sameUnwrappedInput g s1 e1 s2 e2 = true) :
    numbers e1 (read (tables db g) s1) = numbers e2 (read (tables db g) s2) := by
  unfold sameUnwrappedInput at h
  split at h
  · next heq =>
    simp only [Bool.and_eq_true] at heq
    rw [sameSubdag_sound db g 16 s1 s2 heq.2]
    exact sameNumExpr_numbers heq.1 _
  · split at h
    · next p1 es1 b1 p2 es2 b2 hs1 hs2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [← prior_exec db g s1, ← prior_exec db g s2, hs1, hs2]
      simp only [Node.exec, numbers_map_project, h.1.1,
        sameSubdag_sound db g 16 b1 b2 h.2]
      exact sameNumExpr_numbers h.1.2 _
    · next p1 es1 b1 p2 b2 hs1 hs2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [← prior_exec db g s1, ← prior_exec db g s2, hs1, hs2]
      simp only [Node.exec, numbers_map_project, h.1.1,
        sameSubdag_sound db g 16 b1 b2 h.2]
      exact sameNumExpr_numbers h.1.2 _
    · next p1 b1 p2 es2 b2 hs1 hs2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [← prior_exec db g s1, ← prior_exec db g s2, hs1, hs2]
      simp only [Node.exec, numbers_map_project, h.1.1,
        sameSubdag_sound db g 16 b1 b2 h.2]
      exact sameNumExpr_numbers h.1.2 _
    · contradiction

private def projectedCallMatch (g : Graph) (grpIn globSub : Nat)
    (k : RollupKind) (eGlob : Expr) (c : AggCall) : Bool :=
  if !c.distinct && c.filter == .const true then
    match aggKindExpr c.fn with
    | some (k', eGrp) =>
      if k' == k then
        let (grpSub, eGrp') := unwrapProjExpr 8 g grpIn eGrp
        sameUnwrappedInput g grpSub eGrp' globSub eGlob
      else false
    | none => false
  else false

private theorem projectedCallMatch_spec (g : Graph) (grpIn globSub : Nat)
    (k : RollupKind) (eGlob : Expr) (c : AggCall)
    (h : projectedCallMatch g grpIn globSub k eGlob c = true) :
    c.distinct = false ∧
    c.filter = .const true ∧
    ∃ eGrp, aggKindExpr c.fn = some (k, eGrp) ∧
      let (grpSub, eGrp') := unwrapProjExpr 8 g grpIn eGrp
      sameUnwrappedInput g grpSub eGrp' globSub eGlob = true := by
  unfold projectedCallMatch at h
  split at h
  · next hcf =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcf
    cases hke : aggKindExpr c.fn with
    | none => simp [hke] at h
    | some ke =>
      rcases ke with ⟨k', eGrp⟩
      simp only [hke] at h
      split at h
      · next hkk =>
        have hk : k' = k := beq_iff_eq.mp hkk
        subst hk
        exact ⟨hcf.1, hcf.2, eGrp, rfl, h⟩
      · contradiction
  · contradiction

private def findProjectedCallPos (g : Graph) (grpIn globSub : Nat)
    (k : RollupKind) (eGlob : Expr) : List AggCall → Option (Nat × AggCall)
  | [] => none
  | c :: rest =>
    if projectedCallMatch g grpIn globSub k eGlob c then some (0, c)
    else (findProjectedCallPos g grpIn globSub k eGlob rest).map fun (p, c') => (p + 1, c')

private theorem findProjectedCallPos_spec (g : Graph) (grpIn globSub : Nat)
    (k : RollupKind) (eGlob : Expr) :
    ∀ (calls : List AggCall) (pos : Nat) (cGrp : AggCall),
      findProjectedCallPos g grpIn globSub k eGlob calls = some (pos, cGrp) →
      calls[pos]? = some cGrp ∧
      cGrp.distinct = false ∧
      cGrp.filter = .const true ∧
      ∃ eGrp, aggKindExpr cGrp.fn = some (k, eGrp) ∧
        let (grpSub, eGrp') := unwrapProjExpr 8 g grpIn eGrp
        sameUnwrappedInput g grpSub eGrp' globSub eGlob = true
  | [], _, _, h => by simp [findProjectedCallPos] at h
  | c :: rest, pos, cGrp, h => by
    simp only [findProjectedCallPos] at h
    split at h
    · next hmatch =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases projectedCallMatch_spec g grpIn globSub k eGlob c hmatch with
        ⟨hdist, hfilt, hex⟩
      exact ⟨by simp, hdist, hfilt, hex⟩
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨p, c'⟩, hp, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      rcases findProjectedCallPos_spec g grpIn globSub k eGlob rest p c' hp with
        ⟨hget, hdist, hfilt, hex⟩
      exact ⟨by simpa using hget, hdist, hfilt, hex⟩

private def findProjectedGroupedSource (g : Graph) (globSub : Nat)
    (k : RollupKind) (eGlob : Expr) :
    Graph → Nat → Option (Nat × Grouping × Nat × Nat × AggCall)
  | [], _ => none
  | n :: rest, idx =>
    match n with
    | .aggregate grp j =>
      if grp.sets.isNone && !grp.keys.isEmpty then
        match findProjectedCallPos g (idx + 1 + j) globSub k eGlob grp.calls with
        | some (pos, cGrp) => some (idx, grp, j, pos, cGrp)
        | none => findProjectedGroupedSource g globSub k eGlob rest (idx + 1)
      else
        findProjectedGroupedSource g globSub k eGlob rest (idx + 1)
    | _ => findProjectedGroupedSource g globSub k eGlob rest (idx + 1)

private theorem findProjectedGroupedSource_spec (g : Graph) (globSub : Nat)
    (k : RollupKind) (eGlob : Expr) :
    ∀ (rest : Graph) (offset hIdx : Nat) (grp : Grouping) (j pos : Nat) (cGrp : AggCall),
      findProjectedGroupedSource g globSub k eGlob rest offset = some (hIdx, grp, j, pos, cGrp) →
      offset ≤ hIdx ∧
      rest[hIdx - offset]? = some (.aggregate grp j) ∧
      grp.sets = none ∧
      grp.keys ≠ [] ∧
      grp.calls[pos]? = some cGrp ∧
      cGrp.distinct = false ∧
      cGrp.filter = .const true ∧
      ∃ eGrp, aggKindExpr cGrp.fn = some (k, eGrp) ∧
        let (grpSub, eGrp') := unwrapProjExpr 8 g (hIdx + 1 + j) eGrp
        sameUnwrappedInput g grpSub eGrp' globSub eGlob = true
  | [], _, _, _, _, _, _, h => by simp [findProjectedGroupedSource] at h
  | n :: rest, offset, hIdx, grp, j, pos, cGrp, h => by
    have step_rest
        (hrec : findProjectedGroupedSource g globSub k eGlob rest (offset + 1) =
          some (hIdx, grp, j, pos, cGrp)) :
        offset ≤ hIdx ∧
        (n :: rest)[hIdx - offset]? = some (.aggregate grp j) ∧
        grp.sets = none ∧
        grp.keys ≠ [] ∧
        grp.calls[pos]? = some cGrp ∧
        cGrp.distinct = false ∧
        cGrp.filter = .const true ∧
        ∃ eGrp, aggKindExpr cGrp.fn = some (k, eGrp) ∧
          let (grpSub, eGrp') := unwrapProjExpr 8 g (hIdx + 1 + j) eGrp
          sameUnwrappedInput g grpSub eGrp' globSub eGlob = true := by
      rcases findProjectedGroupedSource_spec g globSub k eGlob rest (offset + 1)
          hIdx grp j pos cGrp hrec with
        ⟨hle, hget, hsets, hne, hpos, hdist, hfilt, hex⟩
      refine ⟨by omega, ?_, hsets, hne, hpos, hdist, hfilt, hex⟩
      have hsub : hIdx - offset = (hIdx - (offset + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact hget
    cases n with
    | aggregate grp0 j0 =>
      simp only [findProjectedGroupedSource] at h
      split at h
      · next hcond =>
        cases hfind : findProjectedCallPos g (offset + 1 + j0) globSub k eGlob grp0.calls with
        | none =>
          simp only [hfind] at h
          exact step_rest h
        | some res =>
          rcases res with ⟨pos0, cGrp0⟩
          simp only [hfind, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,
            Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
          rcases findProjectedCallPos_spec g (offset + 1 + j0) globSub k eGlob
              grp0.calls pos0 cGrp0 hfind with
            ⟨hpos, hdist, hfilt, hex⟩
          exact ⟨Nat.le_refl _, by simp, hcond.1, hcond.2, hpos, hdist, hfilt, hex⟩
      · exact step_rest h
    | _ =>
      simp only [findProjectedGroupedSource] at h
      exact step_rest h

private theorem globalRollup_projected_sound (grp : Grouping) (cGrp cGlob : AggCall)
    (pos : Nat) (t1 t2 : Table) (k : RollupKind) (eGrp eGlob : Expr)
    (hsets : grp.sets = none) (hne : grp.keys ≠ [])
    (hpos : grp.calls[pos]? = some cGrp)
    (hdist1 : cGrp.distinct = false) (hfilt1 : cGrp.filter = .const true)
    (hdist2 : cGlob.distinct = false) (hfilt2 : cGlob.filter = .const true)
    (hk1 : aggKindExpr cGrp.fn = some (k, eGrp))
    (hk2 : aggKindExpr cGlob.fn = some (k, eGlob))
    (hnums : numbers eGrp t1 = numbers eGlob t2) :
    Grouping.run { keys := [], calls := [rollupCall cGlob.fn (grp.keys.length + pos)] }
        (grp.run t1) =
      Grouping.run { keys := [], sets := none, calls := [cGlob] } t2 := by
  rcases aggKindExpr_props hk1 hk2 with ⟨hroll1, hrcall, heval⟩
  rw [← hrcall (grp.keys.length + pos)]
  rw [globalRollup_sound grp cGrp pos t1 hsets hne hpos hdist1 hfilt1 hroll1]
  have h1 : Grouping.run { keys := [], sets := none, calls := [cGrp] } t1 = [[cGrp.run t1]] := by
    simp [Grouping.run, project]
  have h2 : Grouping.run { keys := [], sets := none, calls := [cGlob] } t2 = [[cGlob.run t2]] := by
    simp [Grouping.run, project]
  rw [h1, h2]
  rw [aggCall_run_simple cGrp hdist1 hfilt1 t1, aggCall_run_simple cGlob hdist2 hfilt2 t2,
    heval t1 t2 hnums]

/-- Attempt to roll up a single-call global aggregate `(glob, i)` from an existing
grouped aggregate in `g`. -/
private def tryRollupGlobal (g : Graph) (glob : Grouping) (i : Nat) : Option Node :=
  if glob.keys.isEmpty && glob.sets.isNone then
    match glob.calls with
    | [c] =>
      if !c.distinct && c.filter == .const true && isRollupable c.fn then
        match findGroupedSource c i g 0 with
        | some (hIdx, grp, _, pos) =>
          let outCol := grp.keys.length + pos
          some (.aggregate { keys := [], calls := [rollupCall c.fn outCol] } hIdx)
        | none =>
          match aggKindExpr c.fn with
          | some (k, eGlob) =>
            let (globSub, eGlob') := unwrapProjExpr 8 g i eGlob
            match findProjectedGroupedSource g globSub k eGlob' g 0 with
            | some (hIdx, grp, _, pos, _) =>
              let outCol := grp.keys.length + pos
              some (.aggregate { keys := [], calls := [rollupCall c.fn outCol] } hIdx)
            | none => none
          | none => none
      else none
    | _ => none
  else none

private theorem tryRollupGlobal_sound (db : DB) (g : Graph) (glob : Grouping) (i : Nat)
    (out : Node) (h : tryRollupGlobal g glob i = some out) :
    out.exec db (read (tables db g)) = glob.run (read (tables db g) i) := by
  unfold tryRollupGlobal at h
  split at h
  · next hglob =>
    cases hcalls : glob.calls with
    | nil => simp [hcalls] at h
    | cons c rest =>
      cases rest with
      | cons _ _ => simp [hcalls] at h
      | nil =>
        simp only [hcalls] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hglob
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          have hglob_eq : glob = { keys := [], sets := none, calls := [c] } := by
            cases glob
            simp only at hglob hcalls
            simp [hglob.1, hglob.2, hcalls]
          cases hfind : findGroupedSource c i g 0 with
          | some res =>
            rcases res with ⟨hIdx, grp, j, pos⟩
            simp only [hfind, Option.some.injEq] at h
            subst h
            rcases findGroupedSource_spec c i g 0 hIdx grp j pos hfind with
              ⟨_, hget, hij, hgrp_sets, hgrp_ne, hpos⟩
            simp only [Nat.sub_zero] at hget
            have hread : read (tables db g) hIdx = grp.run (read (tables db g) i) := by
              have hr := read_tables_at db g hIdx (.aggregate grp j) hget
              simpa [Node.exec, hij] using hr
            change Grouping.run { keys := [], calls := [rollupCall c.fn (grp.keys.length + pos)] }
                (read (tables db g) hIdx) = glob.run (read (tables db g) i)
            rw [hread, hglob_eq]
            exact globalRollup_sound grp c pos (read (tables db g) i)
              hgrp_sets hgrp_ne hpos hc.1.1 hc.1.2 hc.2
          | none =>
            simp only [hfind] at h
            cases hke : aggKindExpr c.fn with
            | none => simp [hke] at h
            | some ke =>
              rcases ke with ⟨k, eGlob⟩
              simp only [hke] at h
              cases hfind2 : findProjectedGroupedSource g
                  (unwrapProjExpr 8 g i eGlob).1 k (unwrapProjExpr 8 g i eGlob).2 g 0 with
              | none => simp [hfind2] at h
              | some res =>
                rcases res with ⟨hIdx, grp, j, pos, cGrp⟩
                simp only [hfind2, Option.some.injEq] at h
                subst h
                rcases findProjectedGroupedSource_spec g
                    (unwrapProjExpr 8 g i eGlob).1 k (unwrapProjExpr 8 g i eGlob).2
                    g 0 hIdx grp j pos cGrp hfind2 with
                  ⟨_, hget, hgrp_sets, hgrp_ne, hpos, hdist1, hfilt1, eGrp, hk1, hsame⟩
                simp only [Nat.sub_zero] at hget
                have hread : read (tables db g) hIdx =
                    grp.run (read (tables db g) (hIdx + 1 + j)) := by
                  have hr := read_tables_at db g hIdx (.aggregate grp j) hget
                  simpa [Node.exec] using hr
                have hnums1 := unwrapProjExpr_numbers db g 8 (hIdx + 1 + j) eGrp
                have hnums2 := unwrapProjExpr_numbers db g 8 i eGlob
                have hnums_mid := sameUnwrappedInput_sound db g
                  (unwrapProjExpr 8 g (hIdx + 1 + j) eGrp).1
                  (unwrapProjExpr 8 g (hIdx + 1 + j) eGrp).2
                  (unwrapProjExpr 8 g i eGlob).1
                  (unwrapProjExpr 8 g i eGlob).2 hsame
                have hnums : numbers eGrp (read (tables db g) (hIdx + 1 + j)) =
                    numbers eGlob (read (tables db g) i) :=
                  hnums1.trans (hnums_mid.trans hnums2.symm)
                change Grouping.run
                    { keys := [], calls := [rollupCall c.fn (grp.keys.length + pos)] }
                    (read (tables db g) hIdx) = glob.run (read (tables db g) i)
                rw [hread, hglob_eq]
                exact globalRollup_projected_sound grp cGrp c pos
                  (read (tables db g) (hIdx + 1 + j)) (read (tables db g) i)
                  k eGrp eGlob hgrp_sets hgrp_ne hpos hdist1 hfilt1 hc.1.1 hc.1.2
                  hk1 hke hnums
        · cases h
  · cases h

/-- Rewrite a unary wrapper chain (`.project` / `.filter` / `.calc` / `.tableSpool` / `.exchange`)
leading to a global aggregate in `g`, so rollups fire regardless of whether the grouped
or global branch appears earlier in the DAG topological order (as in Q11's join). -/
private def rewriteGlobalBranch : Nat → Graph → Nat → Option Graph
  | 0, _, _ => none
  | fuel + 1, g, idx =>
    match prior g idx with
    | .aggregate glob i =>
      match tryRollupGlobal g glob i with
      | some rolled => some [rolled]
      | none => none
    | .project es sub =>
      (rewriteGlobalBranch fuel g sub).map fun nodes => .project es 0 :: nodes
    | .filter p sub =>
      (rewriteGlobalBranch fuel g sub).map fun nodes => .filter p 0 :: nodes
    | .calc p es sub =>
      (rewriteGlobalBranch fuel g sub).map fun nodes => .calc p es 0 :: nodes
    | .tableSpool sub | .exchange _ sub =>
      rewriteGlobalBranch fuel g sub
    | _ => none

private theorem rewriteGlobalBranch_sound (db : DB) (g : Graph) :
    ∀ (fuel idx : Nat) (nodes : Graph),
      rewriteGlobalBranch fuel g idx = some nodes →
      read (tables db (nodes ++ g)) 0 = read (tables db g) idx
  | 0, _, _, h => by cases h
  | fuel + 1, idx, nodes, h => by
    unfold rewriteGlobalBranch at h
    have hpr := (prior_exec db g idx).symm
    cases hp : prior g idx with
    | aggregate glob i =>
      rw [hp] at h hpr
      dsimp only at h
      cases htry : tryRollupGlobal g glob i with
      | none => simp [htry] at h
      | some rolled =>
        simp only [htry, Option.some.injEq] at h
        subst h
        rw [hpr]
        simp only [List.cons_append, List.nil_append, tables_cons, read]
        exact tryRollupGlobal_sound db g glob i rolled htry
    | project es sub =>
      rw [hp] at h hpr
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨subNodes, hsub, rfl⟩
      have ih := rewriteGlobalBranch_sound db g fuel sub subNodes hsub
      rw [hpr]
      change (read (tables db (subNodes ++ g)) 0).map (project es) =
        (read (tables db g) sub).map (project es)
      rw [ih]
    | filter p sub =>
      rw [hp] at h hpr
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨subNodes, hsub, rfl⟩
      have ih := rewriteGlobalBranch_sound db g fuel sub subNodes hsub
      rw [hpr]
      change (read (tables db (subNodes ++ g)) 0).filter (test p) =
        (read (tables db g) sub).filter (test p)
      rw [ih]
    | «calc» p es sub =>
      rw [hp] at h hpr
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨subNodes, hsub, rfl⟩
      have ih := rewriteGlobalBranch_sound db g fuel sub subNodes hsub
      rw [hpr]
      change ((read (tables db (subNodes ++ g)) 0).filter (test p)).map (project es) =
        ((read (tables db g) sub).filter (test p)).map (project es)
      rw [ih]
    | tableSpool sub =>
      rw [hp] at h hpr
      rw [hpr]
      exact rewriteGlobalBranch_sound db g fuel sub nodes h
    | exchange _ sub =>
      rw [hp] at h hpr
      rw [hpr]
      exact rewriteGlobalBranch_sound db g fuel sub nodes h
    | _ => simp [hp] at h

/-- Derive a single-call global aggregate (`SUM`, `MIN`, `MAX`) directly from an
existing grouped aggregate over the same input table, or over a structurally
equivalent sub-DAG reached through distinct projection chains (as in TPC-H Q11). -/
def globalFromGroupedRule : Expansion where
  apply g n := match n with
    | .aggregate glob i =>
      match tryRollupGlobal g glob i with
      | some rolled => ⟨[rolled], 0⟩
      | none => .keep n
    | .join kind pred l r =>
      match rewriteGlobalBranch 8 g r with
      | some rNodes => ⟨.join kind pred (l + rNodes.length) 0 :: rNodes, 0⟩
      | none =>
        match rewriteGlobalBranch 8 g l with
        | some lNodes => ⟨.join kind pred 0 (r + lNodes.length) :: lNodes, 0⟩
        | none => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate glob i =>
      dsimp only
      cases htry : tryRollupGlobal g glob i with
      | none => rfl
      | some rolled =>
        change rolled.exec db (read (tables db g)) = glob.run (read (tables db g) i)
        exact tryRollupGlobal_sound db g glob i rolled htry
    | join kind pred l r =>
      dsimp only
      cases hr : rewriteGlobalBranch 8 g r with
      | some rNodes =>
        change (Node.join kind pred (l + rNodes.length) 0).exec db (read (tables db (rNodes ++ g))) =
          (Node.join kind pred l r).exec db (read (tables db g))
        simp only [Node.exec, read_append db rNodes g l,
          rewriteGlobalBranch_sound db g 8 r rNodes hr]
      | none =>
        dsimp only
        cases hl : rewriteGlobalBranch 8 g l with
        | some lNodes =>
          change (Node.join kind pred 0 (r + lNodes.length)).exec db (read (tables db (lNodes ++ g))) =
            (Node.join kind pred l r).exec db (read (tables db g))
          simp only [Node.exec, read_append db lNodes g r,
            rewriteGlobalBranch_sound db g 8 l lNodes hl]
        | none => rfl
    | _ => rfl

end SummonDB.DAG
