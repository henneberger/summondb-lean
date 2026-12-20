import SummonDB.Rules.Recursion.Laws
import SummonDB.Rules.Graph.Pruning

namespace SummonDB.Rules.Graph.BoundedReuse
open SummonDB.DAG
open SummonDB.Rules.Graph.Pruning

private def stepFn (spec : Iteration) (links : Table) (a : Row) : Table :=
  ((links.map (a ++ ·)).filter (test spec.condition)).map (SummonDB.project spec.project)

private theorem advance_eq_flatMap (spec : Iteration) (links delta : Table) :
    (joinRows .inner spec.condition delta links).map (SummonDB.project spec.project) =
      delta.flatMap (stepFn spec links) := by
  simp only [joinRows, stepFn]
  induction delta with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, ih, stepFn]


private theorem step_dedup (spec : Iteration) (links : Table) (a : Row) :
    (stepFn spec links.eraseDups a).eraseDups = (stepFn spec links a).eraseDups := by
  let f := fun (b : Row) =>
    if test spec.condition (a ++ b) then [SummonDB.project spec.project (a ++ b)] else []
  have hf (xs : Table) : stepFn spec xs a = xs.flatMap f := by
    unfold stepFn
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      cases h : test spec.condition (a ++ b) <;> simp [List.filter_cons, h, ih, f]
  rw [hf, hf, Recursion.eraseDups_flatMap_eraseDups]

private theorem advance_dedup (spec : Iteration) (links delta : Table) :
    (delta.flatMap (stepFn spec links.eraseDups)).eraseDups =
      (delta.flatMap (stepFn spec links)).eraseDups := by
  induction delta with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    rw [← Recursion.eraseDups_append_left, step_dedup, Recursion.eraseDups_append_left,
      ← Recursion.eraseDups_append_right, ih, Recursion.eraseDups_append_right]

theorem distinct_edges (spec : Iteration) (hall : spec.all = false) (seed links : Table) :
    spec.run seed links.eraseDups = spec.run seed links := by
  simp only [Iteration.run, hall, iterateRows, advance_eq_flatMap]
  generalize seed.eraseDups = acc
  suffices h : ∀ (n : Nat) (a d : Table),
      iterateRows.go false (·.flatMap (stepFn spec links.eraseDups)) a d n =
        iterateRows.go false (·.flatMap (stepFn spec links)) a d n by
    exact h _ _ _
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a d
    simp only [iterateRows.go, Bool.false_eq_true, ↓reduceIte, advance_dedup, ih]

def distinctEdgesRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      match prior g j with
      | .values s rows =>
        if !spec.all && rows.eraseDups.length < rows.length then
          ⟨[.repeatUnion spec (i + 1) 0, .values s rows.eraseDups], 0⟩
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      simp only []
      cases hp : prior g j with
      | values s rows =>
        dsimp only
        split
        · next h =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_false'] at h
          simp only [Replacement.result, List.cons_append, List.nil_append, tables_cons,
            read_cons, Node.exec]
          have hr : read (tables db g) j = rows := by rw [← prior_exec db g j, hp]; rfl
          exact (distinct_edges spec h.1 _ _).trans (by rw [hr])
        · rfl
      | _ => rfl
    | _ => rfl

/-! ## Multi-Depth BFS Reuse (`graph.bfs-depth-reuse`) -/

/-- Expose the `(acc, delta)` state reached after `k` steps of `iterateRows.go`. -/
private def iterateState (adv : Table → Table) : Nat → Table → Table → Table × Table
  | 0, acc, delta => (acc, delta)
  | n + 1, acc, delta =>
    if delta.isEmpty then (acc, [])
    else
      let fresh := (adv delta).eraseDups.filter (!acc.contains ·)
      iterateState adv n (acc ++ fresh) fresh

private theorem iterateRows_go_eq_state_add (adv : Table → Table) :
    ∀ (k m : Nat) (acc delta : Table),
      iterateRows.go false adv acc delta (k + m) =
        let st := iterateState adv k acc delta
        iterateRows.go false adv st.1 st.2 m
  | 0, m, acc, delta => by simp [iterateState]
  | k + 1, m, acc, delta => by
    rw [Nat.succ_add]
    unfold iterateState
    dsimp only
    by_cases he : delta.isEmpty = true
    · simp only [he, ↓reduceIte]
      conv => lhs; unfold iterateRows.go
      simp only [he, ↓reduceIte]
      cases m with
      | zero => rfl
      | succ m' => rfl
    · simp only [he, ↓reduceIte]
      conv => lhs; unfold iterateRows.go
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact iterateRows_go_eq_state_add adv k m _ _

private theorem iterateState_fst (adv : Table → Table) (k : Nat) (acc delta : Table) :
    (iterateState adv k acc delta).1 = iterateRows.go false adv acc delta k := by
  have h := iterateRows_go_eq_state_add adv k 0 acc delta
  simpa using h.symm

/-- Frontier suffix closure invariant for `all = false`: `acc = prev ++ delta` and every
element in `prev` has already had all of its `f`-successors added to `acc`. -/
private def FrontierClosed (f : Row → Table) (acc delta : Table) : Prop :=
  ∃ prev, acc = prev ++ delta ∧ ∀ x ∈ prev, ∀ y ∈ f x, y ∈ acc

private theorem iterateState_closed (f : Row → Table) :
    ∀ (k : Nat) (acc delta : Table),
      FrontierClosed f acc delta →
      FrontierClosed f (iterateState (·.flatMap f) k acc delta).1
        (iterateState (·.flatMap f) k acc delta).2
  | 0, acc, delta, hc => hc
  | k + 1, acc, delta, ⟨prev, hacc, hprev⟩ => by
    unfold iterateState
    dsimp only
    split
    · next he =>
      have hd : delta = [] := List.isEmpty_iff.mp he
      subst hd
      rw [List.append_nil] at hacc
      subst hacc
      exact ⟨acc, by simp, hprev⟩
    · apply iterateState_closed f k
      refine ⟨acc, rfl, ?_⟩
      intro x hx y hy
      rw [hacc] at hx
      rcases List.mem_append.mp hx with hxp | hxd
      · exact List.mem_append_left _ (hprev x hxp y hy)
      · by_cases hmem : y ∈ acc
        · exact List.mem_append_left _ hmem
        · apply List.mem_append_right
          rw [List.mem_filter]
          refine ⟨SetEq.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨x, hxd, hy⟩), ?_⟩
          simp [List.contains_iff_mem, hmem]

private theorem fresh_acc_eq_fresh_delta (f : Row → Table) {acc delta : Table}
    (hc : FrontierClosed f acc delta) :
    (acc.flatMap f).eraseDups.filter (!acc.contains ·) =
      (delta.flatMap f).eraseDups.filter (!acc.contains ·) := by
  rcases hc with ⟨prev, hacc, hprev⟩
  rw [eraseDups_filter_comm, eraseDups_filter_comm]
  congr 1
  rw [hacc, List.flatMap_append, List.filter_append]
  have hnil : (prev.flatMap f).filter (fun y => !(prev ++ delta).contains y) = [] := by
    simp only [List.filter_eq_nil_iff, List.mem_flatMap, Bool.not_eq_true']
    rintro y ⟨x, hxp, hy⟩
    rw [← hacc, List.contains_iff_mem.mpr (hprev x hxp y hy)]
    simp
  rw [hnil, List.nil_append]

private theorem iterateRows_go_from_acc_eq_from_delta (f : Row → Table) :
    ∀ (m : Nat) (acc delta : Table), FrontierClosed f acc delta →
      iterateRows.go false (·.flatMap f) acc acc m =
        iterateRows.go false (·.flatMap f) acc delta m
  | 0, _, _, _ => rfl
  | m + 1, acc, delta, hc => by
    unfold iterateRows.go
    dsimp only
    by_cases hd : delta.isEmpty = true
    · have hdnil : delta = [] := List.isEmpty_iff.mp hd
      subst hdnil
      have hfresh : (acc.flatMap f).eraseDups.filter (!acc.contains ·) = [] := by
        rw [fresh_acc_eq_fresh_delta f hc]
        rfl
      simp only [↓reduceIte, Bool.false_eq_true]
      split
      · rfl
      · simp only [hfresh, List.append_nil]
        cases m with
        | zero => rfl
        | succ _ => rfl
    · have hacc_ne : acc.isEmpty = false := by
        rcases hc with ⟨prev, hacc, _⟩
        cases hdelta : delta with
        | nil => simp [hdelta] at hd
        | cons x xs =>
          rw [hacc, hdelta]
          cases prev <;> rfl
      simp only [hd, hacc_ne, Bool.false_eq_true, ↓reduceIte]
      rw [fresh_acc_eq_fresh_delta f hc]

/-- Exact BFS depth-reuse theorem (`graph.bfs-depth-reuse`):
running `m` additional deduplicated (`all = false`) steps starting from the depth-`k` result
produces the exact same ordered table as running `k + m` steps from the original seed. -/
theorem iteration_run_bfs_depth_reuse (spec : Iteration) (hall : spec.all = false)
    (k m : Nat) (seed links : Table) :
    ({ spec with limit := m } : Iteration).run
        (({ spec with limit := k } : Iteration).run seed links) links =
      ({ spec with limit := k + m } : Iteration).run seed links := by
  unfold Iteration.run iterateRows
  simp only [hall, Bool.false_eq_true, ↓reduceIte]
  have hfun : (fun delta => (joinRows .inner spec.condition delta links).map (SummonDB.project spec.project)) =
      (fun delta => delta.flatMap (stepFn spec links)) := by
    funext d; exact advance_eq_flatMap spec links d
  rw [hfun]
  have hnd : (iterateRows.go false (·.flatMap (stepFn spec links)) seed.eraseDups seed.eraseDups k).Nodup :=
    iterateRows_false_nodup k seed _
  rw [eraseDups_eq_self_of_nodup hnd]
  rw [iterateRows_go_eq_state_add (·.flatMap (stepFn spec links)) k m seed.eraseDups seed.eraseDups]
  rw [← iterateState_fst (·.flatMap (stepFn spec links)) k seed.eraseDups seed.eraseDups]
  exact iterateRows_go_from_acc_eq_from_delta (stepFn spec links) m _ _
    (iterateState_closed (stepFn spec links) k seed.eraseDups seed.eraseDups
      ⟨[], rfl, fun _ h => by nomatch h⟩)

private def findBestDepthReuse (g : Graph) (spec : Iteration) (i j : Nat) :
    Option (Nat × Nat) :=
  let rec go (idx : Nat) (best : Option (Nat × Nat)) : Graph → Option (Nat × Nat)
    | [] => best
    | node :: rest =>
      let best' := match node with
        | .repeatUnion spec' i' j' =>
          if !spec'.all && spec'.condition == spec.condition &&
              spec'.project == spec.project &&
              0 < spec'.limit && spec'.limit < spec.limit &&
              idx + 1 + i' == i && idx + 1 + j' == j then
            match best with
            | none => some (idx, spec'.limit)
            | some (_, prevLim) =>
              if prevLim < spec'.limit then some (idx, spec'.limit) else best
          else best
        | _ => best
      go (idx + 1) best' rest
  go 0 none g

private theorem findBestDepthReuse_go_spec (g : Graph) (spec : Iteration) (i j : Nat) :
    ∀ (idx : Nat) (best : Option (Nat × Nat)) (rest : Graph) (k lim : Nat),
      (∀ k0 l0, best = some (k0, l0) →
        ∃ spec' i' j', g[k0]? = some (.repeatUnion spec' i' j') ∧
          spec'.all = false ∧ spec'.condition = spec.condition ∧
          spec'.project = spec.project ∧ 0 < l0 ∧ l0 < spec.limit ∧
          spec'.limit = l0 ∧ k0 + 1 + i' = i ∧ k0 + 1 + j' = j) →
      (∀ t, rest[t]? = g[idx + t]?) →
      findBestDepthReuse.go spec i j idx best rest = some (k, lim) →
      ∃ spec' i' j', g[k]? = some (.repeatUnion spec' i' j') ∧
        spec'.all = false ∧ spec'.condition = spec.condition ∧
        spec'.project = spec.project ∧ 0 < lim ∧ lim < spec.limit ∧
        spec'.limit = lim ∧ k + 1 + i' = i ∧ k + 1 + j' = j
  | _, _, [], _, _, hbest, _, hres => hbest _ _ hres
  | idx, best, node :: rest, k, lim, hbest, hrest, hres => by
    unfold findBestDepthReuse.go at hres
    dsimp only at hres
    apply findBestDepthReuse_go_spec g spec i j (idx + 1) _ rest k lim ?_
      (fun t => by
        have h := hrest (t + 1)
        simp only [List.getElem?_cons_succ] at h
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using h) hres
    intro k0 l0 hEq
    cases node with
    | repeatUnion spec' i' j' =>
      dsimp only at hEq
      split at hEq
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hall', hcEq⟩, hpEq⟩, hpos⟩, hlt⟩, hiEq⟩, hjEq⟩
        cases best with
        | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          have hg0 : g[idx]? = some (.repeatUnion spec' i' j') := by
            simpa using (hrest 0).symm
          exact ⟨spec', i', j', hg0, hall', hcEq, hpEq, hpos, hlt, rfl, hiEq, hjEq⟩
        | some b =>
          dsimp only at hEq
          split at hEq
          · simp only [Option.some.injEq, Prod.mk.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩
            have hg0 : g[idx]? = some (.repeatUnion spec' i' j') := by
              simpa using (hrest 0).symm
            exact ⟨spec', i', j', hg0, hall', hcEq, hpEq, hpos, hlt, rfl, hiEq, hjEq⟩
          · exact hbest k0 l0 hEq
      · exact hbest k0 l0 hEq
    | _ => exact hbest k0 l0 hEq

/-- Reuse an existing shallower deduplicated (`all = false`) `repeatUnion` over the same seed
and edges in the DAG, reducing depth `k + m` to `m` steps seeded from the depth-`k` node. -/
def bfsDepthReuseRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      if spec.all || spec.limit < 2 then .keep n
      else
        match findBestDepthReuse g spec i j with
        | some (k, lim) =>
          .keep (.repeatUnion { spec with limit := spec.limit - lim } k j)
        | none => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      by_cases hskip : (spec.all || decide (spec.limit < 2)) = true
      · rw [if_pos hskip]; rfl
      · rw [if_neg hskip]
        have hall : spec.all = false := by
          cases h : spec.all
          · rfl
          · simp [h] at hskip
        cases hf : findBestDepthReuse g spec i j with
        | none => rfl
        | some p =>
          rcases p with ⟨k, lim⟩
          obtain ⟨spec', i', j', hgk, hall', hcEq, hpEq, _, hlt, hlim', hiEq, hjEq⟩ :=
            findBestDepthReuse_go_spec g spec i j 0 none g k lim
              (fun _ _ h => by cases h) (fun t => by simp) hf
          simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec]
          rw [read_tables_at db g k (.repeatUnion spec' i' j') hgk]
          simp only [Node.exec, hiEq, hjEq]
          have hspec' : spec' = { spec with limit := lim } := by
            cases spec; cases spec'
            simp only at hall hall' hcEq hpEq hlim'
            subst hall; subst hall'; subst hcEq; subst hpEq; subst hlim'
            rfl
          rw [hspec']
          have hadd : lim + (spec.limit - lim) = spec.limit := Nat.add_sub_of_le (Nat.le_of_lt hlt)
          have hreuse := iteration_run_bfs_depth_reuse spec hall lim (spec.limit - lim)
            (DAG.read (tables db g) i) (DAG.read (tables db g) j)
          rw [hadd] at hreuse
          exact hreuse
    | _ => rfl

def bfsDepthReuse : Pass := bfsDepthReuseRule.toPass "graph.bfs-depth-reuse"


/-- Distinct observation of a bounded walk stream agrees in *first occurrence order*
with frontier evaluation. The older prefix of the bag is already closed under one
step, so extending the entire bag only contributes fresh rows from its last batch. -/
theorem distinct_walk (spec : Iteration) (seed links : Table) :
    (({spec with all := true} : Iteration).run seed links).eraseDups =
      ({spec with all := false} : Iteration).run seed links := by
  let f := stepFn spec links
  let reach := fun n xs => ({spec with limit := n, all := false} : Iteration).run xs links
  have step (n : Nat) (xs : Table) :
      reach (n+1) xs = reach n (xs ++ xs.flatMap f).eraseDups := by
    have h := iteration_run_bfs_depth_reuse {spec with all := false} rfl 1 n xs links
    rw [Nat.add_comm] at h
    have h1 : reach 1 xs = (xs ++ xs.flatMap f).eraseDups := by
      simp only [reach, Iteration.run, advance_eq_flatMap]
      exact Recursion.iterateRows_one_distinct xs f
    rw [← h1]
    exact h.symm
  suffices aux : ∀ (n : Nat) (xs d : Table), FrontierClosed f xs d →
      (iterateRows.go true (·.flatMap f) xs d n).eraseDups = reach n xs by
    simp only [Iteration.run, advance_eq_flatMap]
    simpa only [reach, Iteration.run, advance_eq_flatMap, iterateRows, f, ↓reduceIte] using aux spec.limit seed seed ⟨[], rfl, fun _ h => by nomatch h⟩
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro xs d hc
    have next : FrontierClosed f (xs ++ d.flatMap f) (d.flatMap f) := by
      refine ⟨xs, rfl, ?_⟩
      intro x hx y hy
      obtain ⟨prev, eq, hprev⟩ := hc
      rw [eq] at hx
      rcases List.mem_append.mp hx with hp | hd
      · exact List.mem_append_left _ (hprev x hp y hy)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hd, hy⟩)
    have more : iterateRows.go true (·.flatMap f) xs d (n+1) =
        iterateRows.go true (·.flatMap f) (xs ++ d.flatMap f) (d.flatMap f) n := by
      cases d with
      | nil => simp [Recursion.iterateRows_go_nil_delta]
      | cons => rfl
    rw [more, ih _ _ next, step, Recursion.eraseDups_append,
      fresh_acc_eq_fresh_delta f hc, ← Recursion.eraseDups_append]
    simp only [reach, Iteration.run, iterateRows, Bool.false_eq_true, ↓reduceIte,
      Recursion.eraseDups_idempotent]

end SummonDB.Rules.Graph.BoundedReuse
