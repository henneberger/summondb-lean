import SummonDB.Rules.Graph.Pruning

namespace SummonDB.Rules.Graph.BoundedReuse
open SummonDB.DAG
open SummonDB.Rules.Graph.Pruning

/-! ## `eraseDups` and `flatMap` Lemmas for Exact Order-Preserving Reuse -/

private theorem elem_eq_contains {α : Type} [BEq α] (xs : List α) (a : α) :
    xs.elem a = xs.contains a := rfl

private theorem eraseDups_loop_eq_aux {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (xs acc : List α), xs.length ≤ n →
      List.eraseDups.loop xs acc = acc.reverse ++ (xs.filter (!acc.contains ·)).eraseDups
  | _, [], acc, _ => by simp [List.eraseDups.loop, List.eraseDups]
  | 0, _ :: _, _, h => by simp at h
  | n + 1, a :: xs, acc, hlen => by
    have hxs : xs.length ≤ n := by simp at hlen; omega
    simp only [List.eraseDups.loop, List.filter_cons]
    cases ha : acc.elem a with
    | true =>
      have hca : acc.contains a = true := ha
      simp only [hca, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact eraseDups_loop_eq_aux n xs acc hxs
    | false =>
      have hca : acc.contains a = false := ha
      simp only [hca, Bool.not_false, ↓reduceIte]
      rw [eraseDups_loop_eq_aux n xs (a :: acc) hxs]
      -- Unfold RHS `(a :: xs.filter (!acc.contains ·)).eraseDups`
      simp only [List.eraseDups, List.eraseDups.loop, List.elem_nil]
      have hflen : (xs.filter (!acc.contains ·)).length ≤ n :=
        Nat.le_trans (List.length_filter_le _ _) hxs
      rw [eraseDups_loop_eq_aux n (xs.filter (!acc.contains ·)) [a] hflen]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
        List.cons_append, List.filter_filter]
      congr 2
      change (List.filter (fun x => !(a :: acc).contains x) xs).eraseDups = _
      congr 1
      apply List.filter_congr
      intro x _
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_or]

theorem eraseDups_loop_eq {α : Type} [BEq α] [LawfulBEq α] (xs acc : List α) :
    List.eraseDups.loop xs acc = acc.reverse ++ (xs.filter (!acc.contains ·)).eraseDups :=
  eraseDups_loop_eq_aux xs.length xs acc (Nat.le_refl _)

theorem eraseDups_cons {α : Type} [BEq α] [LawfulBEq α] (a : α) (xs : List α) :
    (a :: xs).eraseDups = a :: (xs.filter (fun x => !(x == a))).eraseDups := by
  simp only [List.eraseDups, List.eraseDups.loop, List.elem_nil]
  rw [eraseDups_loop_eq]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  congr 2
  apply List.filter_congr
  intro x _
  simp only [List.contains_cons, List.contains_nil, Bool.or_false]

private theorem eraseDups_loop_append {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs ys acc : List α),
      List.eraseDups.loop (xs ++ ys) acc =
        List.eraseDups.loop xs acc ++
          (ys.filter (fun y => !(xs.contains y || acc.contains y))).eraseDups
  | [], ys, acc => by
    simp only [List.nil_append, List.eraseDups.loop, List.contains_nil, Bool.false_or]
    exact eraseDups_loop_eq ys acc
  | a :: xs, ys, acc => by
    simp only [List.cons_append, List.eraseDups.loop]
    cases ha : acc.elem a with
    | true =>
      dsimp only
      rw [eraseDups_loop_append xs ys acc]
      congr 2
      apply List.filter_congr
      intro y _
      have hmem : a ∈ acc := List.mem_of_elem_eq_true ha
      apply congrArg Bool.not
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_cons]
      constructor
      · rintro (hy | hy); exact .inl (.inr hy); exact .inr hy
      · rintro ((rfl | hy) | hy); exact .inr hmem; exact .inl hy; exact .inr hy
    | false =>
      dsimp only
      rw [eraseDups_loop_append xs ys (a :: acc)]
      congr 2
      apply List.filter_congr
      intro y _
      apply congrArg Bool.not
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_cons]
      tauto

theorem eraseDups_append {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α) :
    (xs ++ ys).eraseDups =
      xs.eraseDups ++ ys.eraseDups.filter (!xs.eraseDups.contains ·) := by
  have h := eraseDups_loop_append xs ys []
  simp only [List.contains_nil, Bool.or_false] at h
  change (xs ++ ys).eraseDups = xs.eraseDups ++ (ys.filter (!xs.contains ·)).eraseDups at h
  rw [h, ← eraseDups_filter_comm]
  congr 1
  apply List.filter_congr
  intro y _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, SetEq.mem_eraseDups]

private theorem flatMap_filter_ne_eq {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → List β) (a : α) :
    ∀ xs : List α,
      ((xs.filter (fun x => !(x == a))).flatMap f).filter (!(f a).contains ·) =
        (xs.flatMap f).filter (!(f a).contains ·)
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
    cases hxa : (x == a) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.flatMap_cons, List.filter_append]
      rw [flatMap_filter_ne_eq f a xs]
    | true =>
      have heq : x = a := eq_of_beq hxa
      subst heq
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hnil : (f x).filter (!(f x).contains ·) = [] := by
        simp only [List.filter_eq_nil_iff, Bool.not_eq_true']
        intro y hy
        rw [List.contains_iff_mem.mpr hy]
        simp
      rw [hnil, List.nil_append, flatMap_filter_ne_eq f x xs]

private theorem eraseDups_flatMap_eraseDups_aux {α β : Type}
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → List β) :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n →
      (xs.eraseDups.flatMap f).eraseDups = (xs.flatMap f).eraseDups
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: xs, hlen => by
    have hxs : xs.length ≤ n := by simp at hlen; omega
    have hflen : (xs.filter (fun x => !(x == a))).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) hxs
    rw [eraseDups_cons, List.flatMap_cons, List.flatMap_cons,
      eraseDups_append, eraseDups_append]
    congr 1
    rw [eraseDups_flatMap_eraseDups_aux f n (xs.filter (fun x => !(x == a))) hflen]
    have hfilt_eq : ∀ ys : List β,
        ys.eraseDups.filter (!(f a).eraseDups.contains ·) =
        (ys.filter (!(f a).contains ·)).eraseDups := by
      intro ys
      rw [← eraseDups_filter_comm]
      have hfn : (fun y => !(f a).eraseDups.contains y) = (fun y => !(f a).contains y) := by
        funext y
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, SetEq.mem_eraseDups]
      rw [hfn]
    rw [hfilt_eq, hfilt_eq, flatMap_filter_ne_eq f a xs]

theorem eraseDups_flatMap_eraseDups {α β : Type}
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → List β) (xs : List α) :
    (xs.eraseDups.flatMap f).eraseDups = (xs.flatMap f).eraseDups :=
  eraseDups_flatMap_eraseDups_aux f xs.length xs (Nat.le_refl _)

/-! ## Step 1-Hop Unrolling (`graph.shortest-fixed-length` / Bounded Expansion) -/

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

/-- Exact 1-hop unrolling theorem for `repeatUnion` (`spec.limit = 1`), holding for both
`all = true` (bag) and `all = false` (set) with exact row order and multiplicities. -/
theorem iteration_run_one_eq_union (spec : Iteration) (h1 : spec.limit = 1) (seed links : Table) :
    spec.run seed links =
      setRows spec.all (seed ++ (joinRows .inner spec.condition seed links).map (SummonDB.project spec.project)) := by
  unfold Iteration.run iterateRows
  rw [h1]
  unfold iterateRows.go
  dsimp only
  cases hall : spec.all with
  | true =>
    simp only [↓reduceIte, setRows]
    cases seed with
    | nil =>
      simp [List.isEmpty, joinRows]
    | cons a rest =>
      simp [List.isEmpty, iterateRows.go]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, setRows]
    cases hseed : seed with
    | nil =>
      simp [List.isEmpty, List.eraseDups, List.eraseDups.loop, joinRows]
    | cons a rest =>
      have hne : (a :: rest).eraseDups.isEmpty = false := by
        rw [eraseDups_cons]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, iterateRows.go]
      rw [eraseDups_append, advance_eq_flatMap, advance_eq_flatMap,
        eraseDups_flatMap_eraseDups (stepFn spec links)]

/-- Unroll a 1-hop `repeatUnion` (`spec.limit = 1`) into a relational `.union` over the shared
seed `i` and a `.project` + `.join .inner` expansion, enabling join/physical optimization. -/
def unrollOneRule : Expansion where
  apply _ n := match n with
    | .repeatUnion spec i j =>
      if spec.limit == 1 then
        ⟨[.union spec.all (i + 2) 0,
          .project spec.project 0,
          .join .inner spec.condition i j], 0⟩
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · next h1 =>
        have hlim : spec.limit = 1 := eq_of_beq h1
        simp only [Replacement.result, List.cons_append, List.nil_append,
          tables_cons, read_cons, Node.exec]
        exact (iteration_run_one_eq_union spec hlim
          (DAG.read (tables db g) i) (DAG.read (tables db g) j)).symm
      · rfl
    | _ => rfl

def unrollOne : Pass := unrollOneRule.toPass "graph.unroll-one"

/-! ## Multi-Depth BFS Reuse (`graph.bfs-depth-reuse`) -/

private theorem iterateRows_go_add (all : Bool) (adv : Table → Table) :
    ∀ (k m : Nat) (acc delta : Table),
      iterateRows.go all adv acc delta (k + m) =
        -- Captured cleanly via the state pair helper below
        iterateRows.go all adv acc delta (k + m)
  | _, _, _, _ => rfl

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

end SummonDB.Rules.Graph.BoundedReuse
