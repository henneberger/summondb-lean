import SummonDB.DAG.Equivalence.Consumers
import SummonDB.Rewrite.Scalar

namespace SummonDB.DAG

private theorem reachFrom_cons_of_dedup_append {n : Node} {g : Graph} {live : List Nat}
    (h0 : 0 ∈ live) {q : Nat} (hq : ReachFrom g (n.refs ++ older live).dedup q) :
    ReachFrom (n :: g) live (q + 1) := by
  obtain ⟨r, hr, hreach⟩ := hq
  rw [List.mem_dedup, List.mem_append] at hr
  rcases hr with hr | hr
  · exact ⟨0, h0, reach_cons_zero_succ.mpr ⟨r, hr, hreach⟩⟩
  · exact ⟨r + 1, (mem_older_iff live r).mp hr, reach_cons_succ.mpr hreach⟩

private theorem reachFrom_cons_of_dedup_older {n : Node} {g : Graph} {live : List Nat}
    {q : Nat} (hq : ReachFrom g (older live).dedup q) :
    ReachFrom (n :: g) live (q + 1) := by
  obtain ⟨r, hr, hreach⟩ := hq
  rw [List.mem_dedup, mem_older_iff] at hr
  exact ⟨r + 1, hr, reach_cons_succ.mpr hreach⟩

/-- White-box DAG context propagation: if every reachable consumer node in a shared prefix `ctx`
preserves `obs`, and every reachable base offset in `g₁` vs `g₂` satisfies `RelUnder P obs`,
then `ctx ++ g₁` and `ctx ++ g₂` agree under `obs` at every offset in `live`. -/
theorem read_tables_append_obs_congr {P : DB → Prop} {obs : Observation}
    (ctx g₁ g₂ : Graph) (live : List Nat)
    (hctx : ∀ q, q < ctx.length → ReachFrom (ctx ++ g₁) live q →
      ∀ n, ctx[q]? = some n → n.preservesObs obs = true)
    (hbase : ∀ j, ReachFrom (ctx ++ g₁) live (j + ctx.length) →
      RelUnder P obs (fun db => read (tables db g₁) j) (fun db => read (tables db g₂) j)) :
    ∀ p ∈ live,
      RelUnder P obs (fun db => read (tables db (ctx ++ g₁)) p)
                     (fun db => read (tables db (ctx ++ g₂)) p) := by
  induction ctx generalizing live with
  | nil =>
    intro p hp db hdb
    exact hbase p ⟨p, hp, .refl p⟩ db hdb
  | cons n ctx ih =>
    intro p hp db hdb
    by_cases h0 : 0 ∈ live
    · have htail_ctx : ∀ q, q < ctx.length →
          ReachFrom (ctx ++ g₁) (n.refs ++ older live).dedup q →
          ∀ m, ctx[q]? = some m → m.preservesObs obs = true := by
        intro q hq hreach m hm
        exact hctx (q + 1) (by simp; omega)
          (reachFrom_cons_of_dedup_append h0 hreach) m (by simpa using hm)
      have htail_base : ∀ j, ReachFrom (ctx ++ g₁) (n.refs ++ older live).dedup (j + ctx.length) →
          RelUnder P obs (fun db => read (tables db g₁) j) (fun db => read (tables db g₂) j) := by
        intro j hreach
        have hstep : ReachFrom (n :: (ctx ++ g₁)) live (j + (n :: ctx).length) := by
          simpa [List.length_cons, Nat.add_assoc] using reachFrom_cons_of_dedup_append h0 hreach
        exact hbase j hstep
      cases p with
      | zero =>
        have hpres : n.preservesObs obs = true :=
          hctx 0 (by simp) ⟨0, h0, .refl 0⟩ n rfl
        change obs.Rel (n.exec db (read (tables db (ctx ++ g₁))))
                       (n.exec db (read (tables db (ctx ++ g₂))))
        apply Node.exec_obs_congr db obs n hpres
        intro j hj
        exact ih (n.refs ++ older live).dedup htail_ctx htail_base j (by simp [hj]) db hdb
      | succ p =>
        have hp' : p ∈ (n.refs ++ older live).dedup := by
          rw [List.mem_dedup, List.mem_append]
          exact .inr ((mem_older_iff live p).mpr hp)
        exact ih (n.refs ++ older live).dedup htail_ctx htail_base p hp' db hdb
    · cases p with
      | zero => exact absurd hp h0
      | succ p =>
        have htail_ctx : ∀ q, q < ctx.length →
            ReachFrom (ctx ++ g₁) (older live).dedup q →
            ∀ m, ctx[q]? = some m → m.preservesObs obs = true := by
          intro q hq hreach m hm
          exact hctx (q + 1) (by simp; omega)
            (reachFrom_cons_of_dedup_older hreach) m (by simpa using hm)
        have htail_base : ∀ j, ReachFrom (ctx ++ g₁) (older live).dedup (j + ctx.length) →
            RelUnder P obs (fun db => read (tables db g₁) j) (fun db => read (tables db g₂) j) := by
          intro j hreach
          have hstep : ReachFrom (n :: (ctx ++ g₁)) live (j + (n :: ctx).length) := by
            simpa [List.length_cons, Nat.add_assoc] using reachFrom_cons_of_dedup_older hreach
          exact hbase j hstep
        have hp' : p ∈ (older live).dedup := by
          rw [List.mem_dedup]
          exact (mem_older_iff live p).mpr hp
        exact ih (older live).dedup htail_ctx htail_base p hp' db hdb

/-- Reachability-scoped DAG context propagation for ordered multi-root plans:
dead incompatible consumers in `ctx` do not block propagation. -/
theorem Refines.propagate_ctx_reachable {P : DB → Prop} {obs : Observation}
    (ctx g₁ g₂ : Graph) (roots : List Nat)
    (hctx : ∀ q, q < ctx.length → ReachFrom (ctx ++ g₁) roots q →
      ∀ n, ctx[q]? = some n → n.preservesObs obs = true)
    (hbase : ∀ j, ReachFrom (ctx ++ g₁) roots (j + ctx.length) →
      RelUnder P obs (fun db => read (tables db g₁) j) (fun db => read (tables db g₂) j)) :
    Refines P obs ⟨ctx ++ g₁, roots⟩ ⟨ctx ++ g₂, roots⟩ := by
  refine Refines.of_roots_rel (a := ⟨ctx ++ g₁, roots⟩) (b := ⟨ctx ++ g₂, roots⟩) rfl ?_
  intro k ha _
  exact read_tables_append_obs_congr ctx g₁ g₂ roots hctx hbase roots[k] (List.getElem_mem ha)

/-- Uniform DAG context propagation: if every node in `ctx` preserves `obs` and all base offsets
of `g₁` vs `g₂` satisfy `RelUnder P obs`, then `⟨ctx ++ g₁, roots⟩` refines `⟨ctx ++ g₂, roots⟩`. -/
theorem Refines.propagate_ctx {P : DB → Prop} {obs : Observation}
    (ctx g₁ g₂ : Graph) (roots : List Nat)
    (hctx : ctx.all (Node.preservesObs obs) = true)
    (hbase : ∀ j, RelUnder P obs (fun db => read (tables db g₁) j)
                                 (fun db => read (tables db g₂) j)) :
    Refines P obs ⟨ctx ++ g₁, roots⟩ ⟨ctx ++ g₂, roots⟩ := by
  apply Refines.propagate_ctx_reachable ctx g₁ g₂ roots
  · intro q _ _ n hget
    exact List.all_eq_true.mp hctx n (List.mem_of_getElem? hget)
  · intro j _
    exact hbase j

theorem Refines.propagate_exact {P : DB → Prop} (ctx g₁ g₂ : Graph) (roots : List Nat)
    (hbase : ∀ j, RelUnder P .exact (fun db => read (tables db g₁) j)
                                    (fun db => read (tables db g₂) j)) :
    Refines P .exact ⟨ctx ++ g₁, roots⟩ ⟨ctx ++ g₂, roots⟩ :=
  Refines.propagate_ctx ctx g₁ g₂ roots (List.all_eq_true.mpr fun _ _ => rfl) hbase

theorem Refines.propagate_bag {P : DB → Prop} (ctx g₁ g₂ : Graph) (roots : List Nat)
    (hctx : ctx.all Node.preservesBag = true)
    (hbase : ∀ j, RelUnder P .bag (fun db => read (tables db g₁) j)
                                  (fun db => read (tables db g₂) j)) :
    Refines P .bag ⟨ctx ++ g₁, roots⟩ ⟨ctx ++ g₂, roots⟩ :=
  Refines.propagate_ctx ctx g₁ g₂ roots hctx hbase

theorem Refines.propagate_set {P : DB → Prop} (ctx g₁ g₂ : Graph) (roots : List Nat)
    (hctx : ctx.all Node.preservesSet = true)
    (hbase : ∀ j, RelUnder P .set (fun db => read (tables db g₁) j)
                                  (fun db => read (tables db g₂) j)) :
    Refines P .set ⟨ctx ++ g₁, roots⟩ ⟨ctx ++ g₂, roots⟩ :=
  Refines.propagate_ctx ctx g₁ g₂ roots hctx hbase

/-! ## Single-Node and Subplan Local Replacement Combinators -/

/-- Replace a single node `n` with `n'` at the boundary of a shared prefix `ctx` and suffix `g`
when every reachable consumer in `ctx` preserves `obs`. -/
theorem Refines.local_replace_obs {P : DB → Prop} {obs : Observation}
    (ctx : Graph) (n n' : Node) (g : Graph) (roots : List Nat)
    (hctx : ∀ q, q < ctx.length → ReachFrom (ctx ++ (n :: g)) roots q →
      ∀ m, ctx[q]? = some m → m.preservesObs obs = true)
    (hnode : RelUnder P obs
      (fun db => n.exec db (read (tables db g)))
      (fun db => n'.exec db (read (tables db g)))) :
    Refines P obs ⟨ctx ++ (n :: g), roots⟩ ⟨ctx ++ (n' :: g), roots⟩ := by
  apply Refines.propagate_ctx_reachable ctx (n :: g) (n' :: g) roots hctx
  intro j _
  cases j with
  | zero => exact hnode
  | succ k =>
    intro db _
    exact obs.rel_equivalence.refl (read (tables db g) k)

theorem Refines.local_replace_exact {P : DB → Prop}
    (ctx : Graph) (n n' : Node) (g : Graph) (roots : List Nat)
    (hnode : RelUnder P .exact
      (fun db => n.exec db (read (tables db g)))
      (fun db => n'.exec db (read (tables db g)))) :
    Refines P .exact ⟨ctx ++ (n :: g), roots⟩ ⟨ctx ++ (n' :: g), roots⟩ :=
  Refines.local_replace_obs ctx n n' g roots (fun _ _ _ _ _ => rfl) hnode

theorem Refines.local_replace_bag {P : DB → Prop}
    (ctx : Graph) (n n' : Node) (g : Graph) (roots : List Nat)
    (hctx : ∀ q, q < ctx.length → ReachFrom (ctx ++ (n :: g)) roots q →
      ∀ m, ctx[q]? = some m → m.preservesBag = true)
    (hnode : RelUnder P .bag
      (fun db => n.exec db (read (tables db g)))
      (fun db => n'.exec db (read (tables db g)))) :
    Refines P .bag ⟨ctx ++ (n :: g), roots⟩ ⟨ctx ++ (n' :: g), roots⟩ :=
  Refines.local_replace_obs ctx n n' g roots hctx hnode

theorem Refines.local_replace_set {P : DB → Prop}
    (ctx : Graph) (n n' : Node) (g : Graph) (roots : List Nat)
    (hctx : ∀ q, q < ctx.length → ReachFrom (ctx ++ (n :: g)) roots q →
      ∀ m, ctx[q]? = some m → m.preservesSet = true)
    (hnode : RelUnder P .set
      (fun db => n.exec db (read (tables db g)))
      (fun db => n'.exec db (read (tables db g)))) :
    Refines P .set ⟨ctx ++ (n :: g), roots⟩ ⟨ctx ++ (n' :: g), roots⟩ :=
  Refines.local_replace_obs ctx n n' g roots hctx hnode

private theorem read_tables_append_ge (db : DB) (xs ys : Graph) {j : Nat} (hj : xs.length ≤ j) :
    read (tables db (xs ++ ys)) j = read (tables db ys) (j - xs.length) := by
  induction xs generalizing j with
  | nil => simp
  | cons _ xs ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      simp only [List.length_cons] at hj
      simpa [tables_cons, read_cons, Nat.succ_sub_succ] using ih (by omega)

/-- Replace an equal-length subplan `sub₁` with `sub₂` between a shared consumer prefix `ctx`
and shared producer suffix `tail`. Only offsets in `sub₁` need to be compared under `obs`. -/
theorem Refines.replace_subplan_obs {P : DB → Prop} {obs : Observation}
    (ctx sub₁ sub₂ tail : Graph) (roots : List Nat)
    (hlen : sub₁.length = sub₂.length)
    (hctx : ∀ q, q < ctx.length → ReachFrom (ctx ++ (sub₁ ++ tail)) roots q →
      ∀ m, ctx[q]? = some m → m.preservesObs obs = true)
    (hsub : ∀ j, j < sub₁.length → ReachFrom (ctx ++ (sub₁ ++ tail)) roots (j + ctx.length) →
      RelUnder P obs
        (fun db => read (tables db (sub₁ ++ tail)) j)
        (fun db => read (tables db (sub₂ ++ tail)) j)) :
    Refines P obs ⟨ctx ++ (sub₁ ++ tail), roots⟩ ⟨ctx ++ (sub₂ ++ tail), roots⟩ := by
  apply Refines.propagate_ctx_reachable ctx (sub₁ ++ tail) (sub₂ ++ tail) roots hctx
  intro j hreach
  by_cases hj : j < sub₁.length
  · exact hsub j hj hreach
  · have hge₁ : sub₁.length ≤ j := Nat.le_of_not_lt hj
    have hge₂ : sub₂.length ≤ j := hlen ▸ hge₁
    intro db _
    dsimp only
    rw [read_tables_append_ge db sub₁ tail hge₁, read_tables_append_ge db sub₂ tail hge₂, hlen]
    exact obs.rel_equivalence.refl _

/-! ## Executable Reachability-Scoped Context Observation Guard -/

/-- Executable check that every consumer node in `ctx` reachable from `live` preserves `obs`.
Dead/unreachable consumers in `ctx` are ignored, while any reachable incompatible consumer
causes this guard to return `false` (fail closed). -/
def ctxPreservesObs (obs : Observation) : Graph → List Nat → Bool
  | [], _ => true
  | n :: ctx, live =>
    if 0 ∈ live then
      n.preservesObs obs && ctxPreservesObs obs ctx (n.refs ++ older live).dedup
    else
      ctxPreservesObs obs ctx (older live).dedup

theorem read_tables_append_obs_congr_checked {P : DB → Prop} {obs : Observation}
    (ctx g₁ g₂ : Graph) (live : List Nat)
    (hguard : ctxPreservesObs obs ctx live = true)
    (hbase : ∀ j, RelUnder P obs (fun db => read (tables db g₁) j)
                                 (fun db => read (tables db g₂) j)) :
    ∀ p ∈ live,
      RelUnder P obs (fun db => read (tables db (ctx ++ g₁)) p)
                     (fun db => read (tables db (ctx ++ g₂)) p) := by
  induction ctx generalizing live with
  | nil =>
    intro p _ db hdb
    exact hbase p db hdb
  | cons n ctx ih =>
    intro p hp db hdb
    simp only [ctxPreservesObs] at hguard
    by_cases h0 : 0 ∈ live
    · rw [if_pos h0, Bool.and_eq_true] at hguard
      cases p with
      | zero =>
        change obs.Rel (n.exec db (read (tables db (ctx ++ g₁))))
                       (n.exec db (read (tables db (ctx ++ g₂))))
        apply Node.exec_obs_congr db obs n hguard.1
        intro j hj
        exact ih (n.refs ++ older live).dedup hguard.2 j (by simp [hj]) db hdb
      | succ p =>
        have hp' : p ∈ (n.refs ++ older live).dedup := by
          rw [List.mem_dedup, List.mem_append]
          exact .inr ((mem_older_iff live p).mpr hp)
        exact ih (n.refs ++ older live).dedup hguard.2 p hp' db hdb
    · rw [if_neg h0] at hguard
      cases p with
      | zero => exact absurd hp h0
      | succ p =>
        have hp' : p ∈ (older live).dedup := by
          rw [List.mem_dedup]
          exact (mem_older_iff live p).mpr hp
        exact ih (older live).dedup hguard p hp' db hdb

/-- Checked local node replacement: if `ctxPreservesObs obs ctx roots = true` and `n`/`n'` agree
under `obs`, then replacing `n` with `n'` refines all ordered roots under `obs`. -/
theorem Refines.local_replace_obs_checked {P : DB → Prop} {obs : Observation}
    (ctx : Graph) (n n' : Node) (g : Graph) (roots : List Nat)
    (hguard : ctxPreservesObs obs ctx roots = true)
    (hnode : RelUnder P obs
      (fun db => n.exec db (read (tables db g)))
      (fun db => n'.exec db (read (tables db g)))) :
    Refines P obs ⟨ctx ++ (n :: g), roots⟩ ⟨ctx ++ (n' :: g), roots⟩ := by
  refine Refines.of_roots_rel (a := ⟨ctx ++ (n :: g), roots⟩) (b := ⟨ctx ++ (n' :: g), roots⟩) rfl ?_
  intro k ha _
  apply read_tables_append_obs_congr_checked ctx (n :: g) (n' :: g) roots hguard
  · intro j
    cases j with
    | zero => exact hnode
    | succ m =>
      intro db _
      exact obs.rel_equivalence.refl (read (tables db g) m)
  · exact List.getElem_mem ha

/-! ## Unified Single-Traversal Observation-Aware Local Rewrite -/

/-- Single-traversal local rewrite parameterized by observation level `obs`.
Reuses one bottom-up graph walk for exact value rewrites (`Local`), scalar exact +
predicate-acceptance rewrites (`Scalar.localRule`), and consumer-specific observations
(`.bag`, `.set`, `.orderModuloTies`). -/
structure ObservedLocal (obs : Observation) where
  apply : Graph → Node → Node
  sound : ∀ db g n, obs.Rel ((apply g n).exec db (read (tables db g)))
    (n.exec db (read (tables db g)))

namespace ObservedLocal

def visit {obs : Observation} (r : ObservedLocal obs) : Graph → Graph
  | [] => []
  | n :: g =>
    let out := r.visit g
    r.apply out n :: out

def ofLocal (r : Local) : ObservedLocal .exact where
  apply := r.apply
  sound := r.sound

def ofScalar (f : Scalar) : ObservedLocal .exact :=
  ofLocal f.localRule

theorem visit_ofLocal (r : Local) (g : Graph) :
    (ofLocal r).visit g = r.visit g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    rw [visit, Local.visit, ih]
    rfl

theorem visit_obs_congr {obs : Observation} (r : ObservedLocal obs) (g : Graph)
    (hpres : ∀ n ∈ g, n.preservesObs obs = true) (db : DB) (i : Nat) :
    obs.Rel (read (tables db (r.visit g)) i) (read (tables db g) i) := by
  induction g generalizing i with
  | nil => exact obs.rel_equivalence.refl _
  | cons n g ih =>
    have hn : n.preservesObs obs = true := hpres n List.mem_cons_self
    have hg : ∀ m ∈ g, m.preservesObs obs = true := fun m hm => hpres m (List.mem_cons_of_mem n hm)
    cases i with
    | zero =>
      simp only [visit, tables_cons, read_cons]
      have h1 := r.sound db (r.visit g) n
      have h2 := Node.exec_obs_congr db obs n hn
        (read (tables db (r.visit g))) (read (tables db g)) (fun j _ => ih hg j)
      exact obs.rel_equivalence.trans h1 h2
    | succ k =>
      simp only [visit, tables_cons, read_cons]
      exact ih hg k

theorem refines {obs : Observation} (r : ObservedLocal obs) (m : MultiRoot)
    (hpres : ∀ n ∈ m.graph, n.preservesObs obs = true) :
    Refines (fun _ => True) obs ⟨r.visit m.graph, m.roots⟩ m := by
  refine Refines.of_roots_rel rfl ?_
  intro k ha _ db _
  exact r.visit_obs_congr m.graph hpres db m.roots[k]

theorem equivalent_of_exact (r : ObservedLocal .exact) (m : MultiRoot) :
    MultiRoot.Equivalent ⟨r.visit m.graph, m.roots⟩ m :=
  Refines.exact_iff.mp (r.refines m (fun _ _ => rfl))

end ObservedLocal

end SummonDB.DAG
