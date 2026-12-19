import SummonDB.DAG.Equivalence.Consumers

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


end SummonDB.DAG
