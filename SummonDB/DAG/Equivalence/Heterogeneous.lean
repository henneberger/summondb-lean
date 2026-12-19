import SummonDB.DAG.Equivalence.Outputs

namespace SummonDB.DAG
/-! ## 2. Per-Output Heterogeneous Refinement (`RefinesOutputs`) -/

/-- Heterogeneous per-output semantic refinement where each output position `k` carries its own
required observation level `obs[k]`. -/
def RefinesOutputs (P : DB → Prop) (obs : List Observation) (a b : MultiRoot) : Prop :=
  a.roots.length = obs.length ∧ b.roots.length = obs.length ∧
    ∀ k (hk : k < obs.length), RelUnder P obs[k] (a.output k) (b.output k)

namespace RefinesOutputs

theorem refl (P : DB → Prop) (obs : List Observation) (a : MultiRoot)
    (hlen : a.roots.length = obs.length) :
    RefinesOutputs P obs a a :=
  ⟨hlen, hlen, fun k _ => RelUnder.refl P obs[k] (a.output k)⟩

theorem symm {P : DB → Prop} {obs : List Observation} {a b : MultiRoot}
    (h : RefinesOutputs P obs a b) : RefinesOutputs P obs b a :=
  ⟨h.2.1, h.1, fun k hk => RelUnder.symm (h.2.2 k hk)⟩

theorem trans {P : DB → Prop} {obs : List Observation} {a b c : MultiRoot}
    (h₁ : RefinesOutputs P obs a b) (h₂ : RefinesOutputs P obs b c) :
    RefinesOutputs P obs a c :=
  ⟨h₁.1, h₂.2.1, fun k hk => RelUnder.trans (h₁.2.2 k hk) (h₂.2.2 k hk)⟩

theorem output_rel {P : DB → Prop} {obs : List Observation} {a b : MultiRoot}
    (h : RefinesOutputs P obs a b) {k : Nat} (hk : k < obs.length) :
    RelUnder P obs[k] (a.output k) (b.output k) :=
  h.2.2 k hk

theorem of_equivalent {P : DB → Prop} {obs : List Observation} {a b : MultiRoot}
    (hlen : a.roots.length = obs.length) (h : MultiRoot.Equivalent a b) :
    RefinesOutputs P obs a b := by
  have hlen_ab : a.roots.length = b.roots.length := by
    have heq := congrArg List.length (h (fun _ => []))
    simpa [MultiRoot.eval_length] using heq
  refine ⟨hlen, hlen_ab.symm.trans hlen, fun k hk db _ => ?_⟩
  have hout : a.output k db = b.output k db := by
    unfold MultiRoot.output
    rw [h db]
  exact Observation.exact_refines obs[k] _ _ hout

theorem weaken_obs {P : DB → Prop} {strong weak : List Observation} {a b : MultiRoot}
    (href : List.Forall₂ Observation.Refines strong weak)
    (h : RefinesOutputs P strong a b) :
    RefinesOutputs P weak a b := by
  have hlen_sw : strong.length = weak.length := List.Forall₂.length_eq href
  refine ⟨h.1.trans hlen_sw, h.2.1.trans hlen_sw, fun k hk => ?_⟩
  have hks : k < strong.length := hlen_sw ▸ hk
  have hstep : strong[k].Refines weak[k] := (List.forall₂_iff_get.mp href).2 k hks hk
  exact RelUnder.weaken_obs hstep (h.2.2 k hks)

theorem weaken_assumption {P Q : DB → Prop} {obs : List Observation} {a b : MultiRoot}
    (himp : ∀ db, Q db → P db) (h : RefinesOutputs P obs a b) :
    RefinesOutputs Q obs a b :=
  ⟨h.1, h.2.1, fun k hk => RelUnder.weaken_assumption himp (h.2.2 k hk)⟩

theorem of_refines {P : DB → Prop} {obs : Observation} {a b : MultiRoot}
    (h : Refines P obs a b) :
    RefinesOutputs P (List.replicate a.roots.length obs) a b := by
  refine ⟨by simp, by simp [h.1], fun k hk => ?_⟩
  have hk' : k < a.roots.length := by simpa using hk
  simpa using h.2 k hk'

theorem iff_refines_replicate {P : DB → Prop} {obs : Observation} {a b : MultiRoot} :
    RefinesOutputs P (List.replicate a.roots.length obs) a b ↔ Refines P obs a b := by
  constructor
  · intro ⟨_, hlenb, hout⟩
    have hlen : a.roots.length = b.roots.length := by simpa using hlenb.symm
    refine ⟨hlen, fun k hk => ?_⟩
    have hk' : k < (List.replicate a.roots.length obs).length := by simpa using hk
    simpa using hout k hk'
  · exact of_refines

theorem to_refines {P : DB → Prop} {obs : List Observation} {target : Observation} {a b : MultiRoot}
    (hall : ∀ o ∈ obs, o.Refines target) (h : RefinesOutputs P obs a b) :
    Refines P target a b := by
  refine ⟨h.1.trans h.2.1.symm, fun k hk => ?_⟩
  have hko : k < obs.length := h.1 ▸ hk
  exact RelUnder.weaken_obs (hall obs[k] (List.getElem_mem hko)) (h.2.2 k hko)

theorem addRoot {P : DB → Prop} {obs : List Observation} {o : Observation}
    {a b : MultiRoot} {r₁ r₂ : Nat}
    (h : RefinesOutputs P obs a b)
    (hr : RelUnder P o (fun db => read (tables db a.graph) r₁)
                       (fun db => read (tables db b.graph) r₂)) :
    RefinesOutputs P (obs ++ [o]) (a.addRoot r₁) (b.addRoot r₂) := by
  refine ⟨by simp [MultiRoot.addRoot, h.1], by simp [MultiRoot.addRoot, h.2.1], fun k hk db hp => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < obs.length
  · have hlta : k < a.roots.length := h.1.symm ▸ hlt
    have hltb : k < b.roots.length := h.2.1.symm ▸ hlt
    rw [List.getElem_append_left hlt, a.output_addRoot_lt r₁ hlta db, b.output_addRoot_lt r₂ hltb db]
    exact h.2.2 k hlt db hp
  · have heq : k = obs.length := by omega
    subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    rw [← h.1, a.output_addRoot_last r₁ db, h.1, ← h.2.1, b.output_addRoot_last r₂ db]
    exact hr db hp

end RefinesOutputs

end SummonDB.DAG
