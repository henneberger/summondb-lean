/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Analysis/Saturation.lean. -/
/-! Finite forward chaining. Every productive rule application permanently
discharges that rule. The pending-rule count exists only in the proof. -/
namespace SummonDB.Portfolio.Algebra.Analysis.Saturation

variable {K R : Type} (fire : List K → R → List K)

def loop (rules : List R) : Nat → List K → List K
  | 0, xs => xs
  | n+1, xs =>
    let ys := rules.foldl fire xs
    if ys.length == xs.length then xs else loop rules n ys

structure Progress (done : List K → R → Bool) : Prop where
  grow : ∀ (xs : List K) r, xs.Sublist (fire xs r)
  mono : ∀ {xs ys : List K}, xs ⊆ ys → ∀ r, done xs r = true → done ys r = true
  change : ∀ xs r, fire xs r ≠ xs → done xs r = false ∧ done (fire xs r) r = true

variable {fire} {done : List K → R → Bool}

private theorem sweep (p : Progress fire done) (rules : List R) (xs : List K) :
    let ys := rules.foldl fire xs
    xs.Sublist ys ∧
    ((ys = xs ∧ ∀ r ∈ rules, fire xs r = xs) ∨
      ∃ r ∈ rules, done xs r = false ∧ done ys r = true) := by
  induction rules generalizing xs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨sub,h⟩ := ih (fire xs r)
    refine ⟨(p.grow xs r).trans sub, ?_⟩
    by_cases e : fire xs r = xs
    · rw [List.foldl_cons,e]
      rw [e] at h
      rcases h with ⟨he,hf⟩ | ⟨s,hs,hx,hy⟩
      · exact .inl ⟨he,by simp only [List.forall_mem_cons]; exact ⟨e,hf⟩⟩
      · exact .inr ⟨s,by simp [hs],hx,hy⟩
    · have hc := p.change xs r e
      exact .inr ⟨r,by simp,hc.1,p.mono sub.subset r hc.2⟩

private def pending (done : List K → R → Bool) (rules : List R) (xs : List K) :=
  rules.filter fun r => !done xs r

private theorem fewer (p : Progress fire done) (rules : List R) {xs ys : List K}
    (sub : xs ⊆ ys) (r : R) (hr : r ∈ rules) (hx : done xs r = false)
    (hy : done ys r = true) :
    (pending done rules ys).length < (pending done rules xs).length := by
  have incl : (pending done rules ys).Sublist (pending done rules xs) := by
    unfold pending
    clear hr
    induction rules with
    | nil => simp
    | cons a as ih =>
      cases ha : done xs a with
      | true => simpa [ha,p.mono sub a ha] using ih
      | false =>
        cases hb : done ys a with
        | false => simpa [ha,hb] using ih.cons₂ a
        | true => simpa [ha,hb] using ih.cons a
  have ne : pending done rules ys ≠ pending done rules xs := by
    intro e
    have h : r ∈ pending done rules xs := by simp [pending,hr,hx]
    rw [← e] at h
    simp [pending,hy] at h
  exact Nat.lt_of_le_of_ne incl.length_le (fun h => ne (incl.eq_of_length h))

theorem saturated (p : Progress fire done) (rules : List R) (seed : List K) :
    let out := loop fire rules rules.length seed
    seed ⊆ out ∧ ∀ r ∈ rules, fire out r = out := by
  suffices ∀ n xs, (pending done rules xs).length ≤ n →
      xs ⊆ loop fire rules n xs ∧
      ∀ r ∈ rules, fire (loop fire rules n xs) r = loop fire rules n xs from
    this _ seed (List.length_filter_le _ _)
  intro n
  induction n with
  | zero =>
    intro xs bound
    refine ⟨List.Subset.refl _,fun r hr => ?_⟩
    change fire xs r = xs
    by_cases e : fire xs r = xs
    · exact e
    have hx := (p.change xs r e).1
    have h : r ∈ pending done rules xs := by simp [pending,hr,hx]
    simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)] at h
  | succ n ih =>
    intro xs bound
    obtain ⟨sub,h⟩ := sweep p rules xs
    rw [loop]
    split
    · rename_i he
      have e := sub.eq_of_length (beq_iff_eq.mp he).symm
      refine ⟨List.Subset.refl _, ?_⟩
      rcases h with ⟨_,hf⟩ | ⟨r,_,hx,hy⟩
      · exact hf
      · rw [← e,hx] at hy
        contradiction
    · rename_i he
      rcases h with ⟨e,_⟩ | ⟨r,hr,hx,hy⟩
      · simp [e] at he
      · have lt := fewer p rules sub.subset r hr hx hy
        obtain ⟨hsub,hf⟩ := ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt bound))
        exact ⟨List.Subset.trans sub.subset hsub,hf⟩

end SummonDB.Portfolio.Algebra.Analysis.Saturation
