import SummonDB.Portfolio.Algebra.Decomposition

namespace SummonDB.Portfolio.Algebra
variable {V : Type} [BEq V] [LawfulBEq V]

private theorem component_edge {edges : List (List V)} {e : List V} {a b root : V}
    (he : e ∈ edges) (ha : a ∈ e) (hb : b ∈ e) (h : a ∈ component edges root) :
    b ∈ component edges root := by
  rw [component_iff] at h ⊢
  intro p initial step
  cases e with
  | nil => simp at ha
  | cons v vs =>
    have all (x : V) (hx : x ∈ v :: vs) : p v ↔ p x := by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact step (v,x) (List.mem_flatMap.mpr ⟨v :: vs,he,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
    exact (all b hb).mp ((all a ha).mpr (h p initial step))

omit [LawfulBEq V] in
private theorem from_component (vertices : List V) (edges : List (List V))
    (part : List V) (hp : part ∈ components vertices edges) :
    ∃ root, part = vertices.filter (component edges root).contains := by
  let next := fun (acc : List (List V)) (v : V) =>
    if acc.any (·.contains v) then acc else acc ++ [vertices.filter (component edges v).contains]
  have aux (xs : List V) (acc : List (List V)) (h : part ∈ xs.foldl next acc) :
      part ∈ acc ∨ ∃ root, part = vertices.filter (component edges root).contains := by
    induction xs generalizing acc with
    | nil => exact .inl h
    | cons x xs ih =>
      rcases ih _ h with h | h
      · unfold next at h
        split at h
        · exact .inl h
        rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr ⟨x,List.mem_singleton.mp h⟩
      · exact .inr h
  exact (aux vertices [] hp).resolve_left (by simp)

/-- Every remaining endpoint of a predicate touching a component belongs
to that component. Callers supply all referenced aliases as vertices and
the dependencies of each predicate as one hyperedge. -/
theorem residual_closed {vertices bound e part : List V} {edges : List (List V)} {a b : V}
    (hp : part ∈ residualComponents vertices edges bound)
    (he : e ∈ edges) (ha : a ∈ e) (hb : b ∈ e) (ha' : a ∈ part)
    (hv : b ∈ vertices) (free : b ∉ bound) : b ∈ part := by
  let keep := fun (v : V) => !bound.contains v
  obtain ⟨root,rfl⟩ := from_component (vertices.filter keep) (edges.map (List.filter keep)) part hp
  simp only [List.mem_filter,List.contains_iff] at ha' ⊢
  have kb : keep b = true := by simp [keep,free]
  exact ⟨⟨hv,kb⟩,component_edge (List.mem_map.mpr ⟨e,he,rfl⟩)
    (List.mem_filter.mpr ⟨ha,ha'.1.2⟩) (List.mem_filter.mpr ⟨hb,kb⟩) ha'.2⟩

end SummonDB.Portfolio.Algebra
