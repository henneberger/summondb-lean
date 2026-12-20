import SummonDB.Rewrite.Schema
import SummonDB.Rewrite.Composition

namespace SummonDB.DAG

/-! ## Generic `Local` and `MultiRoot` Schema-Preservation Proofs -/

theorem Local.visit_length (r : Local) (g : Graph) :
    (r.visit g).length = g.length := by
  induction g with
  | nil => rfl
  | cons n g ih => simp [Local.visit, ih]

theorem Local.visit_tabulate (r : Local) (sources : Schemas)
    (hs : ∀ g n,
      (r.apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
        n.schema sources (read (tabulate (Node.schema sources) g)))
    (g : Graph) :
    tabulate (Node.schema sources) (r.visit g) = tabulate (Node.schema sources) g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    rw [Local.visit, tabulate, hs, ih, tabulate]

theorem Local.visit_valid (r : Local)
    (hr : ∀ g n, n.refs.all (· < g.length) = true →
      (r.apply g n).refs.all (· < g.length) = true)
    (g : Graph) (hv : valid g = true) :
    valid (r.visit g) = true := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true] at hv
    simp only [Local.visit, valid, Bool.and_eq_true, Local.visit_length]
    refine ⟨?_, ih hv.2⟩
    simpa only [Local.visit_length] using hr (r.visit g) n (by simpa [Local.visit_length] using hv.1)

theorem MultiRoot.validate_iff (sources : Schemas) (m : MultiRoot) (ss : List Schema) :
    m.validate sources = some ss ↔
      DAG.valid m.graph = true ∧
      (tabulate (Node.schema sources) m.graph).all Option.isSome = true ∧
      m.roots.mapM (read (tabulate (Node.schema sources) m.graph)) = some ss := by
  unfold MultiRoot.validate checkedSchemas
  cases hv : DAG.valid m.graph <;>
    cases hs : (tabulate (Node.schema sources) m.graph).all Option.isSome <;>
    simp [hv, hs, guard, failure, -List.all_eq_true]

private theorem mapM_option_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp only [hx, hxs, Option.some_bind, pure, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [ih hxs]

theorem MultiRoot.validate_length {sources : Schemas} {m : MultiRoot} {ss : List Schema}
    (h : m.validate sources = some ss) : ss.length = m.roots.length :=
  mapM_option_length ((MultiRoot.validate_iff sources m ss).mp h).2.2

theorem Local.toPass_validate (r : Local) (name : String) (sources : Schemas)
    (hs : ∀ g n,
      (r.apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
        n.schema sources (read (tabulate (Node.schema sources) g)))
    (hr : ∀ g n, n.refs.all (· < g.length) = true →
      (r.apply g n).refs.all (· < g.length) = true)
    (g : Graph) (s : Schema) (h : validate sources g = some s) :
    validate sources ((r.toPass name).apply g) = some s := by
  obtain ⟨hv, hall, hread⟩ := (validate_iff sources g s).mp h
  apply (validate_iff sources ((r.toPass name).apply g) s).mpr
  have happly : (r.toPass name).apply g = r.visit g := rfl
  rw [happly]
  refine ⟨r.visit_valid hr g hv, ?_, ?_⟩
  · rw [r.visit_tabulate sources hs g]
    exact hall
  · rw [r.visit_tabulate sources hs g]
    exact hread

theorem Local.toPass_multiRoot_validate (r : Local) (name : String) (sources : Schemas)
    (hs : ∀ g n,
      (r.apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
        n.schema sources (read (tabulate (Node.schema sources) g)))
    (hr : ∀ g n, n.refs.all (· < g.length) = true →
      (r.apply g n).refs.all (· < g.length) = true)
    (m : MultiRoot) (ss : List Schema) (h : m.validate sources = some ss) :
    ((r.toPass name).run m).validate sources = some ss := by
  obtain ⟨hv, hall, hmap⟩ := (MultiRoot.validate_iff sources m ss).mp h
  apply (MultiRoot.validate_iff sources ((r.toPass name).run m) ss).mpr
  refine ⟨r.visit_valid hr m.graph hv, ?_, ?_⟩
  · simpa [Local.toPass, r.visit_tabulate sources hs m.graph] using hall
  · simpa [Local.toPass, r.visit_tabulate sources hs m.graph] using hmap

private theorem mapM_option_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x List.mem_cons_self]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem MultiRoot.trim_validate (sources : Schemas) (m : MultiRoot) (ss : List Schema)
    (h : m.validate sources = some ss) :
    m.trim.validate sources = some ss := by
  unfold MultiRoot.trim
  cases hroots : m.roots with
  | nil => simpa [hroots] using h
  | cons i rs =>
    cases rs with
    | nil =>
      obtain ⟨hv, hall, hmap⟩ := (MultiRoot.validate_iff sources m ss).mp h
      apply (MultiRoot.validate_iff sources (.single m.first) ss).mpr
      have hfirst : m.first = m.graph.drop i := by simp [MultiRoot.first, hroots]
      simp only [MultiRoot.single, hfirst, tabulate_drop]
      refine ⟨valid_drop m.graph i hv, all_drop Option.isSome _ i hall, ?_⟩
      simpa only [hroots, List.mapM_cons, List.mapM_nil, read_drop_tabulate] using hmap
    | cons j rs' => simpa [hroots] using h

theorem MultiRoot.prune_validate (sources : Schemas) (m : MultiRoot) (ss : List Schema)
    (h : m.validate sources = some ss) :
    m.prune.validate sources = some ss := by
  obtain ⟨hv, hall, hmap⟩ := (MultiRoot.validate_iff sources m ss).mp h
  obtain ⟨hp_all, hp_read⟩ := prune_schema_local sources m.graph m.roots hall
  apply (MultiRoot.validate_iff sources m.prune ss).mpr
  refine ⟨DAG.prune_valid m.graph m.roots hv, hp_all, ?_⟩
  simp only [MultiRoot.prune]
  rw [mapM_option_congr m.roots _ _ hp_read]
  exact hmap

theorem multiRoot_step_validate (r : Pass) (sources : Schemas) (m : MultiRoot) (ss : List Schema)
    (h : (r.run m).validate sources = some ss) :
    (MultiRoot.step r m).validate sources = some ss := by
  have hout : ((r.run m).trim.prune).validate sources = some ss :=
    MultiRoot.prune_validate sources _ ss (MultiRoot.trim_validate sources _ ss h)
  have hv : ((r.run m).trim.prune).valid = true := MultiRoot.validate_valid hout
  unfold MultiRoot.step
  dsimp only
  rw [if_pos hv]
  exact hout

/-! ## Reusable Combinators for Targeted, Batched, and Multi-Root Expansion Schema Preservation -/

theorem Local.atIndex_schema (r : Local) (id : Nat) (sources : Schemas)
    (hs : ∀ g n,
      (r.apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
        n.schema sources (read (tabulate (Node.schema sources) g))) :
    ∀ g n, ((r.atIndex id).apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
      n.schema sources (read (tabulate (Node.schema sources) g)) := by
  intro g n
  unfold Local.atIndex
  dsimp only
  split
  · exact hs g n
  · rfl

theorem Local.atIndex_refs_valid (r : Local) (id : Nat)
    (hr : ∀ g n, n.refs.all (· < g.length) = true →
      (r.apply g n).refs.all (· < g.length) = true) :
    ∀ g n, n.refs.all (· < g.length) = true →
      ((r.atIndex id).apply g n).refs.all (· < g.length) = true := by
  intro g n h
  unfold Local.atIndex
  dsimp only
  split
  · exact hr g n h
  · exact h

theorem Local.atIndex_multiRoot_validate (r : Local) (id : Nat) (name : String) (sources : Schemas)
    (hs : ∀ g n,
      (r.apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
        n.schema sources (read (tabulate (Node.schema sources) g)))
    (hr : ∀ g n, n.refs.all (· < g.length) = true →
      (r.apply g n).refs.all (· < g.length) = true)
    (m : MultiRoot) (ss : List Schema) (h : m.validate sources = some ss) :
    (((r.atIndex id).toPass name).run m).validate sources = some ss :=
  (r.atIndex id).toPass_multiRoot_validate name sources
    (r.atIndex_schema id sources hs) (r.atIndex_refs_valid id hr) m ss h

theorem Local.batch_schema (rules : List Local) (sources : Schemas)
    (hs : ∀ r ∈ rules, ∀ g n,
      (r.apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
        n.schema sources (read (tabulate (Node.schema sources) g))) :
    ∀ g n, ((Local.batch rules).apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
      n.schema sources (read (tabulate (Node.schema sources) g)) := by
  intro g n
  induction rules generalizing n with
  | nil => rfl
  | cons r rs ih =>
    simp only [Local.batch, List.foldl_cons]
    exact (ih (fun r' hr' => hs r' (List.mem_cons_of_mem r hr')) (r.apply g n)).trans
      (hs r List.mem_cons_self g n)

theorem Local.batch_refs_valid (rules : List Local)
    (hr : ∀ r ∈ rules, ∀ g n, n.refs.all (· < g.length) = true →
      (r.apply g n).refs.all (· < g.length) = true) :
    ∀ g n, n.refs.all (· < g.length) = true →
      ((Local.batch rules).apply g n).refs.all (· < g.length) = true := by
  intro g n h
  induction rules generalizing n with
  | nil => exact h
  | cons r rs ih =>
    simp only [Local.batch, List.foldl_cons]
    exact ih (fun r' hr' => hr r' (List.mem_cons_of_mem r hr')) (r.apply g n)
      (hr r List.mem_cons_self g n h)

theorem Local.batch_multiRoot_validate (rules : List Local) (name : String) (sources : Schemas)
    (hs : ∀ r ∈ rules, ∀ g n,
      (r.apply g n).schema sources (read (tabulate (Node.schema sources) g)) =
        n.schema sources (read (tabulate (Node.schema sources) g)))
    (hr : ∀ r ∈ rules, ∀ g n, n.refs.all (· < g.length) = true →
      (r.apply g n).refs.all (· < g.length) = true)
    (m : MultiRoot) (ss : List Schema) (h : m.validate sources = some ss) :
    (((Local.batch rules).toPass name).run m).validate sources = some ss :=
  (Local.batch rules).toPass_multiRoot_validate name sources
    (Local.batch_schema rules sources hs) (Local.batch_refs_valid rules hr) m ss h

private theorem mapM_option_map {α β γ : Type} (f : α → β) (g : β → Option γ) (xs : List α) :
    (xs.map f).mapM g = xs.mapM (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih]

theorem Expansion.Typed.toPass_multiRoot_validate {r : Expansion} (hr : r.Typed)
    (name : String) (atId : Option Nat) (sources : Schemas)
    (m : MultiRoot) (ss : List Schema) (h : m.validate sources = some ss) :
    ((r.toPass name atId).run m).validate sources = some ss := by
  obtain ⟨hv, hall, hmap⟩ := (MultiRoot.validate_iff sources m ss).mp h
  obtain ⟨vb, sb, tr⟩ := hr.rebuild atId sources m.graph hv hall
  apply (MultiRoot.validate_iff sources ((r.toPass name atId).run m) ss).mpr
  refine ⟨vb, sb, ?_⟩
  simp only [Expansion.toPass, MultiRoot.rebuild]
  have hlen : ∀ i ∈ m.roots, i < m.graph.length := by
    have hmv := MultiRoot.validate_valid h
    simp only [MultiRoot.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmv
    exact hmv.2
  rw [mapM_option_map]
  rw [mapM_option_congr m.roots _ (read (tabulate (Node.schema sources) m.graph))
    (fun i hi => (tr i (hlen i hi)).2)]
  exact hmap

end SummonDB.DAG
