import SummonDB.Rewrite.Schema
import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs

namespace SummonDB.Rules.Materialization
open SummonDB.DAG

/-!
# Generalized Sharing Across Equivalent Producers and Spool Reuse

Extends `Materialization.Share` (`materialize.share`) in two ways:
1. `equivShareRule` (`materialize.equiv-share`): resolves transparent identity wrappers
   (`tableSpool`, `exchange`) to canonical producer offsets before comparing nodes,
   sharing equivalent producers even after reference remapping or intermediate spools,
   and collapsing redundant nested `tableSpool (tableSpool _)`.
2. `spoolInlineRule` (`materialize.spool-inline`): inlines `tableSpool i` → `.bypass i`
   as an exploration alternative so the optimizer can compare spooled vs inlined plans
   via the common candidate path.
-/

/-- Transitively unwrap transparent identity wrappers (`tableSpool`, `exchange`) to their
    canonical producer offset in `g`. Structurally recursive on `g`. -/
def resolveTransparent : Graph → Nat → Nat
  | [], i => i
  | n :: g, 0 =>
    match n with
    | .tableSpool k | .exchange _ k => resolveTransparent g k + 1
    | _ => 0
  | _ :: g, i + 1 => resolveTransparent g i + 1

theorem resolveTransparent_exec (db : DB) :
    ∀ (g : Graph) (i : Nat),
      DAG.read (tables db g) (resolveTransparent g i) = DAG.read (tables db g) i
  | [], _ => rfl
  | n :: g, 0 => by
    cases n with
    | tableSpool k =>
      simp only [resolveTransparent, tables_cons, read_cons]
      exact resolveTransparent_exec db g k
    | exchange d k =>
      simp only [resolveTransparent, tables_cons, read_cons]
      exact resolveTransparent_exec db g k
    | _ => rfl
  | _ :: g, i + 1 => by
    simp only [resolveTransparent, tables_cons, read_cons]
    exact resolveTransparent_exec db g i

theorem resolveTransparent_lt :
    ∀ (g : Graph) (i : Nat), valid g = true → i < g.length →
      resolveTransparent g i < g.length
  | [], _, _, hi => by cases hi
  | n :: g, 0, hv, _ => by
    simp only [valid, Bool.and_eq_true] at hv
    cases n with
    | tableSpool k | exchange _ k =>
      simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hv
      exact Nat.succ_lt_succ (resolveTransparent_lt g k hv.2 hv.1)
    | _ => exact Nat.zero_lt_succ _
  | _ :: g, i + 1, hv, hi => by
    simp only [valid, Bool.and_eq_true] at hv
    exact Nat.succ_lt_succ (resolveTransparent_lt g i hv.2 (Nat.lt_of_succ_lt_succ hi))

theorem resolveTransparent_schema (src : Schemas) :
    ∀ (g : Graph) (i : Nat), valid g = true →
      (tabulate (Node.schema src) g).all Option.isSome = true → i < g.length →
      DAG.read (tabulate (Node.schema src) g) (resolveTransparent g i) =
        DAG.read (tabulate (Node.schema src) g) i
  | [], _, _, _, hi => by cases hi
  | n :: g, 0, hv, hs, _ => by
    simp only [valid, Bool.and_eq_true] at hv
    simp only [tabulate, List.all_cons, Bool.and_eq_true] at hs
    cases n with
    | tableSpool k =>
      simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hv
      simp only [resolveTransparent, tabulate, read_cons]
      exact resolveTransparent_schema src g k hv.2 hs.2 hv.1
    | exchange d k =>
      simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hv
      simp only [resolveTransparent, tabulate, read_cons]
      have hschema : (Node.exchange d k).schema src (DAG.read (tabulate (Node.schema src) g)) =
          DAG.read (tabulate (Node.schema src) g) k := by
        cases hsk : DAG.read (tabulate (Node.schema src) g) k with
        | none => simp [Node.schema, hsk] at hs
        | some s =>
          have h1 := hs.1
          simp only [Node.schema, hsk, Option.bind_some, bind, Option.bind] at h1 ⊢
          by_cases hd : d.validFor s = true
          · simp [guard, hd]
          · simp [guard, hd] at h1
      change DAG.read (tabulate (Node.schema src) g) (resolveTransparent g k) =
        (Node.exchange d k).schema src (DAG.read (tabulate (Node.schema src) g))
      rw [hschema]
      exact resolveTransparent_schema src g k hv.2 hs.2 hv.1
    | _ => rfl
  | _ :: g, i + 1, hv, hs, hi => by
    simp only [valid, Bool.and_eq_true] at hv
    simp only [tabulate, List.all_cons, Bool.and_eq_true] at hs
    simp only [resolveTransparent, tabulate, read_cons]
    exact resolveTransparent_schema src g i hv.2 hs.2 (Nat.lt_of_succ_lt_succ hi)

private theorem prior_schema_lt (src : Schemas) :
    ∀ (g : Graph) (k : Nat), k < g.length →
      (prior g k).schema src (DAG.read (tabulate (Node.schema src) g)) =
        DAG.read (tabulate (Node.schema src) g) k
  | [], _, hk => by cases hk
  | _ :: g, 0, _ => by
    simp only [prior, Node.shift, node_schema_mapRefs, tabulate, DAG.read,
      List.getElem?_cons_zero, Option.getD_some]
    rfl
  | _ :: g, k + 1, hk => by
    simp only [prior, Node.shift, node_schema_mapRefs, tabulate, read_cons]
    exact prior_schema_lt src g k (Nat.lt_of_succ_lt_succ hk)

private theorem prior_valid_refs_lt :
    ∀ (g : Graph) (k : Nat), valid g = true → k < g.length →
      (prior g k).refs.all (· < g.length) = true
  | [], _, _, hk => by cases hk
  | _ :: g, 0, hv, _ => by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
      Function.comp_apply, decide_eq_true_eq]
    intro i hi
    exact Nat.succ_lt_succ (hv.1 i hi)
  | _ :: g, k + 1, hv, hk => by
    simp only [valid, Bool.and_eq_true] at hv
    have ih := prior_valid_refs_lt g k hv.2 (Nat.lt_of_succ_lt_succ hk)
    simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
      Function.comp_apply, decide_eq_true_eq] at ih ⊢
    intro i hi
    exact Nat.succ_lt_succ (ih i hi)

/-- Canonicalize a node's references by unwrapping transparent identity wrappers. -/
def canonicalizeNode (g : Graph) (n : Node) : Node :=
  n.mapRefs (resolveTransparent g)

theorem canonicalizeNode_exec (db : DB) (g : Graph) (n : Node) :
    (canonicalizeNode g n).exec db (DAG.read (tables db g)) =
      n.exec db (DAG.read (tables db g)) := by
  unfold canonicalizeNode
  rw [mapRefs_exec]
  exact exec_congr db n _ _ (fun i _ => resolveTransparent_exec db g i)

theorem canonicalizeNode_schema (src : Schemas) (g : Graph) (n : Node)
    (hv : valid g = true) (hrefs : n.refs.all (· < g.length) = true)
    (hs : (tabulate (Node.schema src) g).all Option.isSome = true) :
    (canonicalizeNode g n).schema src (DAG.read (tabulate (Node.schema src) g)) =
      n.schema src (DAG.read (tabulate (Node.schema src) g)) := by
  unfold canonicalizeNode
  rw [node_schema_mapRefs]
  apply node_schema_congr
  intro i hi
  have hlt : i < g.length := by
    have := List.all_eq_true.mp hrefs i hi
    simpa using this
  exact resolveTransparent_schema src g i hv hs hlt

/-- Generalized sharing expansion:
    1. Shares `n` with an earlier producer `i` whenever `canonicalizeNode g (prior g i) == canonicalizeNode g n`
       (sharing across remapped references and transparent `tableSpool` / `exchange` wrappers).
    2. Collapses nested `tableSpool (tableSpool _)` by bypassing directly to the inner spool. -/
def equivShareRule : Expansion where
  apply g n :=
    let cn := canonicalizeNode g n
    match (List.range g.length).find? (fun i => canonicalizeNode g (prior g i) == cn) with
    | some i => .bypass i
    | none =>
      match n with
      | .tableSpool k =>
        match prior g k with
        | .tableSpool _ => .bypass k
        | _ => .keep n
      | _ => .keep n
  sound := by
    intro db g n
    dsimp only
    split
    · next i h =>
      have hbeq := List.find?_some h
      have he : canonicalizeNode g (prior g i) = canonicalizeNode g n := eq_of_beq hbeq
      simp only [Replacement.result, Replacement.bypass, List.nil_append]
      rw [← prior_exec db g i, ← canonicalizeNode_exec db g (prior g i), he,
        canonicalizeNode_exec db g n]
    · cases n with
      | tableSpool k =>
        dsimp only
        cases prior g k with
        | tableSpool _ => rfl
        | _ => rfl
      | _ => rfl

theorem equivShare_typed : equivShareRule.Typed := by
  intro src g n hv hs
  have hv' := hv
  have hs' := hs
  simp only [valid, Bool.and_eq_true] at hv'
  rw [tabulate, List.all_cons, Bool.and_eq_true] at hs'
  simp only [equivShareRule]
  split
  · next i hfind =>
    have hi_mem : i ∈ List.range g.length := List.mem_of_find?_eq_some hfind
    have hi_lt : i < g.length := List.mem_range.mp hi_mem
    have hbeq := List.find?_some hfind
    have heq : canonicalizeNode g (prior g i) = canonicalizeNode g n := eq_of_beq hbeq
    have hpr_refs := prior_valid_refs_lt g i hv'.2 hi_lt
    have hschema : DAG.read (tabulate (Node.schema src) g) i =
        n.schema src (DAG.read (tabulate (Node.schema src) g)) := by
      rw [← prior_schema_lt src g i hi_lt, ← canonicalizeNode_schema src g (prior g i) hv'.2 hpr_refs hs'.2,
        heq, canonicalizeNode_schema src g n hv'.2 hv'.1 hs'.2]
    exact ⟨hv'.2, hi_lt, hs'.2, hschema⟩
  · cases n with
    | tableSpool k =>
      dsimp only
      cases prior g k with
      | tableSpool _ =>
        simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hv'
        exact ⟨hv'.2, hv'.1, hs'.2, rfl⟩
      | _ => exact Replacement.keep_typed _ _ _ hv hs
    | _ => exact Replacement.keep_typed _ _ _ hv hs

def equivShare : Pass := equivShareRule.toPass "materialize.equivShare"

theorem equivShare_equivalent (g : Graph) : Equivalent (equivShare.apply g) g :=
  fun db => equivShare.sound db g

theorem equivShare_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (equivShare.apply g) = some s :=
  equivShare_typed.validate_apply "materialize.equivShare" none sources g s h

/-! ## Spool Inlining (`merge.cte-inline`) -/

/-- Inline `tableSpool i` by bypassing directly to `i`. Offered as an exploration alternative
    so the optimizer can compare spooled vs inlined/recomputed plans via the common candidate path. -/
def spoolInlineRule : Expansion where
  apply _ n := match n with
    | .tableSpool i => .bypass i
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | tableSpool i => rfl
    | _ => rfl

theorem spoolInline_typed : spoolInlineRule.Typed := by
  intro src g n hv hs
  cases n with
  | tableSpool i =>
    simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq] at hv
    rw [tabulate, List.all_cons, Bool.and_eq_true] at hs
    exact ⟨hv.2, hv.1, hs.2, rfl⟩
  | _ => exact Replacement.keep_typed _ _ _ hv hs

def spoolInline : Pass := spoolInlineRule.toPass "materialize.spoolInline"

theorem spoolInline_equivalent (g : Graph) : Equivalent (spoolInline.apply g) g :=
  fun db => spoolInline.sound db g

theorem spoolInline_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (spoolInline.apply g) = some s :=
  spoolInline_typed.validate_apply "materialize.spoolInline" none sources g s h

end SummonDB.Rules.Materialization
