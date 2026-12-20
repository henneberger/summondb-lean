import SummonDB.IR
import SummonDB.DAG.MultiRoot
import SummonDB.Rules.Materialization.EquivShare
import SummonDB.Rules.Materialization.Reuse
import SummonDB.Rules.Materialization.Share
import SummonDB.Rules.Materialization.UnionReuse
import SummonDB.Cost.Accounting.MultiRoot

namespace SummonDB.Rules.Storage

open SummonDB.DAG
open SummonDB.Cost
open SummonDB.Rules.Materialization

/-!
# Multi-Root DAG Storage Sharing Optimizations (#40–#45)

Certified multi-root DAG optimizations built on `SummonDB.IR`, `SummonDB.DAG.MultiRoot`,
`SummonDB.Rules.Materialization.{EquivShare,Reuse,Share,UnionReuse}`, and
`SummonDB.Cost.Accounting.MultiRoot`:

- **#40 Shared scan consolidation**: Deduplicates repeated base table scans across roots,
  canonicalizing through transparent wrappers (`tableSpool`, `exchange`).
- **#41 Predicate-union scan sharing**: Shares a single spooled disjunctive scan
  `filter (p₁ ∨ … ∨ pₖ) (scan tbl)` across multiple filtered-scan roots and attaches
  per-root residual filters.
- **#42 Projection-union scan sharing**: Shares a single spooled narrow projection over the
  deduplicated union of column demands across multiple projected-scan roots and remaps each
  root's projection.
- **#43 Partial domain sharing**: Shares a common conjunctive domain predicate `d` over
  `scan tbl` across roots whose predicates factor through `d` (including `filter` and `calc`
  roots), leaving unrelated roots untouched.
- **#44 Shared runtime filter generation**: Builds a shared semijoin runtime filter
  `tableSpool (join .semi p (scan probeTbl) (scan buildTbl))` once and rewires multiple
  inner-join roots (including projected and filtered consumers) to probe the shared
  runtime-filtered relation.
- **#45 Shared metadata computation**:
  1. Consolidates global scalar metadata aggregates (e.g., `COUNT`, `MIN`, `MAX`, `SUM`)
     over the same table across roots into a single spooled multi-call aggregate with
     per-root column projections.
  2. Certifies single-pass bottom-up DAG metadata transfer (`tabulate`) shared across all
     roots in a `MultiRoot`.
-/

/-! ## Helper Lemmas -/

private theorem test_and_eq (a b : Pred) (r : Row) :
    test (.and a b) r = (test a r && test b r) := by
  simp [test, Pred.eval]

private theorem test_or_eq (a b : Pred) (r : Row) :
    test (.or a b) r = (test a r || test b r) :=
  Pred.test_or a b r

private theorem filter_filter_of_implies {p q : Pred} {t : Table}
    (h : ∀ r, test p r = true → test q r = true) :
    (t.filter (test q)).filter (test p) = t.filter (test p) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  cases hp : test p r
  · simp
  · simp [h r hp]

private theorem read_cons_zero {α : Type} [Inhabited α] (a : α) (xs : List α) :
    DAG.read (a :: xs) 0 = a := rfl

private theorem evalRoots_cons_prepend (db : DB) (n : Node) (g : Graph) (rs : List Nat) :
    evalRoots db (n :: g) (rs.map (· + 1)) = evalRoots db g rs := by
  simpa using evalRoots_prepend db [n] g rs

private theorem evalRoots_two_prepend (db : DB) (n₁ n₂ : Node) (g : Graph) (rs : List Nat) :
    evalRoots db (n₁ :: n₂ :: g) (rs.map (· + 2)) = evalRoots db g rs := by
  simpa using evalRoots_prepend db [n₁, n₂] g rs

/-! ## #40 Shared Scan Consolidation -/

/-- Expansion that consolidates repeated `.scan tbl` nodes (including through transparent
`tableSpool` / `exchange` wrappers via `resolveTransparent`) to the earliest scan offset. -/
def sharedScanRule : Expansion where
  apply g n :=
    match n with
    | .scan tbl =>
      match (List.range g.length).find? (fun i =>
          canonicalizeNode g (prior g i) == .scan tbl) with
      | some i => .bypass i
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | scan tbl =>
      dsimp only
      split
      · next i h =>
        have hbeq := List.find?_some h
        have he : canonicalizeNode g (prior g i) = .scan tbl := eq_of_beq hbeq
        simp only [Replacement.result, Replacement.bypass, List.nil_append]
        rw [← prior_exec db g i, ← canonicalizeNode_exec db g (prior g i), he]
      · rfl
    | _ => rfl

/-- Certified `Pass` for #40: shared scan consolidation across a `MultiRoot` DAG. -/
def sharedScanConsolidationPass : Pass :=
  sharedScanRule.toPass "storage.multiroot.shared-scan-consolidation"

/-- Full multi-root scan & producer consolidation combining `sharedScanRule`,
`Materialization.share`, and `Materialization.equivShare`. -/
def consolidateMultiRootScans (m : MultiRoot) : MultiRoot :=
  equivShare.run (share.run (sharedScanConsolidationPass.run m))

theorem sharedScanConsolidation_sound (db : DB) (m : MultiRoot) :
    (sharedScanConsolidationPass.run m).eval db = m.eval db :=
  sharedScanConsolidationPass.preserves db m

theorem consolidateMultiRootScans_sound (db : DB) (m : MultiRoot) :
    (consolidateMultiRootScans m).eval db = m.eval db := by
  unfold consolidateMultiRootScans
  rw [equivShare.preserves, share.preserves, sharedScanConsolidationPass.preserves]

theorem consolidateMultiRootScans_equivalent (m : MultiRoot) :
    MultiRoot.Equivalent (consolidateMultiRootScans m) m :=
  fun db => consolidateMultiRootScans_sound db m

/-- Certified `Pass` wrapping `consolidateMultiRootScans`. -/
def consolidateMultiRootScansPass : Pass where
  name := "storage.multiroot.consolidate-scans"
  run := consolidateMultiRootScans
  preserves := consolidateMultiRootScans_sound

/-! ## #41 Predicate-Union Scan Sharing -/

/-- Disjunctive union of a list of predicates. -/
def predUnion : List Pred → Pred
  | [] => .const false
  | [p] => p
  | p :: ps => .or p (predUnion ps)

theorem test_predUnion_of_mem :
    ∀ {ps : List Pred} {p : Pred}, p ∈ ps → ∀ r, test p r = true →
      test (predUnion ps) r = true
  | [], _, h, _, _ => by cases h
  | [q], p, h, r, hp => by
    simp only [List.mem_singleton] at h
    subst h
    exact hp
  | q :: q' :: qs, p, h, r, hp => by
    simp only [predUnion, test_or_eq]
    rcases List.mem_cons.mp h with rfl | hmem
    · simp [hp]
    · have ih := test_predUnion_of_mem hmem r hp
      simp [ih]

/-- Match a root `r` in `g` that is `filter p (scan tbl)`. -/
def matchFilterScan (tbl : String) (g : Graph) (r : Nat) : Option Pred :=
  match prior g r with
  | .filter p s =>
    match prior g s with
    | .scan t => if t == tbl then some p else none
    | _ => none
  | _ => none

theorem matchFilterScan_eval {tbl : String} {g : Graph} {r : Nat} {p : Pred}
    (h : matchFilterScan tbl g r = some p) (db : DB) :
    DAG.read (tables db g) r = (db tbl).filter (test p) := by
  unfold matchFilterScan at h
  cases hp : prior g r with
  | filter p' s =>
    simp only [hp] at h
    cases hs : prior g s with
    | scan t =>
      simp only [hs] at h
      split at h
      · next ht =>
        injection h with hpeq
        subst hpeq
        have hteq : t = tbl := eq_of_beq ht
        subst hteq
        rw [← prior_exec db g r, hp]
        simp only [Node.exec]
        rw [← prior_exec db g s, hs]
        rfl
      · cases h
    | _ => simp [hs] at h
  | _ => simp [hp] at h

/-- Collect predicates of all roots in `m` that are `filter p (scan tbl)`. -/
def collectFilterScanPreds (tbl : String) (m : MultiRoot) : List Pred :=
  m.roots.filterMap (matchFilterScan tbl m.graph)

private structure RewireState where
  graph : Graph
  roots : List Nat
  shift : Nat
  spoolOff : Nat

private def rewireFilterRoots (tbl : String) (orig : Graph) (base : Graph)
    (shift spoolOff : Nat) : List Nat → RewireState
  | [] => ⟨base, [], shift, spoolOff⟩
  | r :: rs =>
    let st := rewireFilterRoots tbl orig base shift spoolOff rs
    match matchFilterScan tbl orig r with
    | some p =>
      ⟨.filter p st.spoolOff :: st.graph,
       0 :: st.roots.map (· + 1),
       st.shift + 1,
       st.spoolOff + 1⟩
    | none =>
      ⟨st.graph,
       (r + st.shift) :: st.roots,
       st.shift,
       st.spoolOff⟩

private theorem rewireFilterRoots_spec (db : DB) (tbl : String) (orig base : Graph)
    (shift spoolOff : Nat) (P : Pred)
    (hshift : ∀ k, DAG.read (tables db base) (k + shift) = DAG.read (tables db orig) k)
    (hspool : DAG.read (tables db base) spoolOff = (db tbl).filter (test P))
    (roots : List Nat)
    (himp : ∀ r ∈ roots, ∀ p, matchFilterScan tbl orig r = some p →
      ∀ row, test p row = true → test P row = true) :
    let st := rewireFilterRoots tbl orig base shift spoolOff roots
    evalRoots db st.graph st.roots = evalRoots db orig roots ∧
    (∀ k, DAG.read (tables db st.graph) (k + st.shift) = DAG.read (tables db orig) k) ∧
    DAG.read (tables db st.graph) st.spoolOff = (db tbl).filter (test P) := by
  induction roots with
  | nil =>
    exact ⟨rfl, hshift, hspool⟩
  | cons r rs ih =>
    have himp_rs : ∀ r' ∈ rs, ∀ p, matchFilterScan tbl orig r' = some p →
        ∀ row, test p row = true → test P row = true :=
      fun r' hr' => himp r' (List.mem_cons_of_mem r hr')
    obtain ⟨heval, hsh, hsp⟩ := ih himp_rs
    dsimp only [rewireFilterRoots]
    set st := rewireFilterRoots tbl orig base shift spoolOff rs
    cases hm : matchFilterScan tbl orig r with
    | none =>
      refine ⟨?_, hsh, hsp⟩
      simp only [evalRoots_cons, hsh r, heval]
    | some p =>
      have hpimp : ∀ row, test p row = true → test P row = true :=
        himp r List.mem_cons_self p hm
      refine ⟨?_, ?_, ?_⟩
      · simp only [evalRoots_cons, evalRoots_cons_prepend, heval]
        congr 1
        change (DAG.read (tables db st.graph) st.spoolOff).filter (test p) =
          DAG.read (tables db orig) r
        rw [hsp, filter_filter_of_implies hpimp, matchFilterScan_eval hm db]
      · intro k
        have hk : k + (st.shift + 1) = (k + st.shift) + 1 := by omega
        rw [hk]
        exact hsh k
      · exact hsp

/-- #41 Predicate-union scan sharing across all `filter p (scan tbl)` roots in `m`.
When at least 2 roots filter `scan tbl`, builds one spooled disjunctive scan
`tableSpool (filter (predUnion ps) (scan tbl))` and attaches per-root residual filters. -/
def predicateUnionScanShare (tbl : String) (m : MultiRoot) : MultiRoot :=
  let ps := collectFilterScanPreds tbl m
  if ps.length < 2 then m
  else
    let shared : Graph := [.tableSpool 0, .filter (predUnion ps) 0, .scan tbl]
    let st := rewireFilterRoots tbl m.graph (shared ++ m.graph) 3 0 m.roots
    ⟨st.graph, st.roots⟩

theorem predicateUnionScanShare_sound (tbl : String) (db : DB) (m : MultiRoot) :
    (predicateUnionScanShare tbl m).eval db = m.eval db := by
  unfold predicateUnionScanShare
  dsimp only
  split
  · rfl
  · let ps := collectFilterScanPreds tbl m
    let shared : Graph := [.tableSpool 0, .filter (predUnion ps) 0, .scan tbl]
    have hshift : ∀ k, DAG.read (tables db (shared ++ m.graph)) (k + 3) =
        DAG.read (tables db m.graph) k :=
      fun k => read_append db shared m.graph k
    have hspool : DAG.read (tables db (shared ++ m.graph)) 0 =
        (db tbl).filter (test (predUnion ps)) := rfl
    have himp : ∀ r ∈ m.roots, ∀ p, matchFilterScan tbl m.graph r = some p →
        ∀ row, test p row = true → test (predUnion ps) row = true := by
      intro r hr p hm row hrow
      have hmem : p ∈ ps := List.mem_filterMap.mpr ⟨r, hr, hm⟩
      exact test_predUnion_of_mem hmem row hrow
    exact (rewireFilterRoots_spec db tbl m.graph (shared ++ m.graph) 3 0 (predUnion ps)
      hshift hspool m.roots himp).1

/-- Certified `Pass` for #41: predicate-union scan sharing across a `MultiRoot` DAG. -/
def predicateUnionScanPass (tbl : String) : Pass where
  name := "storage.multiroot.predicate-union-scan-sharing"
  run := predicateUnionScanShare tbl
  preserves := predicateUnionScanShare_sound tbl

/-! ## #42 Projection-Union Scan Sharing -/

/-- Deduplicated union of all column indices demanded across multiple projection lists. -/
def unionColsMany (ess : List (List Expr)) : List Nat :=
  dedupColsAux [] (ess.flatMap exprsCols)

theorem mem_unionColsMany {ess : List (List Expr)} {es : List Expr} {c : Nat}
    (hes : es ∈ ess) (hc : c ∈ exprsCols es) :
    c ∈ unionColsMany ess := by
  have hmem : c ∈ ess.flatMap exprsCols := List.mem_flatMap.mpr ⟨es, hes, hc⟩
  rcases mem_dedupColsAux [] (ess.flatMap exprsCols) hmem with hnil | hres
  · cases hnil
  · exact hres

/-- Match a root `r` in `g` that is `project es (scan tbl)`. -/
def matchProjectScan (tbl : String) (g : Graph) (r : Nat) : Option (List Expr) :=
  match prior g r with
  | .project es s =>
    match prior g s with
    | .scan t => if t == tbl then some es else none
    | _ => none
  | _ => none

theorem matchProjectScan_eval {tbl : String} {g : Graph} {r : Nat} {es : List Expr}
    (h : matchProjectScan tbl g r = some es) (db : DB) :
    DAG.read (tables db g) r = (db tbl).map (project es) := by
  unfold matchProjectScan at h
  cases hp : prior g r with
  | project es' s =>
    simp only [hp] at h
    cases hs : prior g s with
    | scan t =>
      simp only [hs] at h
      split at h
      · next ht =>
        injection h with heq
        subst heq
        have hteq : t = tbl := eq_of_beq ht
        subst hteq
        rw [← prior_exec db g r, hp]
        simp only [Node.exec]
        rw [← prior_exec db g s, hs]
        rfl
      · cases h
    | _ => simp [hs] at h
  | _ => simp [hp] at h

/-- Collect projection lists of all roots in `m` that are `project es (scan tbl)`. -/
def collectProjectScanExprs (tbl : String) (m : MultiRoot) : List (List Expr) :=
  m.roots.filterMap (matchProjectScan tbl m.graph)

private def rewireProjectRoots (tbl : String) (cols : List Nat) (orig base : Graph)
    (shift spoolOff : Nat) : List Nat → RewireState
  | [] => ⟨base, [], shift, spoolOff⟩
  | r :: rs =>
    let st := rewireProjectRoots tbl cols orig base shift spoolOff rs
    match matchProjectScan tbl orig r with
    | some es =>
      ⟨.project (es.map (remapExpr cols)) st.spoolOff :: st.graph,
       0 :: st.roots.map (· + 1),
       st.shift + 1,
       st.spoolOff + 1⟩
    | none =>
      ⟨st.graph,
       (r + st.shift) :: st.roots,
       st.shift,
       st.spoolOff⟩

private theorem rewireProjectRoots_spec (db : DB) (tbl : String) (cols : List Nat)
    (orig base : Graph) (shift spoolOff : Nat)
    (hshift : ∀ k, DAG.read (tables db base) (k + shift) = DAG.read (tables db orig) k)
    (hspool : DAG.read (tables db base) spoolOff = (db tbl).map (project (narrowExprs cols)))
    (roots : List Nat)
    (hsub : ∀ r ∈ roots, ∀ es, matchProjectScan tbl orig r = some es →
      ∀ c ∈ exprsCols es, c ∈ cols) :
    let st := rewireProjectRoots tbl cols orig base shift spoolOff roots
    evalRoots db st.graph st.roots = evalRoots db orig roots ∧
    (∀ k, DAG.read (tables db st.graph) (k + st.shift) = DAG.read (tables db orig) k) ∧
    DAG.read (tables db st.graph) st.spoolOff = (db tbl).map (project (narrowExprs cols)) := by
  induction roots with
  | nil =>
    exact ⟨rfl, hshift, hspool⟩
  | cons r rs ih =>
    have hsub_rs : ∀ r' ∈ rs, ∀ es, matchProjectScan tbl orig r' = some es →
        ∀ c ∈ exprsCols es, c ∈ cols :=
      fun r' hr' => hsub r' (List.mem_cons_of_mem r hr')
    obtain ⟨heval, hsh, hsp⟩ := ih hsub_rs
    dsimp only [rewireProjectRoots]
    set st := rewireProjectRoots tbl cols orig base shift spoolOff rs
    cases hm : matchProjectScan tbl orig r with
    | none =>
      refine ⟨?_, hsh, hsp⟩
      simp only [evalRoots_cons, hsh r, heval]
    | some es =>
      have hcsub : ∀ c ∈ exprsCols es, c ∈ cols := hsub r List.mem_cons_self es hm
      refine ⟨?_, ?_, ?_⟩
      · simp only [evalRoots_cons, evalRoots_cons_prepend, heval]
        congr 1
        change (DAG.read (tables db st.graph) st.spoolOff).map
            (project (es.map (remapExpr cols))) = DAG.read (tables db orig) r
        rw [hsp, project_remap_narrow cols es (db tbl) hcsub, matchProjectScan_eval hm db]
      · intro k
        have hk : k + (st.shift + 1) = (k + st.shift) + 1 := by omega
        rw [hk]
        exact hsh k
      · exact hsp

/-- #42 Projection-union scan sharing across all `project es (scan tbl)` roots in `m`.
When at least 2 roots project `scan tbl` and the union of demanded columns is strictly
narrower than `tbl`'s schema in `sources`, builds one spooled narrow projection
`tableSpool (project (narrowExprs cols) (scan tbl))` and remaps each root. -/
def projectionUnionScanShare (sources : Schemas) (tbl : String) (m : MultiRoot) : MultiRoot :=
  let ess := collectProjectScanExprs tbl m
  let cols := unionColsMany ess
  if ess.length < 2 || !isNarrowScanFor sources tbl cols then m
  else
    let shared : Graph := [.tableSpool 0, .project (narrowExprs cols) 0, .scan tbl]
    let st := rewireProjectRoots tbl cols m.graph (shared ++ m.graph) 3 0 m.roots
    ⟨st.graph, st.roots⟩

theorem projectionUnionScanShare_sound (sources : Schemas) (tbl : String)
    (db : DB) (m : MultiRoot) :
    (projectionUnionScanShare sources tbl m).eval db = m.eval db := by
  unfold projectionUnionScanShare
  dsimp only
  split
  · rfl
  · let ess := collectProjectScanExprs tbl m
    let cols := unionColsMany ess
    let shared : Graph := [.tableSpool 0, .project (narrowExprs cols) 0, .scan tbl]
    have hshift : ∀ k, DAG.read (tables db (shared ++ m.graph)) (k + 3) =
        DAG.read (tables db m.graph) k :=
      fun k => read_append db shared m.graph k
    have hspool : DAG.read (tables db (shared ++ m.graph)) 0 =
        (db tbl).map (project (narrowExprs cols)) := rfl
    have hsub : ∀ r ∈ m.roots, ∀ es, matchProjectScan tbl m.graph r = some es →
        ∀ c ∈ exprsCols es, c ∈ cols := by
      intro r hr es hm c hc
      have hes : es ∈ ess := List.mem_filterMap.mpr ⟨r, hr, hm⟩
      exact mem_unionColsMany hes hc
    exact (rewireProjectRoots_spec db tbl cols m.graph (shared ++ m.graph) 3 0
      hshift hspool m.roots hsub).1

/-- Certified `Pass` for #42: projection-union scan sharing across a `MultiRoot` DAG. -/
def projectionUnionScanPass (sources : Schemas) (tbl : String) : Pass where
  name := "storage.multiroot.projection-union-scan-sharing"
  run := projectionUnionScanShare sources tbl
  preserves := projectionUnionScanShare_sound sources tbl

/-- Single-root `UNION ALL` projection-union reuse lifted to `MultiRoot` via `UnionReuse`. -/
def unionReuseMultiRootPass (sources : Schemas) : Pass :=
  unionReusePass sources

/-! ## #43 Partial Domain Sharing -/

/-- Residual consumer shape over a shared partial domain `filter domain (scan tbl)`. -/
inductive DomainConsumer where
  | exactFilter
  | residualFilter (rem : Pred)
  | exactCalc (es : List Expr)
  | residualCalc (rem : Pred) (es : List Expr)
  deriving Repr, DecidableEq

/-- Factor a predicate `p` with respect to a shared partial domain predicate `domain`.
Returns `some none` when `p = domain`, `some (some rem)` when `p` is `and domain rem` or
`and rem domain`, and `none` otherwise. -/
def factorDomain (domain p : Pred) : Option (Option Pred) :=
  if p == domain then some none
  else
    match p with
    | .and a b =>
      if a == domain then some (some b)
      else if b == domain then some (some a)
      else none
    | _ => none

theorem factorDomain_filter {domain p : Pred} {rem : Option Pred}
    (h : factorDomain domain p = some rem) (t : Table) :
    match rem with
    | none => t.filter (test domain) = t.filter (test p)
    | some q => (t.filter (test domain)).filter (test q) = t.filter (test p) := by
  unfold factorDomain at h
  by_cases hpd : (p == domain) = true
  · simp only [hpd, ↓reduceIte, Option.some.injEq] at h
    subst h
    have heq : p = domain := eq_of_beq hpd
    subst heq
    rfl
  · simp only [hpd, Bool.false_eq_true, ↓reduceIte] at h
    cases p with
    | and a b =>
      dsimp only at h
      by_cases ha : (a == domain) = true
      · simp only [ha, ↓reduceIte, Option.some.injEq] at h
        subst h
        have had : a = domain := eq_of_beq ha
        subst had
        dsimp only
        rw [List.filter_filter]
        apply List.filter_congr
        intro r _
        rw [test_and_eq, Bool.and_comm]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb : (b == domain) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hbd : b = domain := eq_of_beq hb
          subst hbd
          dsimp only
          rw [List.filter_filter]
          apply List.filter_congr
          intro r _
          rw [test_and_eq]
        · simp [hb] at h
    | _ => cases h

/-- Match a root `r` in `g` whose computation consumes the partial domain `filter domain (scan tbl)`. -/
def matchPartialDomain (tbl : String) (domain : Pred) (g : Graph) (r : Nat) :
    Option DomainConsumer :=
  match prior g r with
  | .filter p s =>
    match prior g s with
    | .scan t =>
      if t == tbl then
        match factorDomain domain p with
        | some none => some .exactFilter
        | some (some q) => some (.residualFilter q)
        | none => none
      else none
    | _ => none
  | .calc p es s =>
    match prior g s with
    | .scan t =>
      if t == tbl then
        match factorDomain domain p with
        | some none => some (.exactCalc es)
        | some (some q) => some (.residualCalc q es)
        | none => none
      else none
    | _ => none
  | _ => none

/-- Evaluate a `DomainConsumer` against the materialized shared partial domain `dom`. -/
def DomainConsumer.eval (dom : Table) : DomainConsumer → Table
  | .exactFilter => dom
  | .residualFilter q => dom.filter (test q)
  | .exactCalc es => dom.map (project es)
  | .residualCalc q es => (dom.filter (test q)).map (project es)

theorem matchPartialDomain_eval {tbl : String} {domain : Pred} {g : Graph} {r : Nat}
    {c : DomainConsumer} (h : matchPartialDomain tbl domain g r = some c) (db : DB) :
    DAG.read (tables db g) r = c.eval ((db tbl).filter (test domain)) := by
  unfold matchPartialDomain at h
  cases hr : prior g r with
  | filter p s =>
    simp only [hr] at h
    cases hs : prior g s with
    | scan t =>
      simp only [hs] at h
      by_cases ht : (t == tbl) = true
      · simp only [ht, ↓reduceIte] at h
        have hteq : t = tbl := eq_of_beq ht
        subst hteq
        cases hf : factorDomain domain p with
        | none => simp [hf] at h
        | some rem =>
          have hfilt := factorDomain_filter hf (db t)
          cases rem with
          | none =>
            simp only [hf, Option.some.injEq] at h
            subst h
            dsimp only [DomainConsumer.eval]
            rw [← prior_exec db g r, hr]
            simp only [Node.exec]
            rw [← prior_exec db g s, hs]
            exact hfilt.symm
          | some q =>
            simp only [hf, Option.some.injEq] at h
            subst h
            dsimp only [DomainConsumer.eval]
            rw [← prior_exec db g r, hr]
            simp only [Node.exec]
            rw [← prior_exec db g s, hs]
            exact hfilt.symm
      · simp [ht] at h
    | _ => simp [hs] at h
  | «calc» p es s =>
    simp only [hr] at h
    cases hs : prior g s with
    | scan t =>
      simp only [hs] at h
      by_cases ht : (t == tbl) = true
      · simp only [ht, ↓reduceIte] at h
        have hteq : t = tbl := eq_of_beq ht
        subst hteq
        cases hf : factorDomain domain p with
        | none => simp [hf] at h
        | some rem =>
          have hfilt := factorDomain_filter hf (db t)
          cases rem with
          | none =>
            simp only [hf, Option.some.injEq] at h
            subst h
            dsimp only [DomainConsumer.eval]
            rw [← prior_exec db g r, hr]
            simp only [Node.exec]
            rw [← prior_exec db g s, hs]
            exact congrArg (List.map (project es)) hfilt.symm
          | some q =>
            simp only [hf, Option.some.injEq] at h
            subst h
            dsimp only [DomainConsumer.eval]
            rw [← prior_exec db g r, hr]
            simp only [Node.exec]
            rw [← prior_exec db g s, hs]
            exact congrArg (List.map (project es)) hfilt.symm
      · simp [ht] at h
    | _ => simp [hs] at h
  | _ => simp [hr] at h

private def rewireDomainRoots (tbl : String) (domain : Pred) (orig base : Graph)
    (shift spoolOff : Nat) : List Nat → RewireState
  | [] => ⟨base, [], shift, spoolOff⟩
  | r :: rs =>
    let st := rewireDomainRoots tbl domain orig base shift spoolOff rs
    match matchPartialDomain tbl domain orig r with
    | none =>
      ⟨st.graph, (r + st.shift) :: st.roots, st.shift, st.spoolOff⟩
    | some .exactFilter =>
      ⟨st.graph, st.spoolOff :: st.roots, st.shift, st.spoolOff⟩
    | some (.residualFilter q) =>
      ⟨.filter q st.spoolOff :: st.graph,
       0 :: st.roots.map (· + 1),
       st.shift + 1,
       st.spoolOff + 1⟩
    | some (.exactCalc es) =>
      ⟨.project es st.spoolOff :: st.graph,
       0 :: st.roots.map (· + 1),
       st.shift + 1,
       st.spoolOff + 1⟩
    | some (.residualCalc q es) =>
      ⟨.calc q es st.spoolOff :: st.graph,
       0 :: st.roots.map (· + 1),
       st.shift + 1,
       st.spoolOff + 1⟩

private theorem rewireDomainRoots_spec (db : DB) (tbl : String) (domain : Pred)
    (orig base : Graph) (shift spoolOff : Nat)
    (hshift : ∀ k, DAG.read (tables db base) (k + shift) = DAG.read (tables db orig) k)
    (hspool : DAG.read (tables db base) spoolOff = (db tbl).filter (test domain))
    (roots : List Nat) :
    let st := rewireDomainRoots tbl domain orig base shift spoolOff roots
    evalRoots db st.graph st.roots = evalRoots db orig roots ∧
    (∀ k, DAG.read (tables db st.graph) (k + st.shift) = DAG.read (tables db orig) k) ∧
    DAG.read (tables db st.graph) st.spoolOff = (db tbl).filter (test domain) := by
  induction roots with
  | nil => exact ⟨rfl, hshift, hspool⟩
  | cons r rs ih =>
    obtain ⟨heval, hsh, hsp⟩ := ih
    dsimp only [rewireDomainRoots]
    set st := rewireDomainRoots tbl domain orig base shift spoolOff rs
    cases hm : matchPartialDomain tbl domain orig r with
    | none =>
      refine ⟨?_, hsh, hsp⟩
      simp only [evalRoots_cons, hsh r, heval]
    | some c =>
      have hc := matchPartialDomain_eval hm db
      cases c with
      | exactFilter =>
        refine ⟨?_, hsh, hsp⟩
        simp only [evalRoots_cons, hsp, hc, DomainConsumer.eval, heval]
      | residualFilter q =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalRoots_cons, evalRoots_cons_prepend, heval]
          congr 1
          change (DAG.read (tables db st.graph) st.spoolOff).filter (test q) =
            DAG.read (tables db orig) r
          rw [hsp, hc]; rfl
        · intro k
          have hk : k + (st.shift + 1) = (k + st.shift) + 1 := by omega
          rw [hk]
          exact hsh k
        · exact hsp
      | exactCalc es =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalRoots_cons, evalRoots_cons_prepend, heval]
          congr 1
          change (DAG.read (tables db st.graph) st.spoolOff).map (project es) =
            DAG.read (tables db orig) r
          rw [hsp, hc]; rfl
        · intro k
          have hk : k + (st.shift + 1) = (k + st.shift) + 1 := by omega
          rw [hk]
          exact hsh k
        · exact hsp
      | residualCalc q es =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalRoots_cons, evalRoots_cons_prepend, heval]
          congr 1
          change ((DAG.read (tables db st.graph) st.spoolOff).filter (test q)).map (project es) =
            DAG.read (tables db orig) r
          rw [hsp, hc]; rfl
        · intro k
          have hk : k + (st.shift + 1) = (k + st.shift) + 1 := by omega
          rw [hk]
          exact hsh k
        · exact hsp

/-- #43 Partial domain sharing across roots that share a common conjunctive `domain` predicate
over `scan tbl`, leaving non-matching roots unchanged. -/
def partialDomainShare (tbl : String) (domain : Pred) (m : MultiRoot) : MultiRoot :=
  let matched := m.roots.filterMap (matchPartialDomain tbl domain m.graph)
  if matched.length < 2 then m
  else
    let shared : Graph := [.tableSpool 0, .filter domain 0, .scan tbl]
    let st := rewireDomainRoots tbl domain m.graph (shared ++ m.graph) 3 0 m.roots
    ⟨st.graph, st.roots⟩

theorem partialDomainShare_sound (tbl : String) (domain : Pred) (db : DB) (m : MultiRoot) :
    (partialDomainShare tbl domain m).eval db = m.eval db := by
  unfold partialDomainShare
  dsimp only
  split
  · rfl
  · let shared : Graph := [.tableSpool 0, .filter domain 0, .scan tbl]
    have hshift : ∀ k, DAG.read (tables db (shared ++ m.graph)) (k + 3) =
        DAG.read (tables db m.graph) k :=
      fun k => read_append db shared m.graph k
    have hspool : DAG.read (tables db (shared ++ m.graph)) 0 =
        (db tbl).filter (test domain) := rfl
    exact (rewireDomainRoots_spec db tbl domain m.graph (shared ++ m.graph) 3 0
      hshift hspool m.roots).1

/-- Certified `Pass` for #43: partial domain sharing across a `MultiRoot` DAG. -/
def partialDomainSharePass (tbl : String) (domain : Pred) : Pass where
  name := "storage.multiroot.partial-domain-sharing"
  run := partialDomainShare tbl domain
  preserves := partialDomainShare_sound tbl domain

/-! ## #44 Shared Runtime Filter Generation -/

/-- Algebraic soundness of semijoin runtime filtering for inner joins:
filtering probe `l` by `join .semi p l r` preserves `join .inner p l r` exactly. -/
theorem runtimeFilter_semi_inner (p : Pred) (l r : Table) :
    joinRows .inner p (joinRows .semi p l r) r = joinRows .inner p l r := by
  simp only [joinRows, limitRows, List.filter_flatMap, List.filter_map, Function.comp_def]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    cases h : r.filter (fun b => test p (a ++ b)) <;> simp [h, ih]

/-- Consumer shapes that can share a generated runtime filter over
`join .inner p (scan probeTbl) (scan buildTbl)`. -/
inductive RuntimeFilterConsumer where
  | directJoin
  | projectedJoin (es : List Expr)
  | filteredJoin (q : Pred)
  deriving Repr, DecidableEq

private def isInnerJoinScans (probeTbl buildTbl : String) (p : Pred)
    (g : Graph) (k : Nat) : Bool :=
  match prior g k with
  | .join .inner p' i j =>
    if p' == p then
      match prior g i, prior g j with
      | .scan pt, .scan bt => pt == probeTbl && bt == buildTbl
      | _, _ => false
    else false
  | _ => false

private theorem isInnerJoinScans_eval {probeTbl buildTbl : String} {p : Pred}
    {g : Graph} {k : Nat} (h : isInnerJoinScans probeTbl buildTbl p g k = true) (db : DB) :
    DAG.read (tables db g) k = joinRows .inner p (db probeTbl) (db buildTbl) := by
  unfold isInnerJoinScans at h
  cases hk : prior g k with
  | join kind p' i j =>
    simp only [hk] at h
    cases kind with
    | inner =>
      dsimp only at h
      split at h
      · next hp =>
        have hpeq : p' = p := eq_of_beq hp
        subst hpeq
        cases hi : prior g i with
        | scan pt =>
          simp only [hi] at h
          cases hj : prior g j with
          | scan bt =>
            simp only [hj, Bool.and_eq_true] at h
            have hpt : pt = probeTbl := eq_of_beq h.1
            have hbt : bt = buildTbl := eq_of_beq h.2
            subst hpt; subst hbt
            rw [← prior_exec db g k, hk]
            simp only [Node.exec]
            rw [← prior_exec db g i, hi, ← prior_exec db g j, hj]
            rfl
          | _ => simp [hj] at h
        | _ => simp [hi] at h
      · cases h
    | _ => simp at h
  | _ => simp [hk] at h

/-- Match a root `r` in `g` that consumes `join .inner p (scan probeTbl) (scan buildTbl)`
directly or under a projection / residual filter. -/
def matchRuntimeFilterConsumer (probeTbl buildTbl : String) (p : Pred)
    (g : Graph) (r : Nat) : Option RuntimeFilterConsumer :=
  if isInnerJoinScans probeTbl buildTbl p g r then
    some .directJoin
  else
    match prior g r with
    | .project es k =>
      if isInnerJoinScans probeTbl buildTbl p g k then some (.projectedJoin es) else none
    | .filter q k =>
      if isInnerJoinScans probeTbl buildTbl p g k then some (.filteredJoin q) else none
    | _ => none

theorem matchRuntimeFilterConsumer_eval {probeTbl buildTbl : String} {p : Pred}
    {g : Graph} {r : Nat} {c : RuntimeFilterConsumer}
    (h : matchRuntimeFilterConsumer probeTbl buildTbl p g r = some c) (db : DB) :
    let j := joinRows .inner p (db probeTbl) (db buildTbl)
    DAG.read (tables db g) r = match c with
      | .directJoin => j
      | .projectedJoin es => j.map (project es)
      | .filteredJoin q => j.filter (test q) := by
  unfold matchRuntimeFilterConsumer at h
  split at h
  · next his =>
    injection h with hc
    subst hc
    exact isInnerJoinScans_eval his db
  · cases hr : prior g r with
    | project es k =>
      simp only [hr] at h
      split at h
      · next his =>
        injection h with hc
        subst hc
        rw [← prior_exec db g r, hr]
        simp only [Node.exec]
        rw [isInnerJoinScans_eval his db]
      · cases h
    | filter q k =>
      simp only [hr] at h
      split at h
      · next his =>
        injection h with hc
        subst hc
        rw [← prior_exec db g r, hr]
        simp only [Node.exec]
        rw [isInnerJoinScans_eval his db]
      · cases h
    | _ => simp [hr] at h

private structure RFRewireState where
  graph : Graph
  roots : List Nat
  shift : Nat
  rfSpoolOff : Nat
  buildSpoolOff : Nat

private def rewireRuntimeFilterRoots (probeTbl buildTbl : String) (p : Pred)
    (orig base : Graph) (shift rfSpoolOff buildSpoolOff : Nat) : List Nat → RFRewireState
  | [] => ⟨base, [], shift, rfSpoolOff, buildSpoolOff⟩
  | r :: rs =>
    let st := rewireRuntimeFilterRoots probeTbl buildTbl p orig base
      shift rfSpoolOff buildSpoolOff rs
    match matchRuntimeFilterConsumer probeTbl buildTbl p orig r with
    | none =>
      ⟨st.graph, (r + st.shift) :: st.roots, st.shift, st.rfSpoolOff, st.buildSpoolOff⟩
    | some .directJoin =>
      ⟨.join .inner p st.rfSpoolOff st.buildSpoolOff :: st.graph,
       0 :: st.roots.map (· + 1),
       st.shift + 1,
       st.rfSpoolOff + 1,
       st.buildSpoolOff + 1⟩
    | some (.projectedJoin es) =>
      ⟨.project es 0 :: .join .inner p st.rfSpoolOff st.buildSpoolOff :: st.graph,
       0 :: st.roots.map (· + 2),
       st.shift + 2,
       st.rfSpoolOff + 2,
       st.buildSpoolOff + 2⟩
    | some (.filteredJoin q) =>
      ⟨.filter q 0 :: .join .inner p st.rfSpoolOff st.buildSpoolOff :: st.graph,
       0 :: st.roots.map (· + 2),
       st.shift + 2,
       st.rfSpoolOff + 2,
       st.buildSpoolOff + 2⟩

private theorem rewireRuntimeFilterRoots_spec (db : DB) (probeTbl buildTbl : String) (p : Pred)
    (orig base : Graph) (shift rfSpoolOff buildSpoolOff : Nat)
    (hshift : ∀ k, DAG.read (tables db base) (k + shift) = DAG.read (tables db orig) k)
    (hrf : DAG.read (tables db base) rfSpoolOff =
      joinRows .semi p (db probeTbl) (db buildTbl))
    (hbuild : DAG.read (tables db base) buildSpoolOff = db buildTbl)
    (roots : List Nat) :
    let st := rewireRuntimeFilterRoots probeTbl buildTbl p orig base
      shift rfSpoolOff buildSpoolOff roots
    evalRoots db st.graph st.roots = evalRoots db orig roots ∧
    (∀ k, DAG.read (tables db st.graph) (k + st.shift) = DAG.read (tables db orig) k) ∧
    DAG.read (tables db st.graph) st.rfSpoolOff =
      joinRows .semi p (db probeTbl) (db buildTbl) ∧
    DAG.read (tables db st.graph) st.buildSpoolOff = db buildTbl := by
  induction roots with
  | nil => exact ⟨rfl, hshift, hrf, hbuild⟩
  | cons r rs ih =>
    obtain ⟨heval, hsh, hrf', hbuild'⟩ := ih
    dsimp only [rewireRuntimeFilterRoots]
    set st := rewireRuntimeFilterRoots probeTbl buildTbl p orig base
      shift rfSpoolOff buildSpoolOff rs
    cases hm : matchRuntimeFilterConsumer probeTbl buildTbl p orig r with
    | none =>
      refine ⟨?_, hsh, hrf', hbuild'⟩
      simp only [evalRoots_cons, hsh r, heval]
    | some c =>
      have hc := matchRuntimeFilterConsumer_eval hm db
      cases c with
      | directJoin =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [evalRoots_cons, evalRoots_cons_prepend, heval]
          congr 1
          change joinRows .inner p
            (DAG.read (tables db st.graph) st.rfSpoolOff)
            (DAG.read (tables db st.graph) st.buildSpoolOff) = DAG.read (tables db orig) r
          rw [hrf', hbuild', runtimeFilter_semi_inner, hc]
        · intro k
          have hk : k + (st.shift + 1) = (k + st.shift) + 1 := by omega
          rw [hk]
          exact hsh k
        · exact hrf'
        · exact hbuild'
      | projectedJoin es =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [evalRoots_cons, evalRoots_two_prepend, heval]
          congr 1
          change (joinRows .inner p
            (DAG.read (tables db st.graph) st.rfSpoolOff)
            (DAG.read (tables db st.graph) st.buildSpoolOff)).map (project es) =
            DAG.read (tables db orig) r
          rw [hrf', hbuild', runtimeFilter_semi_inner, hc]
        · intro k
          have hk : k + (st.shift + 2) = (k + st.shift) + 2 := by omega
          rw [hk]
          exact hsh k
        · exact hrf'
        · exact hbuild'
      | filteredJoin q =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [evalRoots_cons, evalRoots_two_prepend, heval]
          congr 1
          change (joinRows .inner p
            (DAG.read (tables db st.graph) st.rfSpoolOff)
            (DAG.read (tables db st.graph) st.buildSpoolOff)).filter (test q) =
            DAG.read (tables db orig) r
          rw [hrf', hbuild', runtimeFilter_semi_inner, hc]
        · intro k
          have hk : k + (st.shift + 2) = (k + st.shift) + 2 := by omega
          rw [hk]
          exact hsh k
        · exact hrf'
        · exact hbuild'

/-- #44 Shared runtime filter generation across multiple roots probing `probeTbl` against
`buildTbl` under join predicate `p`. Materializes one shared semijoin runtime filter spool
`tableSpool (join .semi p (scan probeTbl) (scan buildTbl))` and one shared build spool
`tableSpool (scan buildTbl)`, and rewires all matching roots to read from them. -/
def sharedRuntimeFilterShare (probeTbl buildTbl : String) (p : Pred)
    (m : MultiRoot) : MultiRoot :=
  let matched := m.roots.filterMap (matchRuntimeFilterConsumer probeTbl buildTbl p m.graph)
  if matched.length < 2 then m
  else
    let shared : Graph :=
      [.tableSpool 0, .join .semi p 2 0, .tableSpool 0, .scan buildTbl, .scan probeTbl]
    let st := rewireRuntimeFilterRoots probeTbl buildTbl p m.graph
      (shared ++ m.graph) 5 0 2 m.roots
    ⟨st.graph, st.roots⟩

theorem sharedRuntimeFilterShare_sound (probeTbl buildTbl : String) (p : Pred)
    (db : DB) (m : MultiRoot) :
    (sharedRuntimeFilterShare probeTbl buildTbl p m).eval db = m.eval db := by
  unfold sharedRuntimeFilterShare
  dsimp only
  split
  · rfl
  · let shared : Graph :=
      [.tableSpool 0, .join .semi p 2 0, .tableSpool 0, .scan buildTbl, .scan probeTbl]
    have hshift : ∀ k, DAG.read (tables db (shared ++ m.graph)) (k + 5) =
        DAG.read (tables db m.graph) k :=
      fun k => read_append db shared m.graph k
    have hrf : DAG.read (tables db (shared ++ m.graph)) 0 =
        joinRows .semi p (db probeTbl) (db buildTbl) := rfl
    have hbuild : DAG.read (tables db (shared ++ m.graph)) 2 = db buildTbl := rfl
    exact (rewireRuntimeFilterRoots_spec db probeTbl buildTbl p m.graph
      (shared ++ m.graph) 5 0 2 hshift hrf hbuild m.roots).1

/-- Certified `Pass` for #44: shared runtime filter generation across a `MultiRoot` DAG. -/
def sharedRuntimeFilterPass (probeTbl buildTbl : String) (p : Pred) : Pass where
  name := "storage.multiroot.shared-runtime-filter"
  run := sharedRuntimeFilterShare probeTbl buildTbl p
  preserves := sharedRuntimeFilterShare_sound probeTbl buildTbl p

/-! ## #45 Shared Metadata Computation -/

/-- Deduplicate aggregate calls while preserving first-seen order. -/
def dedupAggCallsAux (seen : List AggCall) : List AggCall → List AggCall
  | [] => []
  | c :: cs =>
    if seen.contains c then dedupAggCallsAux seen cs
    else c :: dedupAggCallsAux (c :: seen) cs

/-- Union of all scalar metadata aggregate calls across multiple roots. -/
def unionAggCalls (css : List (List AggCall)) : List AggCall :=
  dedupAggCallsAux [] css.flatten

/-- Find the output column index of aggregate call `c` in `allCalls`. -/
def findAggCallIdx : List AggCall → AggCall → Option Nat
  | [], _ => none
  | x :: xs, c => if x == c then some 0 else (findAggCallIdx xs c).map Nat.succ

private theorem mem_dedupAggCallsAux (seen cs : List AggCall) {c : AggCall} (h : c ∈ cs) :
    c ∈ seen ∨ c ∈ dedupAggCallsAux seen cs := by
  induction cs generalizing seen with
  | nil => cases h
  | cons x xs ih =>
    simp only [dedupAggCallsAux]
    rcases List.mem_cons.mp h with rfl | hxs
    · by_cases hs : seen.contains c = true
      · left; exact List.mem_of_elem_eq_true hs
      · right; rw [if_neg hs]; exact List.mem_cons_self
    · by_cases hs : seen.contains x = true
      · rw [if_pos hs]
        exact ih seen hxs
      · rw [if_neg hs]
        rcases ih (x :: seen) hxs with hseen | hres
        · rcases List.mem_cons.mp hseen with rfl | hseen'
          · right; exact List.mem_cons_self
          · left; exact hseen'
        · right; exact List.mem_cons_of_mem _ hres

theorem mem_unionAggCalls {css : List (List AggCall)} {cs : List AggCall} {c : AggCall}
    (hcs : cs ∈ css) (hc : c ∈ cs) :
    c ∈ unionAggCalls css := by
  have hmem : c ∈ css.flatten := List.mem_flatten.mpr ⟨cs, hcs, hc⟩
  rcases mem_dedupAggCallsAux [] css.flatten hmem with hnil | hres
  · cases hnil
  · exact hres

private theorem findAggCallIdx_getElem? :
    ∀ (all : List AggCall) (c : AggCall) (k : Nat),
      findAggCallIdx all c = some k → all[k]? = some c
  | [], _, _, h => by cases h
  | x :: xs, c, k, h => by
    unfold findAggCallIdx at h
    by_cases hxc : (x == c) = true
    · simp only [hxc, ↓reduceIte, Option.some.injEq] at h
      subst h
      have heq : x = c := eq_of_beq hxc
      simp [heq]
    · simp only [hxc, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : findAggCallIdx xs c with
      | none => simp [hf] at h
      | some k' =>
        simp [hf] at h
        subst h
        exact findAggCallIdx_getElem? xs c k' hf

private theorem findAggCallIdx_of_mem :
    ∀ (all : List AggCall) {c : AggCall}, c ∈ all → ∃ k, findAggCallIdx all c = some k
  | [], _, h => by cases h
  | x :: xs, c, h => by
    unfold findAggCallIdx
    by_cases hxc : (x == c) = true
    · exact ⟨0, by simp [hxc]⟩
    · have hne : c ≠ x := fun heq => hxc (by subst heq; exact beq_self_eq_true _)
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hne
      · obtain ⟨k, hk⟩ := findAggCallIdx_of_mem xs hxs
        exact ⟨k + 1, by simp [hxc, hk]⟩

/-- Projection expressions selecting `cs` from a shared scalar summary row computed by `all`. -/
def projectAggCalls (all cs : List AggCall) : List Expr :=
  cs.map (fun c => .col ((findAggCallIdx all c).getD 0))

theorem project_shared_scalar_agg (all cs : List AggCall) (t : Table)
    (hsub : ∀ c ∈ cs, c ∈ all) :
    (Grouping.run { calls := all } t).map (project (projectAggCalls all cs)) =
      Grouping.run { calls := cs } t := by
  rw [scalarColumns, scalarColumns]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  unfold project projectAggCalls
  rw [List.map_map]
  apply List.map_congr_left
  intro c hc
  obtain ⟨k, hk⟩ := findAggCallIdx_of_mem all (hsub c hc)
  have hget : all[k]? = some c := findAggCallIdx_getElem? all c k hk
  simp [Function.comp_apply, hk, Expr.eval, Row.atCol, hget]

/-- Match a root `r` in `g` that computes a global scalar metadata aggregate
`aggregate { calls := cs } (scan tbl)` (no group keys, no grouping sets). -/
def matchScalarMetadataAgg (tbl : String) (g : Graph) (r : Nat) : Option (List AggCall) :=
  match prior g r with
  | .aggregate ⟨[], none, cs⟩ s =>
    match prior g s with
    | .scan t => if t == tbl then some cs else none
    | _ => none
  | _ => none

theorem matchScalarMetadataAgg_eval {tbl : String} {g : Graph} {r : Nat} {cs : List AggCall}
    (h : matchScalarMetadataAgg tbl g r = some cs) (db : DB) :
    DAG.read (tables db g) r = Grouping.run { calls := cs } (db tbl) := by
  unfold matchScalarMetadataAgg at h
  cases hr : prior g r with
  | aggregate spec s =>
    simp only [hr] at h
    cases spec with
    | mk keys gsets calls =>
      cases keys with
      | cons _ _ => simp at h
      | nil =>
        cases gsets with
        | some _ => simp at h
        | none =>
          dsimp only at h
          cases hs : prior g s with
          | scan t =>
            simp only [hs] at h
            split at h
            · next ht =>
              injection h with hcs
              subst hcs
              have hteq : t = tbl := eq_of_beq ht
              subst hteq
              rw [← prior_exec db g r, hr]
              simp only [Node.exec]
              rw [← prior_exec db g s, hs]
              rfl
            · cases h
          | _ => simp [hs] at h
  | _ => simp [hr] at h

/-- Collect scalar metadata aggregate call lists across all matching roots for `tbl`. -/
def collectMetadataAggCalls (tbl : String) (m : MultiRoot) : List (List AggCall) :=
  m.roots.filterMap (matchScalarMetadataAgg tbl m.graph)

private def rewireMetadataRoots (tbl : String) (allCalls : List AggCall)
    (orig base : Graph) (shift spoolOff : Nat) : List Nat → RewireState
  | [] => ⟨base, [], shift, spoolOff⟩
  | r :: rs =>
    let st := rewireMetadataRoots tbl allCalls orig base shift spoolOff rs
    match matchScalarMetadataAgg tbl orig r with
    | some cs =>
      ⟨.project (projectAggCalls allCalls cs) st.spoolOff :: st.graph,
       0 :: st.roots.map (· + 1),
       st.shift + 1,
       st.spoolOff + 1⟩
    | none =>
      ⟨st.graph,
       (r + st.shift) :: st.roots,
       st.shift,
       st.spoolOff⟩

private theorem rewireMetadataRoots_spec (db : DB) (tbl : String) (allCalls : List AggCall)
    (orig base : Graph) (shift spoolOff : Nat)
    (hshift : ∀ k, DAG.read (tables db base) (k + shift) = DAG.read (tables db orig) k)
    (hspool : DAG.read (tables db base) spoolOff = Grouping.run { calls := allCalls } (db tbl))
    (roots : List Nat)
    (hsub : ∀ r ∈ roots, ∀ cs, matchScalarMetadataAgg tbl orig r = some cs →
      ∀ c ∈ cs, c ∈ allCalls) :
    let st := rewireMetadataRoots tbl allCalls orig base shift spoolOff roots
    evalRoots db st.graph st.roots = evalRoots db orig roots ∧
    (∀ k, DAG.read (tables db st.graph) (k + st.shift) = DAG.read (tables db orig) k) ∧
    DAG.read (tables db st.graph) st.spoolOff = Grouping.run { calls := allCalls } (db tbl) := by
  induction roots with
  | nil => exact ⟨rfl, hshift, hspool⟩
  | cons r rs ih =>
    have hsub_rs : ∀ r' ∈ rs, ∀ cs, matchScalarMetadataAgg tbl orig r' = some cs →
        ∀ c ∈ cs, c ∈ allCalls :=
      fun r' hr' => hsub r' (List.mem_cons_of_mem r hr')
    obtain ⟨heval, hsh, hsp⟩ := ih hsub_rs
    dsimp only [rewireMetadataRoots]
    set st := rewireMetadataRoots tbl allCalls orig base shift spoolOff rs
    cases hm : matchScalarMetadataAgg tbl orig r with
    | none =>
      refine ⟨?_, hsh, hsp⟩
      simp only [evalRoots_cons, hsh r, heval]
    | some cs =>
      have hcsub : ∀ c ∈ cs, c ∈ allCalls := hsub r List.mem_cons_self cs hm
      refine ⟨?_, ?_, ?_⟩
      · simp only [evalRoots_cons, evalRoots_cons_prepend, heval]
        congr 1
        change (DAG.read (tables db st.graph) st.spoolOff).map
            (project (projectAggCalls allCalls cs)) = DAG.read (tables db orig) r
        rw [hsp, project_shared_scalar_agg allCalls cs (db tbl) hcsub,
          matchScalarMetadataAgg_eval hm db]
      · intro k
        have hk : k + (st.shift + 1) = (k + st.shift) + 1 := by omega
        rw [hk]
        exact hsh k
      · exact hsp

/-- #45a Shared IR-level metadata computation: consolidates all global scalar metadata
aggregates over `scan tbl` across roots in `m` into a single spooled multi-call aggregate
`tableSpool (aggregate { calls := allCalls } (scan tbl))` with per-root column projections. -/
def sharedMetadataAggShare (tbl : String) (m : MultiRoot) : MultiRoot :=
  let css := collectMetadataAggCalls tbl m
  let allCalls := unionAggCalls css
  if css.length < 2 then m
  else
    let shared : Graph := [.tableSpool 0, .aggregate { calls := allCalls } 0, .scan tbl]
    let st := rewireMetadataRoots tbl allCalls m.graph (shared ++ m.graph) 3 0 m.roots
    ⟨st.graph, st.roots⟩

theorem sharedMetadataAggShare_sound (tbl : String) (db : DB) (m : MultiRoot) :
    (sharedMetadataAggShare tbl m).eval db = m.eval db := by
  unfold sharedMetadataAggShare
  dsimp only
  split
  · rfl
  · let css := collectMetadataAggCalls tbl m
    let allCalls := unionAggCalls css
    let shared : Graph := [.tableSpool 0, .aggregate { calls := allCalls } 0, .scan tbl]
    have hshift : ∀ k, DAG.read (tables db (shared ++ m.graph)) (k + 3) =
        DAG.read (tables db m.graph) k :=
      fun k => read_append db shared m.graph k
    have hspool : DAG.read (tables db (shared ++ m.graph)) 0 =
        Grouping.run { calls := allCalls } (db tbl) := rfl
    have hsub : ∀ r ∈ m.roots, ∀ cs, matchScalarMetadataAgg tbl m.graph r = some cs →
        ∀ c ∈ cs, c ∈ allCalls := by
      intro r hr cs hm c hc
      have hcs : cs ∈ css := List.mem_filterMap.mpr ⟨r, hr, hm⟩
      exact mem_unionAggCalls hcs hc
    exact (rewireMetadataRoots_spec db tbl allCalls m.graph (shared ++ m.graph) 3 0
      hshift hspool m.roots hsub).1

/-- Certified `Pass` for #45a: shared scalar metadata aggregate computation across roots. -/
def sharedMetadataAggPass (tbl : String) : Pass where
  name := "storage.multiroot.shared-metadata-computation"
  run := sharedMetadataAggShare tbl
  preserves := sharedMetadataAggShare_sound tbl

/-- #45b Shared DAG-level metadata transfer: computes any bottom-up metadata `Transfer α`
(schema, cardinality bounds, row width, etc.) ONCE via `tabulate` over `m.graph` and serves
all output roots in `m.roots` from the shared table. -/
def sharedMultiRootMetadata {α : Type} [Inhabited α] (step : Transfer α)
    (m : MultiRoot) : List α :=
  let cache := tabulate step m.graph
  m.roots.map (DAG.read cache)

theorem sharedMultiRootMetadata_length {α : Type} [Inhabited α] (step : Transfer α)
    (m : MultiRoot) :
    (sharedMultiRootMetadata step m).length = m.roots.length := by
  simp [sharedMultiRootMetadata]

theorem sharedMultiRootMetadata_getElem? {α : Type} [Inhabited α] (step : Transfer α)
    (m : MultiRoot) (k : Nat) :
    (sharedMultiRootMetadata step m)[k]? =
      m.roots[k]?.map (DAG.read (tabulate step m.graph)) := by
  simp [sharedMultiRootMetadata]

theorem sharedMultiRootMetadata_appendNodes {α : Type} [Inhabited α] (step : Transfer α)
    (m : MultiRoot) (xs : Graph) :
    sharedMultiRootMetadata step (m.appendNodes xs) = sharedMultiRootMetadata step m := by
  unfold sharedMultiRootMetadata MultiRoot.appendNodes
  simp only [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  induction xs with
  | nil => simp
  | cons n xs ih =>
    have hadd : r + (n :: xs).length = (r + xs.length) + 1 := by simp; omega
    rw [hadd]
    simpa [tabulate, read_cons] using ih

theorem sharedMultiRootMetadata_sound {α : Type} [Inhabited α]
    (step : Transfer α) (R : α → Table → Prop)
    (base : R default [])
    (preserve : ∀ a b, (∀ i, R (a i) (b i)) → ∀ n db,
      R (step a n) (n.exec db b))
    (db : DB) (m : MultiRoot) :
    List.Forall₂ R (sharedMultiRootMetadata step m) (m.eval db) := by
  unfold sharedMultiRootMetadata MultiRoot.eval evalRoots
  induction m.roots with
  | nil => exact List.Forall₂.nil
  | cons r rs ih =>
    apply List.Forall₂.cons _ ih
    exact derive_related step (fun get n => n.exec db get) R base
      (fun a b h n => preserve a b h n db) m.graph r

/-! ## Unified Pipeline & Multi-Root Cost Accounting Guarantees -/

/-- Compose all multi-root storage sharing passes (#40–#45) for a target configuration. -/
def multiRootSharingPipeline (sources : Schemas) (tbl : String) (domain : Pred)
    (probeTbl buildTbl : String) (joinPred : Pred) : Pass where
  name := "storage.multiroot.sharing-pipeline"
  run m :=
    let m1 := consolidateMultiRootScans m
    let m2 := predicateUnionScanShare tbl m1
    let m3 := projectionUnionScanShare sources tbl m2
    let m4 := partialDomainShare tbl domain m3
    let m5 := sharedRuntimeFilterShare probeTbl buildTbl joinPred m4
    sharedMetadataAggShare tbl m5
  preserves db m := by
    dsimp only
    rw [sharedMetadataAggShare_sound, sharedRuntimeFilterShare_sound,
      partialDomainShare_sound, projectionUnionScanShare_sound,
      predicateUnionScanShare_sound, consolidateMultiRootScans_sound]

/-- Any multi-root DAG after sharing never incurs higher zero-overhead shared resources than
serial per-root recomputation. -/
theorem multiRootSharing_base_le_serial (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) :
    multiRootSharedResources s w sz .zero m ≤ multiRootSerialResources s w sz m :=
  multiRootSharedBase_le_serial s w sz m

/-- Consolidating `k + 1` identical roots on a shared head producer (e.g., a shared scan or
spool) incurs the exact same zero-overhead build cost as a single root, while serial
recomputation scales linearly by `k + 1`. -/
theorem multiRootSharedScan_buildOnce_vs_serial (s : Stats) (w : Weights) (sz : RowSizing)
    (k : Nat) (n : Node) (g : Graph) :
    multiRootSharedResources s w sz .zero ⟨n :: g, List.replicate (k + 1) 0⟩ =
      sharedResources s w sz .zero (n :: g) ∧
    multiRootSerialResources s w sz ⟨n :: g, List.replicate (k + 1) 0⟩ =
      (multiRootSerialResources s w sz ⟨n :: g, [0]⟩).repeatSerial (k + 1) :=
  ⟨multiRootSharedBase_replicate_root_zero_eq_single s w sz k n g,
   multiRootSerialResources_replicate_root s w sz (n :: g) (k + 1) 0⟩

/-- Producer materialization overhead for any shared scan or spool (`c ≥ 2` consumers)
is charged once, independent of the number of consumer roots. -/
theorem multiRootSharedSpool_materialization_once (ov : SharingOverhead) (out : Nat)
    (loc : ResourceVector) {c : Nat} (hc : 2 ≤ c) :
    (producerNodeResources ov out loc c).materialization =
      loc.materialization + out * ov.materializeBytesPerRow :=
  producerNodeResources_materialization_once ov out loc hc

end SummonDB.Rules.Storage
