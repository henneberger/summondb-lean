import SummonDB.Metadata.Evidence
import SummonDB.Optimizer.Pipeline.Optimize
import SummonDB.Optimizer.Result.Core
import SummonDB.Metadata.Cardinality
import SummonDB.Metadata.Cardinality.Bounds
import SummonDB.Metadata.Cardinality.ReverseTransfer
import SummonDB.Metadata.Cardinality.Deductions
import SummonDB.Metadata.Properties.NonNull
import SummonDB.Metadata.Schema.Inference
import SummonDB.Metadata.Schema.Soundness
import SummonDB.Rules.Aggregate.Deduplicate
import SummonDB.Rules.Projection.Compose
import SummonDB.Rules.Factorization.LeftJoinHistogram
import SummonDB.Rules.Join.SplitPred
import SummonDB.Rules.Aggregate.DimJoinPushdown
import SummonDB.Rules.Sort.TopKJoinPush
import SummonDB.Rules.Sort.Limit
import SummonDB.DAG.Compaction.Dense

/-!
# Snapshot-Scoped Conditional Optimization and Prepared-Plan Revalidation

Connects `EvidenceBundle` to the optimizer without weakening the unconditional
`OptimizationResult.sound` theorem:

1. `specializeWithEvidence` applies verified snapshot-scoped preprocessing rewrites:
   - **Bounded reverse-transfer filter-identity elimination** (`filterIdentityByBounds`)
     via `propagateBoundsWorklist 64` seeded from `ev.toTableBounds` and matching
     `ev.intermediate` bounds, eliminating `.filter p child` when `inBound.upper ≤ outBound.lower`.
   - **Uncorrelated `EXISTS` / `NOT EXISTS` resolution** (`uncorrelatedExistsExpansion`)
     over `.join .semi` / `.join .anti` using certified `cardBounds ev.toTableBounds`.
   - **Certified `NonNull` `COUNT(col) → COUNT(*)`** (`nonNullCountExpansion`) using
     `nonNullProperty ev.toTableConstraints`.
   - **Scan-free global `COUNT(*)`** over `.scan name` or `.project _ 0` over `.scan name`
     (returning one typed row even when `n = 0`).
   - **Redundant `LIMIT`/`FETCH`, `OFFSET`, and at-most-one `SORT` elimination** over
     certified base-scan bounds.
   - **Empty scan elimination** replacing certified-empty `.scan name` nodes with `.values cols []`.
   - **Opt-in `LeftJoinHistogram` factorization** when `ev.useExactCounts == true`.
   - **Dense compaction** removing dead scans left behind by specialization.
2. `specializeWithEvidence_sound` proves multi-root bag refinement under
   `db.Conforms sources ∧ ev.holds db`.
3. `ConditionalResult` runs the standard optimizer with `ev.toStatsOverride o.stats` on
   `specializeWithEvidence ev q.sources q.plan` and composes `specializeWithEvidence_sound`
   with `OptimizationResult.sound`.
4. `ConditionalPreparedPlan` pairs the specialized conditional result with an unconditional
   `fallback : OptimizationResult o q` and dispatches via `ev.revalidates live`.
-/

namespace SummonDB
open DAG Optimizer

/-! ## 1. Exact Conditional DAG Expansions -/

/-- Node-level rewrite whose replacement preserves exact table equality (`=`) on every
    database satisfying precondition `P`. Unlike `ConditionalBagExpansion`, this lifts
    soundly across ALL operators including order-sensitive `sort`/`limit`/`window` nodes. -/
structure ConditionalExpansion (P : DB → Prop) where
  apply : Graph → Node → Replacement
  sound : ∀ db, P db → ∀ g n, (apply g n).result db g = n.exec db (read (tables db g))

namespace ConditionalExpansion

/-- Bottom-up graph rebuild using a conditional exact expansion. -/
def rebuildGraph {P : DB → Prop} (r : ConditionalExpansion P) (atId : Option Nat) :
    Graph → Rebuild
  | [] => ⟨[], id⟩
  | n :: g =>
    let b := r.rebuildGraph atId g
    let node := n.mapRefs b.translate
    b.prepend (if atId.all (· == g.length) then r.apply b.graph node else .keep node)

theorem correct {P : DB → Prop} (r : ConditionalExpansion P)
    (db : DB) (hP : P db) (atId : Option Nat) (g : Graph) (i : Nat) :
    let b := r.rebuildGraph atId g
    read (tables db b.graph) (b.translate i) = read (tables db g) i := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    let b := r.rebuildGraph atId g
    let node := n.mapRefs b.translate
    let a := if atId.all (· == g.length) then r.apply b.graph node else Replacement.keep node
    cases i with
    | succ i =>
      exact (read_append db a.nodes b.graph (b.translate i)).trans (ih i)
    | zero =>
      change a.result db b.graph = n.exec db (read (tables db g))
      have h : a.result db b.graph = node.exec db (read (tables db b.graph)) := by
        unfold a
        split
        · exact r.sound db hP _ _
        · rfl
      rw [h]
      unfold node
      rw [mapRefs_exec]
      exact exec_congr _ _ _ _ (fun j _ => ih j)

/-- Rebuild a `MultiRoot` with a `ConditionalExpansion`. -/
def rebuild {P : DB → Prop} (r : ConditionalExpansion P) (atId : Option Nat) (m : MultiRoot) :
    MultiRoot :=
  let b := r.rebuildGraph atId m.graph
  ⟨b.graph, m.roots.map b.translate⟩

theorem rebuild_refines_exact {P : DB → Prop} (r : ConditionalExpansion P)
    (atId : Option Nat) (m : MultiRoot) :
    Refines P .exact (r.rebuild atId m) m := by
  refine Refines.of_roots_rel (by simp [rebuild]) fun k ha hb db hP => ?_
  simp only [rebuild, List.getElem_map]
  exact r.correct db hP atId m.graph m.roots[k]

theorem rebuild_refines_bag {P : DB → Prop} (r : ConditionalExpansion P)
    (atId : Option Nat) (m : MultiRoot) :
    Refines P .bag (r.rebuild atId m) m :=
  Refines.of_exact .bag (r.rebuild_refines_exact atId m)

end ConditionalExpansion

/-! ## 2. Verified Snapshot-Scoped Preprocessing Rewrites -/

/-- Canonical global `COUNT(*)` grouping specification. -/
def globalCountSpec : Grouping :=
  { keys := []
    sets := none
    calls := [{ fn := .count, distinct := false, filter := .const true, order := [] }] }

private theorem globalCountSpec_run (t : Table) :
    globalCountSpec.run t = [[.scalar (.num (t.length : ℚ))]] := by
  simp [globalCountSpec, Grouping.run, project, AggCall.run, orderRows, test, Pred.eval,
    Truth.accept, Aggregate.eval, SummonDB.count, Cell.num]

private theorem orderRows_eq_of_length_le_one (keys : List SortKey) (t : Table)
    (h : t.length ≤ 1) :
    orderRows keys t = t := by
  cases t with
  | nil => simp [orderRows]
  | cons a xs =>
    cases xs with
    | nil => simp [orderRows]
    | cons _ _ => simp at h

private theorem limitRows_nil (fetch : Option Nat) : limitRows fetch [] = [] := by
  cases fetch <;> simp [limitRows]

private theorem joinRows_semi_of_true_nonEmpty {p : Pred} {L R : Table}
    (hp : p.staticStatus.isTrue = true) (hR : R ≠ []) :
    joinRows .semi p L R none = L := by
  have hfilt : ∀ a : Row, R.filter (fun b => test p (a ++ b)) = R := fun a =>
    List.filter_eq_self.mpr fun b _ => Pred.test_of_alwaysTrue hp (a ++ b)
  have hne : (!R.isEmpty) = true := by
    cases R with
    | nil => exact absurd rfl hR
    | cons _ _ => rfl
  simp only [joinRows, limitRows, hfilt, hne]
  exact List.filter_eq_self.mpr fun _ _ => rfl

private theorem joinRows_semi_of_empty (p : Pred) (L : Table) :
    joinRows .semi p L [] none = [] := by
  simp [joinRows, limitRows]

private theorem joinRows_anti_of_empty (p : Pred) (L : Table) :
    joinRows .anti p L [] none = L := by
  simp only [joinRows, limitRows, List.filter_nil, List.isEmpty_nil]
  exact List.filter_eq_self.mpr fun _ _ => rfl

private theorem joinRows_anti_of_true_nonEmpty {p : Pred} {L R : Table}
    (hp : p.staticStatus.isTrue = true) (hR : R ≠ []) :
    joinRows .anti p L R none = [] := by
  have hfilt : ∀ a : Row, R.filter (fun b => test p (a ++ b)) = R := fun a =>
    List.filter_eq_self.mpr fun b _ => Pred.test_of_alwaysTrue hp (a ++ b)
  have hemp : R.isEmpty = false := by
    cases R with
    | nil => exact absurd rfl hR
    | cons _ _ => rfl
  simp [joinRows, limitRows, hfilt, hemp]

/-- Certified `NonNull` `COUNT(col) → COUNT(*)` expansion:
    Uses `nonNullProperty ev.toTableConstraints` to rewrite non-distinct `COUNT(col c)`
    to `COUNT(*)` whenever `c` is certified non-null on the aggregate input. -/
def nonNullCountExpansion (ev : EvidenceBundle) : ConditionalExpansion ev.holds where
  apply g n :=
    match n with
    | .aggregate spec i =>
      let nn := read (tabulate (nonNullProperty ev.toTableConstraints).derive g) i
      let spec' := rewriteNonNullCountGrouping nn spec
      if spec' == spec then .keep n else .keep (.aggregate spec' i)
    | _ => .keep n
  sound := by
    intro db hev g n
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · rfl
      · have hnn : (read (tabulate (nonNullProperty ev.toTableConstraints).derive g) i).holds
            (read (tables db g) i) :=
          (nonNullProperty ev.toTableConstraints).correct db (ev.toTableConstraints_holds hev) g i
        exact rewriteNonNullCountGrouping_sound _ spec _ hnn
    | _ => rfl

/-- Uncorrelated `EXISTS` / `NOT EXISTS` resolution via `ev.toTableBounds`:
    - On `.join .semi p l r`:
      - If `p` is statically true (e.g. `.const true`) and `bR.isNonEmpty`, replace with `l`.
      - If `bR.isEmpty` and `outCols` is known via `sources`, replace with `.values outCols []`.
    - Dually on `.join .anti p l r`:
      - If `bR.isEmpty`, replace with `l`.
      - If `p` is statically true and `bR.isNonEmpty` and `outCols` is known via `sources`,
        replace with `.values outCols []`. -/
def uncorrelatedExistsExpansion (ev : EvidenceBundle) (sources : Schemas) :
    ConditionalExpansion ev.holds where
  apply g n :=
    match n with
    | .join .semi p l r =>
      let bR := read (cardBounds ev.toTableBounds g) r
      if p.staticStatus.isTrue && bR.isNonEmpty then
        .bypass l
      else if bR.isEmpty then
        match read (tabulate (Node.schema sources) g) l with
        | some outCols => .keep (.values outCols [])
        | none => .keep n
      else .keep n
    | .join .anti p l r =>
      let bR := read (cardBounds ev.toTableBounds g) r
      if bR.isEmpty then
        .bypass l
      else if p.staticStatus.isTrue && bR.isNonEmpty then
        match read (tabulate (Node.schema sources) g) l with
        | some outCols => .keep (.values outCols [])
        | none => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db hev g n
    cases n with
    | join k p l r =>
      cases k with
      | semi =>
        dsimp only
        have hbR : (read (cardBounds ev.toTableBounds g) r).holds (read (tables db g) r) :=
          cardBounds_sound ev.toTableBounds db (ev.toTableBounds_holds hev) g r
        split
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          have hRne : read (tables db g) r ≠ [] :=
            CardBound.ne_nil_of_isNonEmpty hcond.2 hbR
          exact (joinRows_semi_of_true_nonEmpty hcond.1 hRne).symm
        · split
          · next hemp =>
            cases read (tabulate (Node.schema sources) g) l with
            | none => rfl
            | some outCols =>
              have hRnil : read (tables db g) r = [] :=
                CardBound.eq_nil_of_isEmpty hemp hbR
              change [] = joinRows .semi p (read (tables db g) l) (read (tables db g) r) none
              rw [hRnil, joinRows_semi_of_empty]
          · rfl
      | anti =>
        dsimp only
        have hbR : (read (cardBounds ev.toTableBounds g) r).holds (read (tables db g) r) :=
          cardBounds_sound ev.toTableBounds db (ev.toTableBounds_holds hev) g r
        split
        · next hemp =>
          have hRnil : read (tables db g) r = [] :=
            CardBound.eq_nil_of_isEmpty hemp hbR
          change read (tables db g) l =
            joinRows .anti p (read (tables db g) l) (read (tables db g) r) none
          rw [hRnil, joinRows_anti_of_empty]
        · split
          · next hcond =>
            simp only [Bool.and_eq_true] at hcond
            cases read (tabulate (Node.schema sources) g) l with
            | none => rfl
            | some outCols =>
              have hRne : read (tables db g) r ≠ [] :=
                CardBound.ne_nil_of_isNonEmpty hcond.2 hbR
              change [] = joinRows .anti p (read (tables db g) l) (read (tables db g) r) none
              rw [joinRows_anti_of_true_nonEmpty hcond.1 hRne]
          · rfl
      | inner | left _ | right _ | full _ _ => rfl
    | _ => rfl

/-- Seed initial `(nodeIndex, CardBound)` facts for `g` from `ev.toTableBounds` (for every
    `.scan name` node) and every matching `IntermediateEvidence` entry in `ev.intermediate`. -/
def initBoundsForGraph (ev : EvidenceBundle) (g : Graph) : List (Nat × CardBound) :=
  let scanSeeds : List (Nat × CardBound) :=
    (List.range g.length).filterMap fun p =>
      match (g[p]? : Option Node) with
      | some (.scan name) => some (p, ev.toTableBounds name)
      | _ => none
  let interSeeds : List (Nat × CardBound) :=
    (List.range g.length).flatMap fun p =>
      let sub := g.drop p
      ev.intermediate.filterMap fun ie =>
        if ie.subplan.graph == sub then
          match ie.subplan.roots with
          | r :: _ => some (p + r, ie.bound)
          | [] => none
        else none
  scanSeeds ++ interSeeds

private theorem tables_drop (db : DB) (g : Graph) (p : Nat) :
    tables db (g.drop p) = (tables db g).drop p := by
  induction g generalizing p with
  | nil => simp [tables, tabulate]
  | cons n gs ih =>
    cases p with
    | zero => rfl
    | succ k => simpa [tables_cons] using ih k

private theorem read_tables_drop (db : DB) (g : Graph) (p r : Nat) :
    read (tables db (g.drop p)) r = read (tables db g) (p + r) := by
  rw [tables_drop]
  simp [DAG.read, List.getElem?_drop]

private theorem read_tables_scan (db : DB) (g : Graph) {p : Nat} {name : String}
    (h : g[p]? = some (.scan name)) :
    read (tables db g) p = db name := by
  have hlt : p < g.length := (List.getElem?_eq_some_iff.mp h).1
  have hval : g[p] = .scan name := (List.getElem?_eq_some_iff.mp h).2
  have hdrop : g.drop p = .scan name :: g.drop (p + 1) := by
    rw [List.drop_eq_getElem_cons hlt, hval]
  have h0 : read (tables db (g.drop p)) 0 = read (tables db g) p := by
    simpa using read_tables_drop db g p 0
  rw [← h0, hdrop]
  rfl

private theorem initBoundsForGraph_holds (ev : EvidenceBundle) (g : Graph) (db : DB)
    (hev : ev.holds db) :
    ∀ p b, (p, b) ∈ initBoundsForGraph ev g → b.holds (read (tables db g) p) := by
  intro p b hmem
  unfold initBoundsForGraph at hmem
  rcases List.mem_append.mp hmem with hscan | hinter
  · rcases List.mem_filterMap.mp hscan with ⟨idx, _, hsome⟩
    cases hget : g[idx]? with
    | none => simp [hget] at hsome
    | some n =>
      cases n with
      | scan name =>
        simp only [hget, Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        rw [read_tables_scan db g hget]
        exact ev.toTableBounds_holds hev name
      | _ => simp [hget] at hsome
  · rcases List.mem_flatMap.mp hinter with ⟨idx, _, hfm⟩
    rcases List.mem_filterMap.mp hfm with ⟨ie, hie, hsome⟩
    split at hsome
    · next hgeq =>
      have hg : ie.subplan.graph = g.drop idx := beq_iff_eq.mp hgeq
      cases hroots : ie.subplan.roots with
      | nil => simp [hroots] at hsome
      | cons r rs =>
        simp only [hroots, Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        have hhead : (ie.subplan.eval db).head? = some (read (tables db g) (idx + r)) := by
          unfold MultiRoot.eval evalRoots
          rw [hg, hroots]
          simp [read_tables_drop]
        exact hev.2.1 ie hie _ hhead
    · cases hsome

private def filterIdentityRebuild : Graph → List CardBound → Rebuild
  | [], _ => ⟨[], id⟩
  | n :: gs, [] =>
    let b := filterIdentityRebuild gs []
    b.prepend (.keep (n.mapRefs b.translate))
  | n :: gs, bOut :: bsTail =>
    let b := filterIdentityRebuild gs bsTail
    let node := n.mapRefs b.translate
    let rep : Replacement :=
      match n with
      | .filter _ child =>
        let bIn := read bsTail child
        if bIn.upper.any (· ≤ bOut.lower) then .bypass (b.translate child)
        else .keep node
      | _ => .keep node
    b.prepend rep

private theorem filterIdentityRebuild_correct (db : DB) (g : Graph) (bs : List CardBound)
    (hbs : ∀ i, (read bs i).holds (read (tables db g) i)) (i : Nat) :
    let b := filterIdentityRebuild g bs
    read (tables db b.graph) (b.translate i) = read (tables db g) i := by
  induction g generalizing bs i with
  | nil => rfl
  | cons n gs ih =>
    cases bs with
    | nil =>
      let b := filterIdentityRebuild gs []
      have ih' : ∀ j, read (tables db b.graph) (b.translate j) = read (tables db gs) j :=
        fun j => ih [] (fun _ => CardBound.holds_default _) j
      cases i with
      | succ j =>
        exact (read_append db [n.mapRefs b.translate] b.graph (b.translate j)).trans (ih' j)
      | zero =>
        change (n.mapRefs b.translate).exec db (read (tables db b.graph)) =
          n.exec db (read (tables db gs))
        rw [mapRefs_exec]
        exact exec_congr _ _ _ _ (fun j _ => ih' j)
    | cons bOut bsTail =>
      let b := filterIdentityRebuild gs bsTail
      let node := n.mapRefs b.translate
      have ih' : ∀ j, read (tables db b.graph) (b.translate j) = read (tables db gs) j :=
        fun j => ih bsTail (fun k => hbs (k + 1)) j
      cases i with
      | succ j =>
        dsimp only [filterIdentityRebuild]
        exact (read_append db _ b.graph (b.translate j)).trans (ih' j)
      | zero =>
        have hkeep : ∀ (m : Node),
            read (tables db ((b.prepend (.keep (m.mapRefs b.translate))).graph))
              ((b.prepend (.keep (m.mapRefs b.translate))).translate 0) =
            read (tables db (m :: gs)) 0 := by
          intro m
          change (m.mapRefs b.translate).exec db (read (tables db b.graph)) =
            m.exec db (read (tables db gs))
          rw [mapRefs_exec]
          exact exec_congr _ _ _ _ (fun j _ => ih' j)
        cases n with
        | filter p child =>
          dsimp only [filterIdentityRebuild]
          split
          · next hge =>
            have hbOut : bOut.holds ((read (tables db gs) child).filter (test p)) := hbs 0
            have hbIn : (read bsTail child).holds (read (tables db gs) child) := hbs (child + 1)
            cases hu : (read bsTail child).upper with
            | none => simp [hu] at hge
            | some u =>
              simp only [hu, Option.any_some, decide_eq_true_eq] at hge
              have hle : ((read (tables db gs) child).filter (test p)).length ≤
                  (read (tables db gs) child).length := List.length_filter_le _ _
              have hlo : u ≤ ((read (tables db gs) child).filter (test p)).length :=
                Nat.le_trans hge hbOut.1
              have hhi : (read (tables db gs) child).length ≤ u := hbIn.2 u hu
              have hfilt : (read (tables db gs) child).filter (test p) =
                  read (tables db gs) child :=
                filter_eq_self_of_length_eq (by omega)
              change read (tables db b.graph) (b.translate child) =
                (read (tables db gs) child).filter (test p)
              rw [ih' child, hfilt]
          · exact hkeep (.filter p child)
        | _ => exact hkeep _

/-- Bounded forward + reverse cardinality worklist propagation followed by filter-identity
    elimination: replaces any `.filter p child` node whose propagated `inBound.upper ≤ outBound.lower`
    directly with `child` via `filter_eq_self_of_length_eq`. -/
def filterIdentityByBounds (ev : EvidenceBundle) (plan : MultiRoot) : MultiRoot :=
  let init := initBoundsForGraph ev plan.graph
  match propagateBoundsWorklist 64 plan.graph init with
  | none => plan
  | some bs =>
    let b := filterIdentityRebuild plan.graph bs
    ⟨b.graph, plan.roots.map b.translate⟩

theorem filterIdentityByBounds_refines_exact (ev : EvidenceBundle) (plan : MultiRoot) :
    Refines ev.holds .exact (filterIdentityByBounds ev plan) plan := by
  unfold filterIdentityByBounds
  dsimp only
  cases hprop : propagateBoundsWorklist 64 plan.graph (initBoundsForGraph ev plan.graph) with
  | none =>
    simp only
    exact Refines.refl _ _ _
  | some bs =>
    simp only
    refine Refines.of_roots_rel (by simp) fun k ha hb db hev => ?_
    simp only [List.getElem_map]
    have hinit := initBoundsForGraph_holds ev plan.graph db hev
    have ⟨_, hholds⟩ := propagateBoundsWorklist_sound 64 plan.graph _ db hinit hprop
    exact filterIdentityRebuild_correct db plan.graph bs hholds plan.roots[k]

theorem filterIdentityByBounds_refines_bag (ev : EvidenceBundle) (plan : MultiRoot) :
    Refines ev.holds .bag (filterIdentityByBounds ev plan) plan :=
  Refines.of_exact .bag (filterIdentityByBounds_refines_exact ev plan)

/-- (a) Scan-free global `COUNT(*)` expansion:
    Rewrites `.aggregate globalCountSpec i` directly to `.values [.number] [[.scalar (.num n)]]`
    when `i` is `.scan name` (or `.project _ j` over `.scan name`) and `ev` certifies exact
    row count `n` for `name`. Returns one typed row even when `n = 0`. -/
def countStarExpansion (ev : EvidenceBundle) : ConditionalExpansion ev.holds where
  apply g n :=
    match n with
    | .aggregate spec i =>
      if spec == globalCountSpec then
        let scanName? : Option String :=
          match prior g i with
          | .scan name => some name
          | .project _ j =>
            match prior g j with
            | .scan name => some name
            | _ => none
          | _ => none
        match scanName? with
        | some name =>
          match ev.certifiedExactCount name with
          | some cnt => .keep (.values [.number] [[.scalar (.num (cnt : ℚ))]])
          | none => .keep n
        | none => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db hev g n
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · next hspec =>
        have hspecEq : spec = globalCountSpec := beq_iff_eq.mp hspec
        subst hspecEq
        have hpriorI : read (tables db g) i = (prior g i).exec db (read (tables db g)) :=
          (prior_exec db g i).symm
        cases hpI : prior g i with
        | scan name =>
          rw [hpI] at hpriorI
          dsimp only
          cases hcnt : ev.certifiedExactCount name with
          | none => rfl
          | some cnt =>
            have hlen : (db name).length = cnt := ev.certifiedExactCount_holds hev hcnt
            change [[.scalar (.num (cnt : ℚ))]] = globalCountSpec.run (read (tables db g) i)
            rw [hpriorI, Node.exec, globalCountSpec_run, hlen]
        | project es j =>
          rw [hpI] at hpriorI
          dsimp only
          have hpriorJ : read (tables db g) j = (prior g j).exec db (read (tables db g)) :=
            (prior_exec db g j).symm
          cases hpJ : prior g j with
          | scan name =>
            rw [hpJ] at hpriorJ
            dsimp only
            cases hcnt : ev.certifiedExactCount name with
            | none => rfl
            | some cnt =>
              have hlen : (db name).length = cnt := ev.certifiedExactCount_holds hev hcnt
              change [[.scalar (.num (cnt : ℚ))]] = globalCountSpec.run (read (tables db g) i)
              rw [hpriorI, Node.exec, hpriorJ, Node.exec, globalCountSpec_run, List.length_map, hlen]
          | _ => rfl
        | _ => rfl
      · rfl
    | _ => rfl

/-- (b) Empty scan elimination:
    Rewrites `.scan name` to `.values cols []` when `ev` certifies `name` is empty
    (`exactCount = some 0` or `bound.isEmpty`) and `sources name = some cols`. -/
def emptyScanExpansion (ev : EvidenceBundle) (sources : Schemas) :
    ConditionalExpansion ev.holds where
  apply _ n :=
    match n with
    | .scan name =>
      if ev.toExactRowCounts.rowCount name == some 0 || (ev.toTableBounds name).isEmpty then
        match sources name with
        | some cols => .keep (.values cols [])
        | none => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db hev g n
    cases n with
    | scan name =>
      dsimp only
      split
      · next hemp =>
        cases hsrc : sources name with
        | none => rfl
        | some cols =>
          change [] = db name
          simp only [Bool.or_eq_true, beq_iff_eq] at hemp
          rcases hemp with hex | hbd
          · have hlen : (db name).length = 0 := ev.toExactRowCounts_holds hev name 0 hex
            exact (List.eq_nil_of_length_eq_zero hlen).symm
          · exact (CardBound.eq_nil_of_isEmpty hbd (ev.toTableBounds_holds hev name)).symm
      · rfl
    | _ => rfl

/-- (c) Redundant `LIMIT`/`FETCH`, `OFFSET`, and at-most-one `SORT` elimination over base scans:
    - If `bound.upper.any (· ≤ off)` and `sources name = some cols`, rewrite to `.values cols []`.
    - If `off == 0` and `fetch.any (fun f => bound.upper.any (· ≤ f))`, drop redundant `fetch`
      (and also drop `.sort` when `bound.atMostOne`).
    - If `off == 0` and `fetch.isNone` and `bound.atMostOne`, drop redundant `.sort`. -/
def sortLimitExpansion (ev : EvidenceBundle) (sources : Schemas) :
    ConditionalExpansion ev.holds where
  apply g n :=
    match n with
    | .sort keys off fetch i =>
      let bound := read (cardBounds ev.toTableBounds g) i
      if bound.upper.any (· ≤ off) then
        match read (tabulate (Node.schema sources) g) i with
        | some cols => .keep (.values cols [])
        | none => .keep n
      else if off == 0 then
        match fetch with
        | some f =>
          if bound.upper.any (· ≤ f) then
            if bound.atMostOne then .bypass i
            else .keep (.sort keys 0 none i)
          else .keep n
        | none =>
          if bound.atMostOne then .bypass i
          else .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db hev g n
    cases n with
    | sort keys off fetch i =>
      dsimp only
      have hbound : (read (cardBounds ev.toTableBounds g) i).holds (read (tables db g) i) :=
        cardBounds_sound ev.toTableBounds db (ev.toTableBounds_holds hev) g i
      split
      · next hoff =>
        cases read (tabulate (Node.schema sources) g) i with
        | none => rfl
        | some cols =>
          cases hu : (read (cardBounds ev.toTableBounds g) i).upper with
          | none => simp [hu] at hoff
          | some u =>
            simp only [hu, Option.any_some, decide_eq_true_eq] at hoff
            have hlen : (orderRows keys (read (tables db g) i)).length ≤ off := by
              have hperm := (orderRows_perm keys (read (tables db g) i)).length_eq
              have hle := hbound.2 u hu
              omega
            change [] = limitRows fetch ((orderRows keys (read (tables db g) i)).drop off)
            rw [List.drop_eq_nil_of_le hlen, limitRows_nil]
      · split
        · next hzero =>
          have ho : off = 0 := beq_iff_eq.mp hzero
          subst ho
          cases fetch with
          | some f =>
            dsimp only
            split
            · next hf =>
              cases hu : (read (cardBounds ev.toTableBounds g) i).upper with
              | none => simp [hu] at hf
              | some u =>
                simp only [hu, Option.any_some, decide_eq_true_eq] at hf
                have hle_u : (read (tables db g) i).length ≤ u := hbound.2 u hu
                have htake :
                    (orderRows keys (read (tables db g) i)).take f =
                      orderRows keys (read (tables db g) i) := by
                  apply List.take_of_length_le
                  rw [(orderRows_perm keys (read (tables db g) i)).length_eq]
                  omega
                split
                · next h1 =>
                  have hle1 : (read (tables db g) i).length ≤ 1 :=
                    CardBound.length_le_one_of_atMostOne h1 hbound
                  change read (tables db g) i =
                    limitRows (some f) ((orderRows keys (read (tables db g) i)).drop 0)
                  rw [List.drop_zero, limitRows, htake,
                    orderRows_eq_of_length_le_one keys (read (tables db g) i) hle1]
                · change limitRows none ((orderRows keys (read (tables db g) i)).drop 0) =
                    limitRows (some f) ((orderRows keys (read (tables db g) i)).drop 0)
                  rw [List.drop_zero, limitRows, limitRows, htake]
            · rfl
          | none =>
            dsimp only
            split
            · next h1 =>
              have hle1 : (read (tables db g) i).length ≤ 1 :=
                CardBound.length_le_one_of_atMostOne h1 hbound
              change read (tables db g) i =
                limitRows none ((orderRows keys (read (tables db g) i)).drop 0)
              rw [List.drop_zero, limitRows,
                orderRows_eq_of_length_le_one keys (read (tables db g) i) hle1]
            · rfl
        · rfl
    | _ => rfl

/-- Certified identity-projection elimination:
    Replaces `.project es i` with `.bypass i` whenever `Node.schema sources` infers
    schema `s` for `i` and `es == (List.range s.length).map Expr.col`.
    Preserve a width witness for join enumeration when the child has no
    structural width, including filters pushed directly onto a scan. -/
def identityProjectExpansion (sources : Schemas) :
    ConditionalExpansion (fun db => db.Conforms sources) where
  apply g n :=
    match n with
    | .project es i =>
      match read (tabulate rowWidthProperty.derive g) i with
      | none => .keep n
      | some _ =>
        match read (tabulate (Node.schema sources) g) i with
        | some s =>
          if es == (List.range s.length).map Expr.col then .bypass i else .keep n
        | none => .keep n
    | _ => .keep n
  sound := by
    intro db hdb g n
    cases n with
    | project es i =>
      dsimp only
      cases read (tabulate rowWidthProperty.derive g) i with
      | none => rfl
      | some _ =>
        cases hs : read (tabulate (Node.schema sources) g) i with
      | none => rfl
      | some s =>
        dsimp only
        split
        · next heq =>
          have hes : es = (List.range s.length).map Expr.col := beq_iff_eq.mp heq
          subst hes
          have hconf : (read (tables db g) i).Conforms s :=
            schemaProperty_correct hdb g i hs
          change read (tables db g) i =
            (read (tables db g) i).map (project ((List.range s.length).map Expr.col))
          symm
          have hid : ∀ r ∈ read (tables db g) i,
              project ((List.range s.length).map Expr.col) r = r := by
            intro r hr
            have hacc := List.all_eq_true.mp hconf r hr
            simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at hacc
            apply List.ext_getElem
            · simp [project, hacc.1]
            · intro idx hi1 hi2
              simp only [project, List.length_map, List.length_range] at hi1
              simp [project, Expr.eval, Row.atCol, List.getElem?_eq_getElem hi2]
          simpa using List.map_congr_left (g := id) hid
        · rfl
    | _ => rfl

/-- Build the `LeftJoinHistogramConfig` wired from `ev` and `sources`. -/
def EvidenceBundle.toLeftJoinHistogramConfig (ev : EvidenceBundle) (sources : Schemas) :
    Factorization.LeftJoinHistogram.LeftJoinHistogramConfig where
  sources := sources
  constraints := ev.toTableConstraints
  foreignKeys := ev.fks
  exactCounts := ev.toExactRowCounts
  useExactCounts := ev.useExactCounts
  -- A constraint-only catalog supplies no snapshot counts. In exact-count
  -- mode use the certified COUNT(*) branch, never an estimated row count.
  allowDynamicLeftCount := ev.base.isEmpty

theorem EvidenceBundle.toLeftJoinHistogramConfig_holds {ev : EvidenceBundle}
    {sources : Schemas} {db : DB} (h : db.Conforms sources ∧ ev.holds db) :
    (ev.toLeftJoinHistogramConfig sources).holds db :=
  ⟨h.1, ev.toTableConstraints_holds h.2, ev.fks_holds h.2, ev.toExactRowCounts_holds h.2⟩

/-- Certified opt-in Rule E (`TopK(R ⋈ S) → TopK(TopK(R ⋉ S) ⋈ S)`) conditional exact expansion.
    Requires no foreign-key completeness, is guarded against looping, and only fires when `S`
    carries payload columns beyond the join keys referenced in `p`. -/
def topKSemiEligibilityExpansion (sources : Schemas) :
    ConditionalExpansion (fun db => db.Conforms sources) where
  apply := Rules.Sort.TopKJoinPush.topKSemiEligibilityApply sources
  sound := Rules.Sort.TopKJoinPush.topKSemiEligibilityApply_sound sources

private theorem pass_refines_bag (pass : Pass) (P : DB → Prop) (m : MultiRoot) :
    Refines P .bag (pass.run m) m := by
  have heq : ∀ db, (pass.run m).eval db = m.eval db :=
    fun db => pass.preserves db m
  have hlen : (pass.run m).roots.length = m.roots.length := by
    have h := congrArg List.length (heq (fun _ => []))
    simpa [MultiRoot.eval_length] using h
  refine Refines.of_roots_rel hlen fun k ha hb db _ => ?_
  have hk := congrArg (fun xs => xs[k]?) (heq db)
  simp only [MultiRoot.eval, evalRoots, List.getElem?_map, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb, Option.map_some', Option.some.injEq] at hk
  dsimp only
  rw [hk]
  exact BagEq.refl _

private theorem projectionCompose_refines_bag (P : DB → Prop) (m : MultiRoot) :
    Refines P .bag ((projectionCompose {}).run m) m :=
  pass_refines_bag _ _ _

-- Binding emits separate LIMIT and ORDER BY nodes. Expose the ordered slice
-- before evidence-backed dimension lookup, including intervening projections.
private def exposeTopK (m : MultiRoot) : MultiRoot :=
  composeLimits.run ((limitThroughProjectRule.toPass "sort.limit-proj-push").run m)

private theorem exposeTopK_refines_bag (P : DB → Prop) (m : MultiRoot) :
    Refines P .bag (exposeTopK m) m :=
  (pass_refines_bag _ _ _).trans (pass_refines_bag _ _ _)

/-- Snapshot-scoped preprocessing pipeline applying:
    1. bounded forward + reverse worklist filter-identity elimination (`filterIdentityByBounds`),
    2. uncorrelated `EXISTS` / `NOT EXISTS` resolution (`uncorrelatedExistsExpansion`),
    3. certified `NonNull` `COUNT(col) → COUNT(*)` (`nonNullCountExpansion`),
    4. scan-free global `COUNT(*)` (`countStarExpansion`),
    5. redundant `LIMIT`/`FETCH`/`OFFSET` & at-most-one `SORT` elimination (`sortLimitExpansion`),
    6. empty scan elimination (`emptyScanExpansion`),
    7. projection composition (`projectionCompose`), identity-projection elimination
       (`identityProjectExpansion`), and deep filter pushdown (`deepFilterPushPass`),
    8. projection composition & dimension-join aggregate pushdown (`dimJoinPushdownLeftApplyEv`,
       `dimJoinPushdownEvFix`),
    9. projection composition, identity-projection elimination, & Top-K dimension-join pushdown
       (`topKJoinPushFix`),
    10. opt-in `LeftJoinHistogram` factorization (when `ev.useExactCounts == true`), and
    11. pre-group counts on remaining left joins with unique left keys,
    12. dense compaction of dead scans. -/
def specializeWithEvidence (ev : EvidenceBundle) (sources : Schemas) (plan : MultiRoot) :
    MultiRoot :=
  let p0 := (projectionCompose {}).run plan
  let p1 := filterIdentityByBounds ev p0
  let p2 := (uncorrelatedExistsExpansion ev sources).rebuild none p1
  let p3 := (nonNullCountExpansion ev).rebuild none p2
  let p4 := (countStarExpansion ev).rebuild none p3
  let p5 := (sortLimitExpansion ev sources).rebuild none p4
  let p6 := (emptyScanExpansion ev sources).rebuild none p5
  let p6a := (projectionCompose {}).run p6
  let p6b := (identityProjectExpansion sources).rebuild none p6a
  let p6c := (deepFilterPushPass sources).run p6b
  let p6c1 := (projectionCompose {}).run p6c
  let p6c2 := (identityProjectExpansion sources).rebuild none p6c1
  let dimLeftExp : ConditionalExpansion (fun db => db.Conforms sources ∧ ev.holds db) :=
    { apply := Rules.Aggregate.DimJoinPushdown.dimJoinPushdownLeftApplyEv ev sources
      sound := fun db hdb g n =>
        Rules.Aggregate.DimJoinPushdown.dimJoinPushdownLeftApplyEv_sound ev sources db hdb g n }
  let dimStep := fun m => (projectionCompose {}).run (dimLeftExp.rebuild none m)
  let p6d := dimStep (dimStep (dimStep (dimStep p6c2)))
  let p6e := Rules.Aggregate.DimJoinPushdown.dimJoinPushdownEvFix 4 ev sources p6d
  let p6e1 := (projectionCompose {}).run p6e
  let p6e2 := (identityProjectExpansion sources).rebuild none p6e1
  let p6f := Rules.Sort.TopKJoinPush.topKJoinPushFix 4 ev sources (exposeTopK p6e2)
  let p7 :=
    if ev.useExactCounts then
      Factorization.LeftJoinHistogram.factorLeftJoinHistogram
        (ev.toLeftJoinHistogramConfig sources) p6f
    else p6f
  ((Factorization.LeftJoinHistogram.preCountExpansion
    (ev.toLeftJoinHistogramConfig sources)).rebuild none p7).compact

/-- Multi-root bag-refinement soundness of `specializeWithEvidence` under
    `db.Conforms sources ∧ ev.holds db`. -/
theorem specializeWithEvidence_sound (ev : EvidenceBundle) (sources : Schemas) (plan : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag
      (specializeWithEvidence ev sources plan) plan := by
  unfold specializeWithEvidence
  dsimp only
  set p0 := (projectionCompose {}).run plan
  set p1 := filterIdentityByBounds ev p0
  set p2 := (uncorrelatedExistsExpansion ev sources).rebuild none p1
  set p3 := (nonNullCountExpansion ev).rebuild none p2
  set p4 := (countStarExpansion ev).rebuild none p3
  set p5 := (sortLimitExpansion ev sources).rebuild none p4
  set p6 := (emptyScanExpansion ev sources).rebuild none p5
  set p6a := (projectionCompose {}).run p6
  set p6b := (identityProjectExpansion sources).rebuild none p6a
  set p6c := (deepFilterPushPass sources).run p6b
  set p6c1 := (projectionCompose {}).run p6c
  set p6c2 := (identityProjectExpansion sources).rebuild none p6c1
  let dimLeftExp : ConditionalExpansion (fun db => db.Conforms sources ∧ ev.holds db) :=
    { apply := Rules.Aggregate.DimJoinPushdown.dimJoinPushdownLeftApplyEv ev sources
      sound := fun db hdb g n =>
        Rules.Aggregate.DimJoinPushdown.dimJoinPushdownLeftApplyEv_sound ev sources db hdb g n }
  let dimStep := fun m => (projectionCompose {}).run (dimLeftExp.rebuild none m)
  set p6d := dimStep (dimStep (dimStep (dimStep p6c2)))
  set p6e := Rules.Aggregate.DimJoinPushdown.dimJoinPushdownEvFix 4 ev sources p6d
  set p6e1 := (projectionCompose {}).run p6e
  set p6e2 := (identityProjectExpansion sources).rebuild none p6e1
  set p6f := Rules.Sort.TopKJoinPush.topKJoinPushFix 4 ev sources (exposeTopK p6e2)
  set p7 :=
    if ev.useExactCounts then
      Factorization.LeftJoinHistogram.factorLeftJoinHistogram
        (ev.toLeftJoinHistogramConfig sources) p6f
    else p6f
  have h0 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p0 plan :=
    projectionCompose_refines_bag _ plan
  have h1 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p1 p0 :=
    Refines.weaken_assumption (fun _ h => h.2)
      (filterIdentityByBounds_refines_bag ev p0)
  have h2 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p2 p1 :=
    Refines.weaken_assumption (fun _ h => h.2)
      ((uncorrelatedExistsExpansion ev sources).rebuild_refines_bag none p1)
  have h3 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p3 p2 :=
    Refines.weaken_assumption (fun _ h => h.2)
      ((nonNullCountExpansion ev).rebuild_refines_bag none p2)
  have h4 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p4 p3 :=
    Refines.weaken_assumption (fun _ h => h.2)
      ((countStarExpansion ev).rebuild_refines_bag none p3)
  have h5 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p5 p4 :=
    Refines.weaken_assumption (fun _ h => h.2)
      ((sortLimitExpansion ev sources).rebuild_refines_bag none p4)
  have h6 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6 p5 :=
    Refines.weaken_assumption (fun _ h => h.2)
      ((emptyScanExpansion ev sources).rebuild_refines_bag none p5)
  have h6a : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6a p6 :=
    projectionCompose_refines_bag _ p6
  have h6b : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6b p6a :=
    Refines.weaken_assumption (fun _ h => h.1)
      ((identityProjectExpansion sources).rebuild_refines_bag none p6a)
  have h6c : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6c p6b :=
    Refines.weaken_assumption (fun _ h => h.1)
      ((deepFilterPushPass sources).preserves p6b)
  have h6c1 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6c1 p6c :=
    projectionCompose_refines_bag _ p6c
  have h6c2 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6c2 p6c1 :=
    Refines.weaken_assumption (fun _ h => h.1)
      ((identityProjectExpansion sources).rebuild_refines_bag none p6c1)
  have hdimStep : ∀ m, Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag (dimStep m) m :=
    fun m => (projectionCompose_refines_bag _ _).trans (dimLeftExp.rebuild_refines_bag none m)
  have h6d : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6d p6c2 :=
    (hdimStep _).trans ((hdimStep _).trans ((hdimStep _).trans (hdimStep _)))
  have h6e : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6e p6d :=
    Rules.Aggregate.DimJoinPushdown.dimJoinPushdownEvFix_refines_bag 4 ev sources p6d
  have h6e1 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6e1 p6e :=
    projectionCompose_refines_bag _ p6e
  have h6e2 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6e2 p6e1 :=
    Refines.weaken_assumption (fun _ h => h.1)
      ((identityProjectExpansion sources).rebuild_refines_bag none p6e1)
  have h6f : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p6f p6e2 :=
    (Rules.Sort.TopKJoinPush.topKJoinPushFix_refines_bag 4 ev sources (exposeTopK p6e2)).trans
      (exposeTopK_refines_bag _ _)
  have h7 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag p7 p6f := by
    unfold p7
    split
    · exact Refines.weaken_assumption
        (fun _ h => ev.toLeftJoinHistogramConfig_holds h)
        (Factorization.LeftJoinHistogram.factorLeftJoinHistogram_refines
          (ev.toLeftJoinHistogramConfig sources) p6f none)
    · exact Refines.refl _ _ _
  let pre := Factorization.LeftJoinHistogram.preCountExpansion (ev.toLeftJoinHistogramConfig sources)
  have h8 : Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag
      (pre.rebuild none p7).compact p7 :=
    (Refines.compact_left _ _ _).trans (Refines.weaken_assumption
      (fun _ h => ev.toLeftJoinHistogramConfig_holds h) (pre.rebuild_refines none p7))
  exact h8.trans (h7.trans (h6f.trans (h6e2.trans (h6e1.trans (h6e.trans (h6d.trans (h6c2.trans (h6c1.trans (h6c.trans (h6b.trans (h6a.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans h0)))))))))))))))))

/-! ## 3. Conditional Optimization Result & Revalidating Prepared Plan -/

/-- Override `Stats.rows` for tables with a certified exact count in `ev`, preserving `s.rows`
    unchanged for all other tables. -/
def EvidenceBundle.toStatsOverride (ev : EvidenceBundle) (s : Stats) : Stats :=
  { s with
    rows := fun name =>
      match ev.toExactRowCounts.rowCount name with
      | some n => n
      | none => s.rows name }

theorem EvidenceBundle.toStatsOverride_preserves_absent (ev : EvidenceBundle) (s : Stats) (name : String)
    (hnone : ev.toExactRowCounts.rowCount name = none) :
    (ev.toStatsOverride s).rows name = s.rows name := by
  simp [toStatsOverride, hnone]

theorem EvidenceBundle.toStatsOverride_uses_exact (ev : EvidenceBundle) (s : Stats) (name : String) (n : Nat)
    (hsome : ev.toExactRowCounts.rowCount name = some n) :
    (ev.toStatsOverride s).rows name = n := by
  simp [toStatsOverride, hsome]

/-- Adjust an optimizer's row-count statistics using certified exact counts from `ev`. -/
def Optimizer.withEvidence (o : Optimizer) (ev : EvidenceBundle) : Optimizer :=
  { o with stats := ev.toStatsOverride o.stats }

/-- Preprocess an optimization request's plan using snapshot-scoped evidence `ev`. -/
def OptimizationRequest.withEvidence (q : OptimizationRequest) (ev : EvidenceBundle) :
    OptimizationRequest :=
  { q with plan := specializeWithEvidence ev q.sources q.plan }

/-- Snapshot-scoped optimization result obtained by running `o.withEvidence ev` on
    `q.withEvidence ev`, leaving `OptimizationResult.sound` completely untouched. -/
structure ConditionalResult (o : Optimizer) (q : OptimizationRequest) (ev : EvidenceBundle) where
  result : OptimizationResult (o.withEvidence ev) (q.withEvidence ev)

namespace ConditionalResult
variable {o : Optimizer} {q : OptimizationRequest} {ev : EvidenceBundle}
  (r : ConditionalResult o q ev)

def plan : MultiRoot := r.result.plan
def policy : Physical.Policy := r.result.policy
def resources : Cost.ResourceVector := r.result.resources
def cost : Nat := r.result.cost
def dependencies : List SnapshotBinding := ev.dependencies

/-- Snapshot-scoped soundness theorem: composes `OptimizationResult.sound` with
    `specializeWithEvidence_sound`. -/
theorem sound :
    Refines (fun db => db.Conforms q.sources ∧ ev.holds db) .bag r.plan q.plan := by
  have hopt : Refines (fun db => db.Conforms q.sources) .bag
      r.result.plan (specializeWithEvidence ev q.sources q.plan) :=
    r.result.sound
  have hopt' : Refines (fun db => db.Conforms q.sources ∧ ev.holds db) .bag
      r.result.plan (specializeWithEvidence ev q.sources q.plan) :=
    Refines.weaken_assumption (fun _ h => h.1) hopt
  exact hopt'.trans (specializeWithEvidence_sound ev q.sources q.plan)

theorem valid : r.plan.valid := r.result.valid

theorem priced : r.cost = (o.withEvidence ev).objective r.plan r.policy := r.result.priced

end ConditionalResult

/-- Run conditional optimization with snapshot-scoped evidence `ev`. -/
def Optimizer.optimizeWithEvidence (o : Optimizer) (q : OptimizationRequest)
    (ev : EvidenceBundle) : Option (ConditionalResult o q ev) :=
  ((o.withEvidence ev).optimize (q.withEvidence ev)).map ConditionalResult.mk

/-- Executable plan and physical policy selected by `ConditionalPreparedPlan.dispatch`. -/
structure DispatchedPlan where
  plan : MultiRoot
  policy : Physical.Policy
  usedSpecialized : Bool
  deriving Repr, DecidableEq

/-- Snapshot-scoped prepared plan storing its pinned snapshot dependencies, the specialized
    conditional result, and an unconditional `fallback : OptimizationResult o q`. -/
structure ConditionalPreparedPlan (o : Optimizer) (q : OptimizationRequest)
    (ev : EvidenceBundle) where
  dependencies : List SnapshotBinding
  specialized : ConditionalResult o q ev
  fallback : OptimizationResult o q

namespace ConditionalPreparedPlan
variable {o : Optimizer} {q : OptimizationRequest} {ev : EvidenceBundle}

/-- Construct a `ConditionalPreparedPlan` with dependencies extracted from `ev`. -/
def build (specialized : ConditionalResult o q ev) (fallback : OptimizationResult o q) :
    ConditionalPreparedPlan o q ev where
  dependencies := ev.dependencies
  specialized := specialized
  fallback := fallback

/-- Unconditional fallback prepared plan valid for every database conforming to `q.sources`. -/
def fallbackPrepared (cpp : ConditionalPreparedPlan o q ev) (binding : Option Cell := none) :
    PreparedPlan q.sources :=
  cpp.fallback.preparedPlan binding

/-- Dispatch against live snapshot bindings: returns the specialized plan iff
    `ev.revalidates live` holds, falling back to `cpp.fallback` otherwise. -/
def dispatch (cpp : ConditionalPreparedPlan o q ev) (live : List SnapshotBinding) :
    DispatchedPlan :=
  if ev.revalidates live then
    { plan := cpp.specialized.plan
      policy := cpp.specialized.policy
      usedSpecialized := true }
  else
    { plan := cpp.fallback.plan
      policy := cpp.fallback.policy
      usedSpecialized := false }

theorem dispatch_specialized (cpp : ConditionalPreparedPlan o q ev)
    (live : List SnapshotBinding) (h : ev.revalidates live = true) :
    cpp.dispatch live =
      { plan := cpp.specialized.plan
        policy := cpp.specialized.policy
        usedSpecialized := true } := by
  simp [dispatch, h]

theorem dispatch_fallback (cpp : ConditionalPreparedPlan o q ev)
    (live : List SnapshotBinding) (h : ev.revalidates live = false) :
    cpp.dispatch live =
      { plan := cpp.fallback.plan
        policy := cpp.fallback.policy
        usedSpecialized := false } := by
  simp [dispatch, h]

/-- End-to-end guarded soundness of `dispatch`: when revalidation succeeds, soundness
    follows from `ev.holds db`; when revalidation fails, the unconditional `fallback.sound`
    requires only `db.Conforms q.sources`. -/
theorem dispatch_sound (cpp : ConditionalPreparedPlan o q ev) (live : List SnapshotBinding) :
    Refines (fun db => db.Conforms q.sources ∧ (ev.revalidates live = true → ev.holds db))
      .bag (cpp.dispatch live).plan q.plan := by
  cases hr : ev.revalidates live with
  | true =>
    rw [dispatch_specialized cpp live hr]
    exact Refines.weaken_assumption (fun _ h => ⟨h.1, h.2 rfl⟩) cpp.specialized.sound
  | false =>
    rw [dispatch_fallback cpp live hr]
    exact Refines.weaken_assumption (fun _ h => h.1) cpp.fallback.sound

end ConditionalPreparedPlan

/-- Build both the specialized conditional result and the unconditional fallback plan. -/
def Optimizer.prepareWithEvidence (o : Optimizer) (q : OptimizationRequest)
    (ev : EvidenceBundle) : Option (ConditionalPreparedPlan o q ev) := do
  let specialized ← o.optimizeWithEvidence q ev
  let fallback ← o.optimize q
  return ConditionalPreparedPlan.build specialized fallback

end SummonDB
