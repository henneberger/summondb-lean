import SummonDB.Metadata.Properties.Keys
import SummonDB.Metadata.Properties.NonNull
import SummonDB.Metadata.Schema.Soundness
import SummonDB.Metadata.Cardinality
import SummonDB.Metadata.Evidence
import SummonDB.DAG.BagReplacement
import SummonDB.DAG.Compaction.Roots
import SummonDB.DAG.Equivalence.Outputs
import SummonDB.Semantics.Laws.Projection
import SummonDB.Semantics.Laws.Order

/-!
# Top-K Pushdown Through Joins (Rules A, B, C, D, and E)

Pushes `.sort ks offset (some k) i` (with or without a column-selecting `.project es` between
`.sort` and `.join`) below joins with exact list-equality (`=`) semantics:

- **Rule A — Lossless 1-to-1 inner join** (`F ⋈ D` and `D ⋈ F`):
  When `D` has `StrictKey D [dPk]`, `F.fFk → D.dPk` is a certified `ForeignKeyOn`, and `fFk`
  is `NonNullOn F`, every `f ∈ F` matches **EXACTLY ONE** `d ∈ D`. Pushes Top-K directly onto
  `F` (and wraps an outer `.sort ks 0 none` via `wrapOuterSort` when `sF.sortable ksF` so that
  downstream hash-join build-side reorientation preserves final output order in `O(k log k)`).
- **Rule B — Left outer join** (`TopK(R ⟕ S) = TopK(R) ⟕ S`):
  Requires ONLY `StrictKey S [sPk]` (NO foreign-key completeness or non-nullability needed!).
  Every `r ∈ R` produces exactly one row (`r ++ s` or `r ++ nulls`), so Top-K commutes directly
  onto `R` (with optional outer `.sort ks 0 none` via `wrapOuterSort` when `sR.sortable ks'`).
- **Rule C — One-to-many inner join** (`TopK_k(R ⋈ S) = TopK_k(TopK_k(R) ⋈ S)`):
  When every `r ∈ R` matches AT LEAST ONE `s ∈ S` (`ForeignKeyOn` + `NonNullOn`, NO uniqueness
  needed on `S`) and `sR.sortable ks'`, taking `offset + k` rows from `R` first preserves the
  exact `=` Top-K output. Guarded against infinite re-application when `R` is already a Top-K.
- **Rule D — Minimum join multiplicity** (`K_inner = ⌈(offset + k) / m_min⌉`):
  Generalizes Rule C when every `r ∈ R` is certified to match at least `m_min ≥ 1` rows in `S`
  (via `EvidenceBundle.minMultiplicity` or `ForeignKeyOn` for `m_min = 1`), taking only
  `K_inner = (offset + k + m_min - 1) / m_min` rows from `R` before joining with `S`.
- **Rule E — Eligibility semi-join without referential integrity**
  (`TopK_k(R ⋈ S) = TopK_k(TopK_k(R ⋉ S) ⋈ S)`):
  Even without foreign-key completeness, filtering `R` by `R ⋉ S` yields a subset where every
  surviving row matches `≥ 1` row in `S`, so Rule C applies cleanly to `R ⋉ S`. Exported via
  `topK_innerJoin_semiEligibility_eq` and `topKSemiEligibilityApply` (gated against looping and
  requiring `S` to be wider than a key-only probe).
-/

namespace SummonDB.Rules.Sort.TopKJoinPush

open SummonDB SummonDB.DAG

private theorem test_eq_comm (a b : Expr) (r : Row) :
    test (.eq a b) r = test (.eq b a) r := by
  simp only [test, Pred.eval, Cell.sqlEq]
  by_cases ha : a.eval r = .null <;> by_cases hb : b.eval r = .null <;> simp [ha, hb, eq_comm]

/-! ## 1. Certified Foreign-Key Propagation Analysis (`FKFact`, `FKSet`, `fkStep`) -/

/-- Certified foreign-key lineage fact: column `col` of this node references
    `parentTable.parentCol`. -/
structure FKFact where
  col : Nat
  parentTable : String
  parentCol : Nat
  deriving Repr, DecidableEq

/-- List of certified foreign-key facts on a node's output table. -/
abbrev FKSet := List FKFact

/-- Semantic validity of `FKSet` on table `t` relative to database `db`. -/
def FKSet.holds (facts : FKSet) (db : DB) (t : Table) : Prop :=
  ∀ fk ∈ facts, ForeignKeyOn t fk.col (db fk.parentTable) fk.parentCol

/-- Project foreign-key facts through a projection or grouping-key list `es`. -/
def projectFKs (es : List Expr) (fks : FKSet) : FKSet :=
  (es.zipIdx.flatMap fun (e, idx) =>
    match e with
    | .col c => fks.filterMap fun fk =>
        if fk.col == c then some { fk with col := idx } else none
    | _ => []).eraseDups

/-- Single-node foreign-key propagation transfer consuming certified widths and child FK sets. -/
def fkStep (fks : ForeignKeys) (getW : Nat → Option Nat) (getFK : Nat → FKSet) : Node → FKSet
  | .scan name =>
    (fks.specs.filterMap fun s =>
      if s.childTable == name then some ⟨s.childCol, s.parentTable, s.parentCol⟩
      else none).eraseDups
  | .filter _ i | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
  | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => getFK i
  | .project es i | .calc _ es i => projectFKs es (getFK i)
  | .aggregate spec i => projectFKs spec.keys (getFK i)
  | .union _ i j => (getFK i).filter fun fk => (getFK j).contains fk
  | .join k _ i j | .correlate k _ _ i j => match k with
    | .semi | .anti => getFK i
    | .left _ =>
      match getW i with
      | some wl => (getFK i).filter fun fk => decide (fk.col < wl)
      | none => []
    | .inner =>
      match getW i with
      | some wl =>
        let lFKs := (getFK i).filter fun fk => decide (fk.col < wl)
        let rFKs := (getFK j).map fun fk => { fk with col := fk.col + wl }
        (lFKs ++ rFKs).eraseDups
      | none => []
    | .right _ | .full _ _ => []
  | _ => []

private theorem atCol_append_lt {a b : Row} {c : Nat} (h : c < a.length) :
    Row.atCol (a ++ b) c = Row.atCol a c := by
  simp [Row.atCol, List.getElem?_append_left h]

private theorem atCol_append_ge {a b : Row} {w c : Nat} (ha : a.length = w) (h : w ≤ c) :
    Row.atCol (a ++ b) c = Row.atCol b (c - w) := by
  subst ha
  simp [Row.atCol, List.getElem?_append_right h]

private theorem projectFKs_sound {es : List Expr} {fks : FKSet} {db : DB} {t : Table}
    (hfks : fks.holds db t) :
    (projectFKs es fks).holds db (t.map (SummonDB.project es)) := by
  intro fk hfk r hr hnn
  have hmem := SetEq.mem_eraseDups.mp hfk
  rcases List.mem_flatMap.mp hmem with ⟨⟨e, idx⟩, he_mem, hfm⟩
  cases e with
  | col c =>
    rcases List.mem_filterMap.mp hfm with ⟨fk0, hfk0, hsome⟩
    split at hsome
    · next hceq =>
      have hc : fk0.col = c := beq_iff_eq.mp hceq
      injection hsome with hfeq; subst hfeq
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      have hget : es[idx]? = some (.col c) := by
        simpa using (mem_zipIdx_getElem es 0 he_mem).2
      have hat : Row.atCol (SummonDB.project es x) idx = Row.atCol x c := by
        simp [Row.atCol, SummonDB.project, List.getElem?_map, hget, Expr.eval]
      rw [hat] at hnn ⊢
      rw [← hc] at hnn ⊢
      exact hfks fk0 hfk0 x hx hnn
    · cases hsome
  | _ => simp at hfm

theorem fkStep_sound (fks : ForeignKeys) (db : DB) (hfks : fks.holds db)
    (getW : Nat → Option Nat) (getFK : Nat → FKSet) (getT : Nat → Table)
    (hW : ∀ i w, getW i = some w → ∀ r ∈ getT i, r.length = w)
    (hFK : ∀ i, (getFK i).holds db (getT i))
    (n : Node) :
    (fkStep fks getW getFK n).holds db (n.exec db getT) := by
  have hlimit_sub : ∀ (fetch : Option Nat) (xs : Table) (y : Row),
      y ∈ limitRows fetch xs → y ∈ xs := by
    intro fetch xs y hy
    cases fetch with
    | none => exact hy
    | some _ => exact List.mem_of_mem_take hy
  cases n with
  | scan name =>
    intro fk hfk
    have hmem := SetEq.mem_eraseDups.mp hfk
    rcases List.mem_filterMap.mp hmem with ⟨s, hs, hsome⟩
    split at hsome
    · next hname =>
      have hsrc : s.childTable = name := beq_iff_eq.mp hname
      injection hsome with hfeq; subst hfeq
      rw [← hsrc]
      exact hfks s hs
    · cases hsome
  | filter p i =>
    intro fk hfk
    exact ForeignKeyOn.of_subset (fun _ hr => (List.mem_filter.mp hr).1) (hFK i fk hfk)
  | sort keys offset fetch i =>
    intro fk hfk
    exact ForeignKeyOn.of_subset
      (fun r hr => (orderRows_perm keys (getT i)).subset (List.mem_of_mem_drop (hlimit_sub fetch _ r hr)))
      (hFK i fk hfk)
  | exchange _ i | tableSpool i => exact hFK i
  | sortExchange _ keys i =>
    intro fk hfk
    exact ForeignKeyOn.of_subset (fun r hr => (orderRows_perm keys (getT i)).subset hr) (hFK i fk hfk)
  | snapshot _ _ _ i =>
    intro fk hfk
    exact ForeignKeyOn.of_subset (fun _ hr => (List.mem_filter.mp hr).1) (hFK i fk hfk)
  | intersect all i _ | minus all i _ =>
    intro fk hfk
    refine ForeignKeyOn.of_subset (fun r hr => ?_) (hFK i fk hfk)
    have hm := matchBag_mem_left _ _ _ hr
    cases all
    · exact SetEq.mem_eraseDups.mp hm
    · exact hm
  | project es i => exact projectFKs_sound (hFK i)
  | «calc» p es i =>
    exact projectFKs_sound (fun fk hfk =>
      ForeignKeyOn.of_subset (fun _ hr => (List.mem_filter.mp hr).1) (hFK i fk hfk))
  | union all i j =>
    intro fk hfk r hr hnn
    simp only [fkStep, List.mem_filter, List.contains_iff_mem] at hfk
    have hm : r ∈ getT i ++ getT j := by
      cases all
      · exact SetEq.mem_eraseDups.mp hr
      · exact hr
    rcases List.mem_append.mp hm with hi | hj
    · exact hFK i fk hfk.1 r hi hnn
    · exact hFK j fk hfk.2 r hj hnn
  | aggregate spec i =>
    intro fk hfk r hr hnn
    have hmem := SetEq.mem_eraseDups.mp hfk
    rcases List.mem_flatMap.mp hmem with ⟨⟨e, idx⟩, he_mem, hfm⟩
    cases e with
    | col c =>
      rcases List.mem_filterMap.mp hfm with ⟨fk0, hfk0, hsome⟩
      split at hsome
      · next hceq =>
        have hc : fk0.col = c := beq_iff_eq.mp hceq
        injection hsome with hfeq; subst hfeq
        simp only [Node.exec, Grouping.run, List.mem_flatMap, List.mem_map] at hr
        rcases hr with ⟨indices, _, k, hk, rfl⟩
        have hget : spec.keys[idx]? = some (.col c) := by
          simpa using (mem_zipIdx_getElem spec.keys 0 he_mem).2
        have hidx_lt : idx < spec.keys.length := (List.getElem?_eq_some_iff.mp hget).1
        split at hk
        · simp only [List.mem_singleton] at hk; subst hk
          have hnull : Row.atCol (List.replicate spec.keys.length Cell.null ++
              spec.calls.map fun a => a.run ((getT i).filter fun r =>
                ((SummonDB.project spec.keys r).zipIdx.map fun (x, j) =>
                  if indices.contains j then x else Cell.null) ==
                List.replicate spec.keys.length Cell.null)) idx = .null := by
            rw [atCol_append_lt (by simp [hidx_lt])]
            simp [Row.atCol, List.getElem?_replicate, hidx_lt]
          exact absurd hnull hnn
        · rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hk) with ⟨x, hx, rfl⟩
          have hklen : ((SummonDB.project spec.keys x).zipIdx.map fun (v, j) =>
              if indices.contains j then v else Cell.null).length = spec.keys.length := by
            simp [SummonDB.project]
          rw [atCol_append_lt (hklen.symm ▸ hidx_lt)] at hnn ⊢
          have hcell : Row.atCol ((SummonDB.project spec.keys x).zipIdx.map fun (v, j) =>
              if indices.contains j then v else Cell.null) idx =
              if indices.contains idx then Row.atCol x c else Cell.null := by
            have hlt' : idx < (SummonDB.project spec.keys x).zipIdx.length := by
              simp [SummonDB.project, hidx_lt]
            simp only [Row.atCol, List.getElem?_map, List.getElem?_eq_getElem hlt',
              List.getElem_zipIdx, Nat.zero_add, Option.map_some, Option.getD_some]
            have hproj : (SummonDB.project spec.keys x)[idx]'(by simp [SummonDB.project, hidx_lt]) =
                Row.atCol x c := by
              have hget' : spec.keys[idx]'hidx_lt = Expr.col c :=
                (List.getElem?_eq_some_iff.mp hget).2
              simp [SummonDB.project, hget', Expr.eval]
            simp [Row.atCol, List.getElem?_map, List.getElem?_eq_getElem hlt', hproj]
          rw [hcell] at hnn ⊢
          split at hnn
          · next hcont =>
            simp only [hcont, ↓reduceIte]
            rw [← hc] at hnn ⊢
            exact hFK i fk0 hfk0 x hx hnn
          · exact absurd rfl hnn
      · cases hsome
    | _ => simp at hfm
  | join k p i j | correlate k p _ i j =>
    all_goals
    cases k with
    | semi | anti =>
      intro fk hfk
      exact ForeignKeyOn.of_subset (fun _ hr => (List.mem_filter.mp hr).1) (hFK i fk hfk)
    | left rw =>
      intro fk hfk r hr hnn
      simp only [fkStep] at hfk
      cases hwi : getW i with
      | none => simp [hwi] at hfk
      | some wl =>
        simp only [hwi, List.mem_filter, decide_eq_true_eq] at hfk
        simp only [Node.exec, joinRows, List.mem_flatMap] at hr
        rcases hr with ⟨x, hx, hxt⟩
        have hxlen : x.length = wl := hW i wl hwi x hx
        have hlt : fk.col < x.length := hxlen.symm ▸ hfk.2
        unfold extend at hxt
        split at hxt
        · simp only [List.mem_singleton] at hxt; subst hxt
          rw [atCol_append_lt hlt] at hnn ⊢
          exact hFK i fk hfk.1 x hx hnn
        · rcases List.mem_map.mp hxt with ⟨y, _, rfl⟩
          rw [atCol_append_lt hlt] at hnn ⊢
          exact hFK i fk hfk.1 x hx hnn
    | inner =>
      intro fk hfk r hr hnn
      simp only [fkStep] at hfk
      cases hwi : getW i with
      | none => simp [hwi] at hfk
      | some wl =>
        simp only [hwi] at hfk
        have hxy : ∃ x ∈ getT i, ∃ y ∈ getT j, r = x ++ y := by
          simp only [Node.exec, joinRows] at hr
          first
          | (simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hr
             rcases hr.1 with ⟨x, hx, y, hy, rfl⟩
             exact ⟨x, hx, y, hy, rfl⟩)
          | (rename_i fetch
             cases fetch with
             | none =>
               simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hr
               rcases hr.1 with ⟨x, hx, y, hy, rfl⟩
               exact ⟨x, hx, y, hy, rfl⟩
             | some _ =>
               simp only [List.mem_flatMap] at hr
               rcases hr with ⟨x, hx, hxt⟩
               rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
               have hy' := (List.mem_filter.mp (List.mem_of_mem_take hy)).1
               exact ⟨x, hx, y, hy', rfl⟩)
        rcases hxy with ⟨x, hx, y, hy, rfl⟩
        have hxlen : x.length = wl := hW i wl hwi x hx
        have hmem := SetEq.mem_eraseDups.mp hfk
        rcases List.mem_append.mp hmem with hl | hr'
        · rcases List.mem_filter.mp hl with ⟨hfk_i, hlt⟩
          have hlt' : fk.col < x.length := hxlen.symm ▸ of_decide_eq_true hlt
          rw [atCol_append_lt hlt'] at hnn ⊢
          exact hFK i fk hfk_i x hx hnn
        · rcases List.mem_map.mp hr' with ⟨fk0, hfk0, rfl⟩
          have hge : wl ≤ fk0.col + wl := Nat.le_add_left wl fk0.col
          have hat : Row.atCol (x ++ y) (fk0.col + wl) = Row.atCol y fk0.col := by
            rw [atCol_append_ge hxlen hge, Nat.add_sub_cancel]
          rw [hat] at hnn ⊢
          exact hFK j fk0 hfk0 y hy hnn
    | right _ | full _ _ => intro fk hfk; nomatch hfk
  | values _ _ | tableFunctionScan _ | window _ _ | uncollect _ _ _
  | repeatUnion _ _ _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
    intro fk hfk; nomatch hfk

/-! ## 1b. Certified Minimum Join-Multiplicity Propagation (`MMFact`, `MMSet`, `mmStep`) -/

/-- Table-level minimum join multiplicity: every non-null value in `child.childCol`
    matches at least `minMatches` rows in `parent.parentCol`. -/
def MinMultiplicityOn (child : Table) (childCol : Nat)
    (parent : Table) (parentCol : Nat) (minMatches : Nat) : Prop :=
  ∀ r ∈ child, Row.atCol r childCol ≠ .null →
    minMatches ≤ (parent.filter fun s => Row.atCol s parentCol == Row.atCol r childCol).length

theorem MinMultiplicityOn.of_subset {child₁ child₂ parent : Table} {cCol pCol m : Nat}
    (hsub : ∀ r ∈ child₁, r ∈ child₂)
    (hmm : MinMultiplicityOn child₂ cCol parent pCol m) :
    MinMultiplicityOn child₁ cCol parent pCol m :=
  fun r hr hnn => hmm r (hsub r hr) hnn

/-- Certified minimum join-multiplicity lineage fact on a node's output table. -/
structure MMFact where
  col : Nat
  parentTable : String
  parentCol : Nat
  minMatches : Nat
  deriving Repr, DecidableEq

/-- List of certified minimum join-multiplicity facts on a node's output table. -/
abbrev MMSet := List MMFact

/-- Semantic validity of `MMSet` on table `t` relative to database `db`. -/
def MMSet.holds (facts : MMSet) (db : DB) (t : Table) : Prop :=
  ∀ mm ∈ facts, MinMultiplicityOn t mm.col (db mm.parentTable) mm.parentCol mm.minMatches

/-- Project minimum-multiplicity facts through a projection or grouping-key list `es`. -/
def projectMMs (es : List Expr) (mms : MMSet) : MMSet :=
  (es.zipIdx.flatMap fun (e, idx) =>
    match e with
    | .col c => mms.filterMap fun mm =>
        if mm.col == c then some { mm with col := idx } else none
    | _ => []).eraseDups

/-- Single-node minimum-multiplicity propagation transfer. -/
def mmStep (mms : List MinMultiplicitySpec) (getW : Nat → Option Nat)
    (getMM : Nat → MMSet) : Node → MMSet
  | .scan name =>
    (mms.filterMap fun s =>
      if s.childTable == name then some ⟨s.childCol, s.parentTable, s.parentCol, s.minMatches⟩
      else none).eraseDups
  | .filter _ i | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
  | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => getMM i
  | .project es i | .calc _ es i => projectMMs es (getMM i)
  | .aggregate spec i => projectMMs spec.keys (getMM i)
  | .union _ i j => (getMM i).filter fun mm => (getMM j).contains mm
  | .join k _ i j | .correlate k _ _ i j => match k with
    | .semi | .anti => getMM i
    | .left _ =>
      match getW i with
      | some wl => (getMM i).filter fun mm => decide (mm.col < wl)
      | none => []
    | .inner =>
      match getW i with
      | some wl =>
        let lMMs := (getMM i).filter fun mm => decide (mm.col < wl)
        let rMMs := (getMM j).map fun mm => { mm with col := mm.col + wl }
        (lMMs ++ rMMs).eraseDups
      | none => []
    | .right _ | .full _ _ => []
  | _ => []

private theorem projectMMs_sound {es : List Expr} {mms : MMSet} {db : DB} {t : Table}
    (hmms : mms.holds db t) :
    (projectMMs es mms).holds db (t.map (SummonDB.project es)) := by
  intro mm hmm r hr hnn
  have hmem := SetEq.mem_eraseDups.mp hmm
  rcases List.mem_flatMap.mp hmem with ⟨⟨e, idx⟩, he_mem, hfm⟩
  cases e with
  | col c =>
    rcases List.mem_filterMap.mp hfm with ⟨mm0, hmm0, hsome⟩
    split at hsome
    · next hceq =>
      have hc : mm0.col = c := beq_iff_eq.mp hceq
      injection hsome with hmeq; subst hmeq
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      have hget : es[idx]? = some (.col c) := by
        simpa using (mem_zipIdx_getElem es 0 he_mem).2
      have hat : Row.atCol (SummonDB.project es x) idx = Row.atCol x c := by
        simp [Row.atCol, SummonDB.project, List.getElem?_map, hget, Expr.eval]
      rw [hat] at hnn ⊢
      rw [← hc] at hnn ⊢
      exact hmms mm0 hmm0 x hx hnn
    · cases hsome
  | _ => simp at hfm

theorem mmStep_sound (mms : List MinMultiplicitySpec) (db : DB)
    (hmms : ∀ s ∈ mms, s.holds db)
    (getW : Nat → Option Nat) (getMM : Nat → MMSet) (getT : Nat → Table)
    (hW : ∀ i w, getW i = some w → ∀ r ∈ getT i, r.length = w)
    (hMM : ∀ i, (getMM i).holds db (getT i))
    (n : Node) :
    (mmStep mms getW getMM n).holds db (n.exec db getT) := by
  have hlimit_sub : ∀ (fetch : Option Nat) (xs : Table) (y : Row),
      y ∈ limitRows fetch xs → y ∈ xs := by
    intro fetch xs y hy
    cases fetch with
    | none => exact hy
    | some _ => exact List.mem_of_mem_take hy
  cases n with
  | scan name =>
    intro mm hmm
    have hmem := SetEq.mem_eraseDups.mp hmm
    rcases List.mem_filterMap.mp hmem with ⟨s, hs, hsome⟩
    split at hsome
    · next hname =>
      have hsrc : s.childTable = name := beq_iff_eq.mp hname
      injection hsome with hmeq; subst hmeq
      rw [← hsrc]
      exact hmms s hs
    · cases hsome
  | filter p i =>
    intro mm hmm
    exact MinMultiplicityOn.of_subset (fun _ hr => (List.mem_filter.mp hr).1) (hMM i mm hmm)
  | sort keys offset fetch i =>
    intro mm hmm
    exact MinMultiplicityOn.of_subset
      (fun r hr => (orderRows_perm keys (getT i)).subset (List.mem_of_mem_drop (hlimit_sub fetch _ r hr)))
      (hMM i mm hmm)
  | exchange _ i | tableSpool i => exact hMM i
  | sortExchange _ keys i =>
    intro mm hmm
    exact MinMultiplicityOn.of_subset (fun r hr => (orderRows_perm keys (getT i)).subset hr) (hMM i mm hmm)
  | snapshot _ _ _ i =>
    intro mm hmm
    exact MinMultiplicityOn.of_subset (fun _ hr => (List.mem_filter.mp hr).1) (hMM i mm hmm)
  | intersect all i _ | minus all i _ =>
    intro mm hmm
    refine MinMultiplicityOn.of_subset (fun r hr => ?_) (hMM i mm hmm)
    have hm := matchBag_mem_left _ _ _ hr
    cases all
    · exact SetEq.mem_eraseDups.mp hm
    · exact hm
  | project es i => exact projectMMs_sound (hMM i)
  | «calc» p es i =>
    exact projectMMs_sound (fun mm hmm =>
      MinMultiplicityOn.of_subset (fun _ hr => (List.mem_filter.mp hr).1) (hMM i mm hmm))
  | union all i j =>
    intro mm hmm r hr hnn
    simp only [mmStep, List.mem_filter, List.contains_iff_mem] at hmm
    have hm : r ∈ getT i ++ getT j := by
      cases all
      · exact SetEq.mem_eraseDups.mp hr
      · exact hr
    rcases List.mem_append.mp hm with hi | hj
    · exact hMM i mm hmm.1 r hi hnn
    · exact hMM j mm hmm.2 r hj hnn
  | aggregate spec i =>
    intro mm hmm r hr hnn
    have hmem := SetEq.mem_eraseDups.mp hmm
    rcases List.mem_flatMap.mp hmem with ⟨⟨e, idx⟩, he_mem, hfm⟩
    cases e with
    | col c =>
      rcases List.mem_filterMap.mp hfm with ⟨mm0, hmm0, hsome⟩
      split at hsome
      · next hceq =>
        have hc : mm0.col = c := beq_iff_eq.mp hceq
        injection hsome with hmeq; subst hmeq
        simp only [Node.exec, Grouping.run, List.mem_flatMap, List.mem_map] at hr
        rcases hr with ⟨indices, _, k, hk, rfl⟩
        have hget : spec.keys[idx]? = some (.col c) := by
          simpa using (mem_zipIdx_getElem spec.keys 0 he_mem).2
        have hidx_lt : idx < spec.keys.length := (List.getElem?_eq_some_iff.mp hget).1
        split at hk
        · simp only [List.mem_singleton] at hk; subst hk
          have hnull : Row.atCol (List.replicate spec.keys.length Cell.null ++
              spec.calls.map fun a => a.run ((getT i).filter fun r =>
                ((SummonDB.project spec.keys r).zipIdx.map fun (x, j) =>
                  if indices.contains j then x else Cell.null) ==
                List.replicate spec.keys.length Cell.null)) idx = .null := by
            rw [atCol_append_lt (by simp [hidx_lt])]
            simp [Row.atCol, List.getElem?_replicate, hidx_lt]
          exact absurd hnull hnn
        · rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hk) with ⟨x, hx, rfl⟩
          have hklen : ((SummonDB.project spec.keys x).zipIdx.map fun (v, j) =>
              if indices.contains j then v else Cell.null).length = spec.keys.length := by
            simp [SummonDB.project]
          rw [atCol_append_lt (hklen.symm ▸ hidx_lt)] at hnn ⊢
          have hcell : Row.atCol ((SummonDB.project spec.keys x).zipIdx.map fun (v, j) =>
              if indices.contains j then v else Cell.null) idx =
              if indices.contains idx then Row.atCol x c else Cell.null := by
            have hlt' : idx < (SummonDB.project spec.keys x).zipIdx.length := by
              simp [SummonDB.project, hidx_lt]
            simp only [Row.atCol, List.getElem?_map, List.getElem?_eq_getElem hlt',
              List.getElem_zipIdx, Nat.zero_add, Option.map_some, Option.getD_some]
            have hproj : (SummonDB.project spec.keys x)[idx]'(by simp [SummonDB.project, hidx_lt]) =
                Row.atCol x c := by
              have hget' : spec.keys[idx]'hidx_lt = Expr.col c :=
                (List.getElem?_eq_some_iff.mp hget).2
              simp [SummonDB.project, hget', Expr.eval]
            simp [Row.atCol, List.getElem?_map, List.getElem?_eq_getElem hlt', hproj]
          rw [hcell] at hnn ⊢
          split at hnn
          · next hcont =>
            simp only [hcont, ↓reduceIte]
            rw [← hc] at hnn ⊢
            exact hMM i mm0 hmm0 x hx hnn
          · exact absurd rfl hnn
      · cases hsome
    | _ => simp at hfm
  | join k p i j | correlate k p _ i j =>
    all_goals
    cases k with
    | semi | anti =>
      intro mm hmm
      exact MinMultiplicityOn.of_subset (fun _ hr => (List.mem_filter.mp hr).1) (hMM i mm hmm)
    | left rw =>
      intro mm hmm r hr hnn
      simp only [mmStep] at hmm
      cases hwi : getW i with
      | none => simp [hwi] at hmm
      | some wl =>
        simp only [hwi, List.mem_filter, decide_eq_true_eq] at hmm
        simp only [Node.exec, joinRows, List.mem_flatMap] at hr
        rcases hr with ⟨x, hx, hxt⟩
        have hxlen : x.length = wl := hW i wl hwi x hx
        have hlt : mm.col < x.length := hxlen.symm ▸ hmm.2
        unfold extend at hxt
        split at hxt
        · simp only [List.mem_singleton] at hxt; subst hxt
          rw [atCol_append_lt hlt] at hnn ⊢
          exact hMM i mm hmm.1 x hx hnn
        · rcases List.mem_map.mp hxt with ⟨y, _, rfl⟩
          rw [atCol_append_lt hlt] at hnn ⊢
          exact hMM i mm hmm.1 x hx hnn
    | inner =>
      intro mm hmm r hr hnn
      simp only [mmStep] at hmm
      cases hwi : getW i with
      | none => simp [hwi] at hmm
      | some wl =>
        simp only [hwi] at hmm
        have hxy : ∃ x ∈ getT i, ∃ y ∈ getT j, r = x ++ y := by
          simp only [Node.exec, joinRows] at hr
          first
          | (simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hr
             rcases hr.1 with ⟨x, hx, y, hy, rfl⟩
             exact ⟨x, hx, y, hy, rfl⟩)
          | (rename_i fetch
             cases fetch with
             | none =>
               simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hr
               rcases hr.1 with ⟨x, hx, y, hy, rfl⟩
               exact ⟨x, hx, y, hy, rfl⟩
             | some _ =>
               simp only [List.mem_flatMap] at hr
               rcases hr with ⟨x, hx, hxt⟩
               rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
               have hy' := (List.mem_filter.mp (List.mem_of_mem_take hy)).1
               exact ⟨x, hx, y, hy', rfl⟩)
        rcases hxy with ⟨x, hx, y, hy, rfl⟩
        have hxlen : x.length = wl := hW i wl hwi x hx
        have hmem := SetEq.mem_eraseDups.mp hmm
        rcases List.mem_append.mp hmem with hl | hr'
        · rcases List.mem_filter.mp hl with ⟨hmm_i, hlt⟩
          have hlt' : mm.col < x.length := hxlen.symm ▸ of_decide_eq_true hlt
          rw [atCol_append_lt hlt'] at hnn ⊢
          exact hMM i mm hmm_i x hx hnn
        · rcases List.mem_map.mp hr' with ⟨mm0, hmm0, rfl⟩
          have hge : wl ≤ mm0.col + wl := Nat.le_add_left wl mm0.col
          have hat : Row.atCol (x ++ y) (mm0.col + wl) = Row.atCol y mm0.col := by
            rw [atCol_append_ge hxlen hge, Nat.add_sub_cancel]
          rw [hat] at hnn ⊢
          exact hMM j mm0 hmm0 y hy hnn
    | right _ | full _ _ => intro mm hmm; nomatch hmm
  | values _ _ | tableFunctionScan _ | window _ _ | uncollect _ _ _
  | repeatUnion _ _ _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
    intro mm hmm; nomatch hmm

/-- Trace a dimension node `dIdx` (with key column `dPk`) through row-preserving operators
    (`.scan`, column-forwarding `.project`, `.sort _ 0 none`, `.exchange`, `.sortExchange`,
    `.tableSpool`) to recover `(parentTableName, baseDPk)` such that every key value appears
    with identical multiplicity in `D` and `db parentTableName`. -/
def parentTableOf (g : Graph) (dIdx dPk : Nat) : Nat → Option (String × Nat)
  | 0 => none
  | fuel + 1 =>
    match prior g dIdx with
    | .scan name => some (name, dPk)
    | .project es next =>
      match es[dPk]? with
      | some (.col c) => parentTableOf g next c fuel
      | _ => none
    | .sort _ 0 none next | .exchange _ next | .sortExchange _ _ next | .tableSpool next =>
      parentTableOf g next dPk fuel
    | _ => none

/-- Multiplicity-preserving soundness of `parentTableOf`: for every key value `v`, the number
    of rows in `dIdx` with key `v` equals the number of rows in `db name` with key `v`. -/
theorem parentTableOf_count_eq (db : DB) (g : Graph) (dIdx dPk fuel : Nat)
    {name : String} {baseDPk : Nat}
    (h : parentTableOf g dIdx dPk fuel = some (name, baseDPk)) (v : Cell) :
    ((DAG.read (tables db g) dIdx).filter fun d => Row.atCol d dPk == v).length =
      ((db name).filter fun l => Row.atCol l baseDPk == v).length := by
  induction fuel generalizing dIdx dPk with
  | zero => cases h
  | succ fuel ih =>
    unfold parentTableOf at h
    have hpr := (prior_exec db g dIdx).symm
    cases hp : prior g dIdx with
    | scan s =>
      rw [hp] at h hpr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [hpr]; rfl
    | project es next =>
      rw [hp] at h hpr
      dsimp only at h
      cases he : es[dPk]? with
      | none => simp [he] at h
      | some e =>
        cases e with
        | col c =>
          simp only [he] at h
          rw [hpr, Node.exec, List.filter_map, List.length_map]
          have hcong :
              (DAG.read (tables db g) next).filter ((fun d => Row.atCol d dPk == v) ∘ SummonDB.project es) =
              (DAG.read (tables db g) next).filter (fun d => Row.atCol d c == v) := by
            apply List.filter_congr
            intro d _
            simp [Function.comp_def, Row.atCol, SummonDB.project, he, Expr.eval]
          rw [hcong]
          exact ih next c h
        | _ => simp [he] at h
    | sort ks off fetch next =>
      rw [hp] at h hpr
      cases off with
      | succ _ => simp at h
      | zero =>
        cases fetch with
        | some _ => simp at h
        | none =>
          rw [hpr]
          simp only [Node.exec, limitRows, List.drop_zero]
          have hperm := (orderRows_perm ks (DAG.read (tables db g) next)).filter
            (fun d => Row.atCol d dPk == v)
          rw [hperm.length_eq]
          exact ih next dPk h
    | exchange _ next =>
      rw [hp] at h hpr
      rw [hpr]
      exact ih next dPk h
    | sortExchange _ ks next =>
      rw [hp] at h hpr
      rw [hpr]
      simp only [Node.exec]
      have hperm := (orderRows_perm ks (DAG.read (tables db g) next)).filter
        (fun d => Row.atCol d dPk == v)
      rw [hperm.length_eq]
      exact ih next dPk h
    | tableSpool next =>
      rw [hp] at h hpr
      rw [hpr]
      exact ih next dPk h
    | _ => simp [hp] at h

theorem parentTableOf_sound (db : DB) (g : Graph) (dIdx dPk fuel : Nat)
    {name : String} {baseDPk : Nat}
    (h : parentTableOf g dIdx dPk fuel = some (name, baseDPk)) :
    ∀ l ∈ db name, ∃ d ∈ DAG.read (tables db g) dIdx,
      Row.atCol d dPk = Row.atCol l baseDPk := by
  intro l hl
  have hcnt := parentTableOf_count_eq db g dIdx dPk fuel h (Row.atCol l baseDPk)
  have hpos : 0 < ((db name).filter fun x => Row.atCol x baseDPk == Row.atCol l baseDPk).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hl, beq_self_eq_true _⟩)
  rw [← hcnt] at hpos
  obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
  have hd' := List.mem_filter.mp hd
  exact ⟨d, hd'.1, beq_iff_eq.mp hd'.2⟩

/-! ## 2. Single-Pass Coupled Metadata Derivation (`TopKFacts`) -/

/-- Certified metadata facts needed by Top-K join pushdown, derived in one pass. -/
structure TopKFacts where
  schema : Option Schema := none
  width : Option Nat := none
  nonNull : NonNullCols := []
  keys : KeySet := []
  fks : FKSet := []
  card : CardBound := CardBound.unknown
  minMult : MMSet := []
  deriving Repr, DecidableEq, Inhabited

/-- Effective certified row width: prefers `schema.length`, falls back to `width`. -/
def TopKFacts.effWidth (f : TopKFacts) : Option Nat :=
  (f.schema.map List.length).or f.width

def TopKFacts.holds (f : TopKFacts) (db : DB) (t : Table) : Prop :=
  (∀ s, f.schema = some s → t.Conforms s) ∧
  rowWidthProperty.holds f.width t ∧
  f.nonNull.holds t ∧
  f.keys.holds t ∧
  f.fks.holds db t ∧
  f.card.holds t ∧
  f.minMult.holds db t

/-- Single-pass transfer computing `TopKFacts` across a relational DAG. -/
def topKFactsTransfer (ev : EvidenceBundle) (sources : Schemas) : Transfer TopKFacts :=
  fun get n =>
    let cs := ev.toTableConstraints
    let getS := fun i => (get i).schema
    let getW0 := fun i => (get i).width
    let getW := fun i => (get i).effWidth
    let getN := fun i => (get i).nonNull
    let getK := fun i => (get i).keys
    let getFK := fun i => (get i).fks
    let getC := fun i => (get i).card
    let getMM := fun i => (get i).minMult
    { schema := Node.schema sources getS n
      width := rowWidthProperty.derive getW0 n
      nonNull := nonNullStep cs getW getN n
      keys := keysStep cs getW getN getK n
      fks := fkStep ev.fks getW getFK n
      card := (cardProperty ev.toTableBounds).derive getC n
      minMult := mmStep ev.minMultiplicity getW getMM n }

theorem TopKFacts.effWidth_sound {f : TopKFacts} {db : DB} {t : Table}
    (hf : f.holds db t) {w : Nat} (hw : f.effWidth = some w) :
    ∀ r ∈ t, r.length = w := by
  unfold effWidth at hw
  cases hs : f.schema with
  | some s =>
    rw [hs] at hw
    injection hw with hw'
    subst hw'
    intro r hr
    have hacc := List.all_eq_true.mp (hf.1 s hs) r hr
    simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at hacc
    exact hacc.1.symm
  | none =>
    simp only [hs, Option.map_none, Option.none_or] at hw
    exact hf.2.1 w hw

theorem topKFacts_correct (ev : EvidenceBundle) (sources : Schemas)
    (db : DB) (hreq : db.Conforms sources ∧ ev.holds db) (g : Graph) (i : Nat) :
    (DAG.read (tabulate (topKFactsTransfer ev sources) g) i).holds db (DAG.read (tables db g) i) := by
  apply derive_related (topKFactsTransfer ev sources) (Node.exec db) (fun f t => f.holds db t)
  · refine ⟨(fun _ h => by cases h), rowWidthProperty.empty,
      (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), CardBound.holds_unknown [],
      (fun _ h => by cases h)⟩
  · intro a b hab n
    have hcs := ev.toTableConstraints_holds hreq.2
    have hW : ∀ j w, (a j).effWidth = some w → ∀ r ∈ b j, r.length = w :=
      fun j _ hw => TopKFacts.effWidth_sound (hab j) hw
    refine ⟨fun s hs => Node.schema_sound hreq.1 (fun j s' hs' => (hab j).1 s' hs') n hs,
      rowWidthProperty.sound db trivial _ b (fun j => (hab j).2.1) n,
      nonNullStep_sound ev.toTableConstraints db hcs _ _ b hW (fun j => (hab j).2.2.1) n,
      keysStep_sound ev.toTableConstraints db hcs _ _ _ b hW (fun j => (hab j).2.2.1)
        (fun j => (hab j).2.2.2.1) n,
      fkStep_sound ev.fks db (ev.fks_holds hreq.2) _ _ b hW (fun j => (hab j).2.2.2.2.1) n,
      (cardProperty ev.toTableBounds).sound db (ev.toTableBounds_holds hreq.2) _ b
        (fun j => (hab j).2.2.2.2.2.1) n,
      mmStep_sound ev.minMultiplicity db (ev.minMultiplicity_holds hreq.2) _ _ b hW
        (fun j => (hab j).2.2.2.2.2.2) n⟩

/-! ## 3. Core Exact List-Equality Theorems -/

private theorem test_eq_cols_iff {f d : Row} {wF fFk dPk : Nat}
    (hf : f.length = wF) (hfFk : fFk < wF) :
    test (.eq (.col fFk) (.col (wF + dPk))) (f ++ d) =
      (Row.atCol f fFk != .null && (Row.atCol d dPk == Row.atCol f fFk)) := by
  have h1 : Row.atCol (f ++ d) fFk = Row.atCol f fFk := atCol_append_lt (hf.symm ▸ hfFk)
  have h2 : Row.atCol (f ++ d) (wF + dPk) = Row.atCol d dPk := by
    rw [atCol_append_ge hf (Nat.le_add_right wF dPk), Nat.add_sub_cancel_left]
  have hspec := Pred.eq_spec (f ++ d) (.col fFk) (.col (wF + dPk))
  simp only [Expr.eval, h1, h2] at hspec
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro ht
    cases hv : (Pred.eq (.col fFk) (.col (wF + dPk))).eval (f ++ d) with
    | none => simp [test, hv, Truth.accept] at ht
    | some b =>
      cases b with
      | false => simp [test, hv, Truth.accept] at ht
      | true =>
        obtain ⟨hnn, heq⟩ := hspec.mp hv
        exact ⟨hnn, heq.symm⟩
  · rintro ⟨hnn, heq⟩
    simp [test, hspec.mpr ⟨hnn, heq.symm⟩, Truth.accept]

private theorem filter_unique_match {D : Table} {dPk : Nat} (hPK : StrictKey D [dPk])
    {v : Cell} (hex : ∃ d ∈ D, Row.atCol d dPk = v) :
    D.filter (fun d => Row.atCol d dPk == v) =
      [(D.find? (fun d => Row.atCol d dPk == v)).getD []] := by
  induction D with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons d ds ih =>
    rw [StrictKey, List.map_cons, List.nodup_cons] at hPK
    simp only [List.filter_cons, List.find?_cons]
    by_cases hdv : Row.atCol d dPk = v
    · have hbeq : (Row.atCol d dPk == v) = true := beq_iff_eq.mpr hdv
      simp only [hbeq, ↓reduceIte, Option.getD_some, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro d' hd' hcond'
      have hd'v : Row.atCol d' dPk = v := beq_iff_eq.mp hcond'
      exact hPK.1 (List.mem_map.mpr ⟨d', hd', by simp [hdv, hd'v]⟩)
    · have hbeq : (Row.atCol d dPk == v) = false := beq_false_of_ne hdv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ d' ∈ ds, Row.atCol d' dPk = v := by
        rcases hex with ⟨d', hd', h'⟩
        rcases List.mem_cons.mp hd' with rfl | hmem
        · exact absurd h' hdv
        · exact ⟨d', hmem, h'⟩
      exact ih hPK.2 hex'

/-- Under `StrictKey D [dPk]`, `NonNullOn F fFk`, and `ForeignKeyOn F fFk D dPk`, every row
    `f ∈ F` matches **EXACTLY ONE** row `d_f ∈ D`, so `joinRows .inner p F D none` is literally
    `F.map (fun f => f ++ d_f)`. -/
theorem joinRows_inner_unique_match_eq_map {F D : Table} {wF fFk dPk : Nat} {p : Pred}
    (hFlen : ∀ f ∈ F, f.length = wF)
    (hfFk : fFk < wF)
    (hPK : StrictKey D [dPk])
    (hNN : NonNullOn F fFk)
    (hFK : ForeignKeyOn F fFk D dPk)
    (hp : p = .eq (.col fFk) (.col (wF + dPk)) ∨ p = .eq (.col (wF + dPk)) (.col fFk)) :
    let ext : Row → Row := fun f =>
      f ++ (D.find? (fun d => Row.atCol d dPk == Row.atCol f fFk)).getD []
    joinRows .inner p F D none = F.map ext := by
  intro ext
  rw [joinRows_inner_eq_flatMap]
  simp only [limitRows]
  have hgo : ∀ (xs : Table), (∀ f ∈ xs, f ∈ F) →
      (xs.flatMap fun f => (D.filter fun d => test p (f ++ d)).map (f ++ ·)) = xs.map ext := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons f fs ih =>
      intro hxs
      have hfF : f ∈ F := hxs f (by simp)
      have hf : f.length = wF := hFlen f hfF
      have hfnn : Row.atCol f fFk ≠ .null := hNN f hfF
      have hfex : ∃ d ∈ D, Row.atCol d dPk = Row.atCol f fFk := hFK f hfF hfnn
      have hDf : D.filter (fun d => test p (f ++ d)) =
          [(D.find? (fun d => Row.atCol d dPk == Row.atCol f fFk)).getD []] := by
        have hcong : D.filter (fun d => test p (f ++ d)) =
            D.filter (fun d => Row.atCol d dPk == Row.atCol f fFk) := by
          apply List.filter_congr
          intro d _
          have hnorm : test p (f ++ d) = test (.eq (.col fFk) (.col (wF + dPk))) (f ++ d) := by
            rcases hp with rfl | rfl
            · rfl
            · exact test_eq_comm _ _ _
          rw [hnorm, test_eq_cols_iff hf hfFk]
          simp [bne_iff_ne, hfnn]
        rw [hcong]
        exact filter_unique_match hPK hfex
      simp only [List.flatMap_cons, hDf, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq]
      exact ⟨rfl, ih (fun x hx => hxs x (by simp [hx]))⟩
  exact hgo F (fun _ h => h)

private theorem orderRows_map_comm_on {f : Row → Row} {ks₁ ks₂ : List SortKey} {xs : Table}
    (hemp : ks₁.isEmpty = ks₂.isEmpty)
    (hcmp : ∀ a ∈ xs, ∀ b ∈ xs, compareRows (f a) (f b) ks₂ = compareRows a b ks₁) :
    orderRows ks₂ (xs.map f) = (orderRows ks₁ xs).map f := by
  unfold orderRows
  rw [← hemp]
  split
  · rfl
  · let Sub := { r : Row // r ∈ xs }
    let leSub : Sub → Sub → Bool := fun a b => compareRows a.val b.val ks₁ != .gt
    let le₁ : Row → Row → Bool := fun a b => compareRows a b ks₁ != .gt
    let le₂ : Row → Row → Bool := fun a b => compareRows a b ks₂ != .gt
    have h1 : (xs.attach.mergeSort leSub).map Subtype.val = xs.mergeSort le₁ := by
      rw [List.mergeSort_map_comm Subtype.val leSub le₁ (fun _ _ => rfl), List.map_attach_eq_pmap]
      simp
    have h2 : (xs.attach.mergeSort leSub).map (fun x : Sub => f x.val) = (xs.map f).mergeSort le₂ := by
      have hcomm : ∀ a b : Sub, le₂ (f a.val) (f b.val) = leSub a b := fun a b => by
        simp only [le₂, leSub, hcmp a.val a.property b.val b.property]
      rw [List.mergeSort_map_comm (fun x : Sub => f x.val) leSub le₂ hcomm]
      have hmap : xs.attach.map (fun x : Sub => f x.val) = xs.map f := by
        have hcomp : (xs.attach.map Subtype.val).map f = xs.attach.map (fun x : Sub => f x.val) := by
          rw [List.map_map]; rfl
        rw [← hcomp, List.map_attach_eq_pmap]
        simp
      rw [hmap]
    rw [← h2, ← h1, List.map_map]
    rfl

private theorem limitRows_map_comm (f : Row → Row) (fetch : Option Nat) (xs : Table) :
    limitRows fetch (xs.map f) = (limitRows fetch xs).map f := by
  cases fetch with
  | none => rfl
  | some n => exact (List.map_take).symm

/-- **Top-K Pushdown Through Lossless Dimension Join (Orientation 1: `F ⋈ D`, Exact `=`)**.

Unconditionally exact list-equal (`=`) even when `ks` has ties and for any `offset`/`fetch`. -/
theorem topK_innerJoin_left_eq {F D : Table} {wF fFk dPk offset : Nat}
    {fetch : Option Nat} {ks : List SortKey} {p : Pred}
    (hFlen : ∀ f ∈ F, f.length = wF)
    (hfFk : fFk < wF)
    (hPK : StrictKey D [dPk])
    (hNN : NonNullOn F fFk)
    (hFK : ForeignKeyOn F fFk D dPk)
    (hp : p = .eq (.col fFk) (.col (wF + dPk)) ∨ p = .eq (.col (wF + dPk)) (.col fFk))
    (hks : ∀ sk ∈ ks, sk.col < wF) :
    limitRows fetch ((orderRows ks (joinRows .inner p F D none)).drop offset) =
      joinRows .inner p (limitRows fetch ((orderRows ks F).drop offset)) D none := by
  let ext : Row → Row := fun f =>
    f ++ (D.find? (fun d => Row.atCol d dPk == Row.atCol f fFk)).getD []
  have hJ : joinRows .inner p F D none = F.map ext :=
    joinRows_inner_unique_match_eq_map hFlen hfFk hPK hNN hFK hp
  have hord : orderRows ks (F.map ext) = (orderRows ks F).map ext := by
    apply orderRows_map_comm_on rfl
    intro a ha b hb
    have ha' := hFlen a ha
    have hb' := hFlen b hb
    have hgo : ∀ (ord : List SortKey), (∀ sk ∈ ord, sk.col < wF) →
        compareRows (ext a) (ext b) ord = compareRows a b ord := by
      intro ord
      induction ord with
      | nil => intro _; rfl
      | cons k rest ih =>
        intro hord
        have hk : k.col < wF := hord k (by simp)
        have hatA : Row.atCol (ext a) k.col = Row.atCol a k.col := atCol_append_lt (ha'.symm ▸ hk)
        have hatB : Row.atCol (ext b) k.col = Row.atCol b k.col := atCol_append_lt (hb'.symm ▸ hk)
        have hkcmp : k.compareRows (ext a) (ext b) = k.compareRows a b := by
          simp only [SortKey.compareRows, hatA, hatB]
        simp only [compareRows, hkcmp, ih (fun sk hsk => hord sk (by simp [hsk]))]
    exact hgo ks hks
  have hsub : ∀ f ∈ limitRows fetch ((orderRows ks F).drop offset), f ∈ F := by
    intro f hf
    have h1 : f ∈ (orderRows ks F).drop offset := by
      cases fetch with
      | none => exact hf
      | some _ => exact List.mem_of_mem_take hf
    exact (orderRows_perm ks F).subset (List.mem_of_mem_drop h1)
  have hJ_top :
      joinRows .inner p (limitRows fetch ((orderRows ks F).drop offset)) D none =
        (limitRows fetch ((orderRows ks F).drop offset)).map ext :=
    joinRows_inner_unique_match_eq_map
      (fun f hf => hFlen f (hsub f hf)) hfFk hPK
      (fun f hf => hNN f (hsub f hf))
      (ForeignKeyOn.of_subset hsub hFK) hp
  rw [hJ, hord, ← List.map_drop, limitRows_map_comm, hJ_top]

/-- Orientation 1 with an intervening column-forwarding `.project es`. -/
theorem topK_project_innerJoin_left_eq {F D : Table} {wF fFk dPk offset : Nat}
    {fetch : Option Nat} {ks ks' : List SortKey} {es : List Expr} {p : Pred}
    (hFlen : ∀ f ∈ F, f.length = wF)
    (hfFk : fFk < wF)
    (hPK : StrictKey D [dPk])
    (hNN : NonNullOn F fFk)
    (hFK : ForeignKeyOn F fFk D dPk)
    (hp : p = .eq (.col fFk) (.col (wF + dPk)) ∨ p = .eq (.col (wF + dPk)) (.col fFk))
    (hremap : ProjectionLaws.remapSortKeys es ks = some ks')
    (hks' : ∀ sk ∈ ks', sk.col < wF) :
    limitRows fetch ((orderRows ks ((joinRows .inner p F D none).map (project es))).drop offset) =
      (joinRows .inner p (limitRows fetch ((orderRows ks' F).drop offset)) D none).map (project es) := by
  rw [← ProjectionLaws.project_sortSlice_comm es ks ks' hremap offset fetch,
      topK_innerJoin_left_eq hFlen hfFk hPK hNN hFK hp hks']

/-! ## 4. Orientation 2 (`D ⋈ F`) Exact List-Equality Theorems -/

/-- Projection swapping `(f ++ d)` (lengths `wF`, `wD`) to `(d ++ f)`. -/
def swapRowExprs (wD wF : Nat) : List Expr :=
  (List.range wD).map (fun c => .col (wF + c)) ++ (List.range wF).map .col

private theorem project_swapRowExprs {wD wF : Nat} {f d : Row}
    (hf : f.length = wF) (hd : d.length = wD) :
    project (swapRowExprs wD wF) (f ++ d) = d ++ f := by
  simp only [swapRowExprs, project, List.map_append, List.map_map]
  congr 1
  · apply List.ext_getElem
    · simp [hd]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, Expr.eval]
      rw [atCol_append_ge hf (Nat.le_add_right wF i), Nat.add_sub_cancel_left]
      simp [Row.atCol, List.getElem?_eq_getElem hi2]
  · apply List.ext_getElem
    · simp [hf]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, Expr.eval]
      rw [atCol_append_lt (hf.symm ▸ hi2)]
      simp [Row.atCol, List.getElem?_eq_getElem hi2]

private theorem flatMap_cartesian_swap_perm {α β γ : Type} (f : α → β → γ)
    (xs : List α) (ys : List β) :
    (xs.flatMap fun x => ys.map (f x)).Perm (ys.flatMap fun y => xs.map fun x => f x y) := by
  induction xs with
  | nil =>
    simp only [List.flatMap_nil, List.map_nil]
    have hnil : ys.flatMap (fun _ => ([] : List γ)) = [] := by
      induction ys <;> simp [*]
    rw [hnil]
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have hcons : (ys.flatMap fun y => (x :: xs).map fun a => f a y).Perm
        (ys.map (f x) ++ ys.flatMap fun y => xs.map fun a => f a y) := by
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        refine List.Perm.cons (f x y) ?_
        have h1 : (xs.map (fun a => f a y) ++ ys.flatMap fun y => (x :: xs).map fun a => f a y).Perm
            (xs.map (fun a => f a y) ++ (ys.map (f x) ++ ys.flatMap fun y => xs.map fun a => f a y)) :=
          ihy.append_left _
        exact h1.trans (List.perm_append_comm_assoc (xs.map fun a => f a y) (ys.map (f x)) _)
    exact (ih.append_left (ys.map (f x))).trans hcons.symm

private theorem joinRows_inner_right_eq_swap_perm {D F : Table} {wD wF fFk dPk : Nat} {p : Pred}
    (hDlen : ∀ d ∈ D, d.length = wD) (hFlen : ∀ f ∈ F, f.length = wF)
    (hdPk : dPk < wD) (hfFk : fFk < wF)
    (hp : p = .eq (.col dPk) (.col (wD + fFk)) ∨ p = .eq (.col (wD + fFk)) (.col dPk)) :
    BagEq (joinRows .inner p D F none)
          ((joinRows .inner (.eq (.col fFk) (.col (wF + dPk))) F D none).map
            (project (swapRowExprs wD wF))) := by
  have htest_swap : ∀ (d f : Row), d.length = wD → f.length = wF →
      test p (d ++ f) = test (.eq (.col fFk) (.col (wF + dPk))) (f ++ d) := by
    intro d f hd hf
    have hnorm : test p (d ++ f) = test (.eq (.col dPk) (.col (wD + fFk))) (d ++ f) := by
      rcases hp with rfl | rfl
      · rfl
      · exact test_eq_comm _ _ _
    rw [hnorm]
    have h1 : Row.atCol (d ++ f) dPk = Row.atCol d dPk := atCol_append_lt (hd.symm ▸ hdPk)
    have h2 : Row.atCol (d ++ f) (wD + fFk) = Row.atCol f fFk := by
      rw [atCol_append_ge hd (Nat.le_add_right wD fFk), Nat.add_sub_cancel_left]
    have h3 : Row.atCol (f ++ d) fFk = Row.atCol f fFk := atCol_append_lt (hf.symm ▸ hfFk)
    have h4 : Row.atCol (f ++ d) (wF + dPk) = Row.atCol d dPk := by
      rw [atCol_append_ge hf (Nat.le_add_right wF dPk), Nat.add_sub_cancel_left]
    simp only [test, Pred.eval, Expr.eval, h1, h2, h3, h4]
    exact congrArg Truth.accept (Cell.sqlEq_comm _ _)
  simp only [joinRows]
  have hmap_filt :
      ((F.flatMap fun f => D.map (f ++ ·)).filter
        (test (.eq (.col fFk) (.col (wF + dPk))))).map (project (swapRowExprs wD wF)) =
      ((F.flatMap fun f => D.map (f ++ ·)).map (project (swapRowExprs wD wF))).filter (test p) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro fd hfd
    rcases List.mem_flatMap.mp hfd with ⟨f, hf, hmem⟩
    rcases List.mem_map.mp hmem with ⟨d, hd, rfl⟩
    simp only [Function.comp_def, project_swapRowExprs (hFlen f hf) (hDlen d hd)]
    exact (htest_swap d f (hDlen d hd) (hFlen f hf)).symm
  rw [hmap_filt]
  have hprod_eq :
      (F.flatMap fun f => D.map (f ++ ·)).map (project (swapRowExprs wD wF)) =
      F.flatMap fun f => D.map (· ++ f) := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro f hf
    rw [List.map_map]
    apply List.map_congr_left
    intro d hd
    exact project_swapRowExprs (hFlen f hf) (hDlen d hd)
  rw [hprod_eq]
  exact (flatMap_cartesian_swap_perm (· ++ ·) D F).filter (test p)

/-- Shift sort keys down by `wD` when every sort key targets the right side `F` of `D ⋈ F`. -/
def shiftRightSortKeys? (wD : Nat) (ks : List SortKey) : Option (List SortKey) :=
  ks.mapM fun sk => if wD ≤ sk.col then some { sk with col := sk.col - wD } else none

private theorem shiftRightSortKeys?_props {wD : Nat} {ks ksF : List SortKey}
    (h : shiftRightSortKeys? wD ks = some ksF) :
    ks.isEmpty = ksF.isEmpty ∧
    (∀ f d : Row, d.length = wD →
      keyTuple ks (d ++ f) = keyTuple ksF f) ∧
    (∀ a b d₁ d₂ : Row, d₁.length = wD → d₂.length = wD →
      compareRows (d₁ ++ a) (d₂ ++ b) ks = compareRows a b ksF) := by
  induction ks generalizing ksF with
  | nil =>
    simp only [shiftRightSortKeys?, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  | cons k rest ih =>
    simp only [shiftRightSortKeys?, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    split at h
    · next hge =>
      cases hrest : rest.mapM (fun sk => if wD ≤ sk.col then some { sk with col := sk.col - wD } else none) with
      | none => simp [hrest] at h
      | some restF =>
        simp only [hrest, Option.bind, Option.some.injEq] at h
        subst h
        obtain ⟨_, hkt, hcmp⟩ := ih hrest
        refine ⟨rfl, fun f d hd => ?_, fun a b d₁ d₂ hd₁ hd₂ => ?_⟩
        · simp only [keyTuple, List.map_cons, List.cons.injEq]
          exact ⟨atCol_append_ge hd hge, hkt f d hd⟩
        · have hatA : Row.atCol (d₁ ++ a) k.col = Row.atCol a (k.col - wD) := atCol_append_ge hd₁ hge
          have hatB : Row.atCol (d₂ ++ b) k.col = Row.atCol b (k.col - wD) := atCol_append_ge hd₂ hge
          have hkcmp : k.compareRows (d₁ ++ a) (d₂ ++ b) = { k with col := k.col - wD }.compareRows a b := by
            simp only [SortKey.compareRows, hatA, hatB]
          simp only [compareRows, hkcmp, hcmp a b d₁ d₂ hd₁ hd₂]
    · simp at h

private theorem shiftRightSortKeys?_mem {wD : Nat} {ks ksF : List SortKey}
    (hshift : shiftRightSortKeys? wD ks = some ksF) {k : SortKey} (hk : k ∈ ks) :
    wD ≤ k.col ∧ { k with col := k.col - wD } ∈ ksF := by
  induction ks generalizing ksF with
  | nil => cases hk
  | cons k0 rest ih =>
    simp only [shiftRightSortKeys?, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hshift
    split at hshift
    · next hge =>
      cases hrest : rest.mapM (fun sk => if wD ≤ sk.col then some { sk with col := sk.col - wD } else none) with
      | none => simp [hrest] at hshift
      | some restF =>
        simp only [hrest, Option.bind, Option.some.injEq] at hshift; subst hshift
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact ⟨hge, by simp⟩
        · obtain ⟨h1, h2⟩ := ih hrest hmem
          exact ⟨h1, List.mem_cons_of_mem _ h2⟩
    · simp at hshift

private theorem remapSortKeys_swapRowExprs {wD wF : Nat} {ks ksF : List SortKey}
    (hshift : shiftRightSortKeys? wD ks = some ksF)
    (hksF : ∀ sk ∈ ksF, sk.col < wF) :
    ProjectionLaws.remapSortKeys (swapRowExprs wD wF) ks = some ksF := by
  induction ks generalizing ksF with
  | nil =>
    simp only [shiftRightSortKeys?, List.mapM_nil, Option.pure_def, Option.some.injEq] at hshift
    subst hshift; rfl
  | cons k rest ih =>
    simp only [shiftRightSortKeys?, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hshift
    split at hshift
    · next hge =>
      cases hrest : rest.mapM (fun sk => if wD ≤ sk.col then some { sk with col := sk.col - wD } else none) with
      | none => simp [hrest] at hshift
      | some restF =>
        simp only [hrest, Option.bind, Option.some.injEq] at hshift
        subst hshift
        have hlt : k.col - wD < wF := hksF { k with col := k.col - wD } (by simp)
        have hget : (swapRowExprs wD wF)[k.col]? = some (.col (k.col - wD)) := by
          unfold swapRowExprs
          have hge' : ((List.range wD).map fun c => Expr.col (wF + c)).length ≤ k.col := by
            simpa using hge
          rw [List.getElem?_append_right hge']
          simp [hlt]
        simp only [ProjectionLaws.remapSortKeys, ProjectionLaws.remapSortKey, hget,
          Option.bind_some, ih hrest (fun sk hsk => hksF sk (by simp [hsk]))]
        rfl
    · simp at hshift

/-- **Orientation 2 (`D ⋈ F`) under `KeyUniqueOn` + `KeysComparable` (Exact `=`)**. -/
theorem topK_innerJoin_right_keyUnique_eq {D F : Table} {wD wF fFk dPk offset : Nat}
    {fetch : Option Nat} {ks ksF : List SortKey} {p : Pred} {ck : List Nat}
    (hDlen : ∀ d ∈ D, d.length = wD)
    (hFlen : ∀ f ∈ F, f.length = wF)
    (hdPk : dPk < wD) (hfFk : fFk < wF)
    (hPK : StrictKey D [dPk])
    (hNN : NonNullOn F fFk)
    (hFK : ForeignKeyOn F fFk D dPk)
    (hp : p = .eq (.col dPk) (.col (wD + fFk)) ∨ p = .eq (.col (wD + fFk)) (.col dPk))
    (hshift : shiftRightSortKeys? wD ks = some ksF)
    (hksF : ∀ sk ∈ ksF, sk.col < wF)
    (hcomp : KeysComparable (· ∈ F) ksF)
    (hFKey : StrictKey F ck)
    (hFKeyCov : ck.all (fun c => (ksF.map (·.col)).contains c) = true) :
    limitRows fetch ((orderRows ks (joinRows .inner p D F none)).drop offset) =
      (joinRows .inner (.eq (.col fFk) (.col (wF + dPk)))
        (limitRows fetch ((orderRows ksF F).drop offset)) D none).map
        (project (swapRowExprs wD wF)) := by
  have hperm := joinRows_inner_right_eq_swap_perm hDlen hFlen hdPk hfFk hp
  have hremap := remapSortKeys_swapRowExprs hshift hksF
  have hprops := shiftRightSortKeys?_props hshift
  have hDF_mem : ∀ r ∈ joinRows .inner p D F none,
      ∃ d ∈ D, ∃ f ∈ F, r = d ++ f ∧ Row.atCol d dPk = Row.atCol f fFk := by
    intro r hr
    simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨⟨d, hd, f, hf, rfl⟩, ht⟩
    have hnorm : test (.eq (.col dPk) (.col (wD + fFk))) (d ++ f) = true := by
      rcases hp with rfl | rfl
      · exact ht
      · rw [test_eq_comm]; exact ht
    have hspec := test_eq_cols_iff (wF := wD) (fFk := dPk) (dPk := fFk) (d := f) (hDlen d hd) hdPk
    rw [hnorm] at hspec
    have h2 := (Bool.and_eq_true _ _ |>.mp hspec.symm).2
    exact ⟨d, hd, f, hf, rfl, (beq_iff_eq.mp h2).symm⟩
  have hcomp_DF : KeysComparable (· ∈ joinRows .inner p D F none) ks := by
    intro k hk a b ha hb hann hbnn
    rcases hDF_mem a ha with ⟨d₁, hd₁, f₁, hf₁, rfl, _⟩
    rcases hDF_mem b hb with ⟨d₂, hd₂, f₂, hf₂, rfl, _⟩
    have hshift_k := shiftRightSortKeys?_mem hshift hk
    rw [atCol_append_ge (hDlen d₁ hd₁) hshift_k.1] at hann ⊢
    rw [atCol_append_ge (hDlen d₂ hd₂) hshift_k.1] at hbnn ⊢
    exact hcomp { k with col := k.col - wD } hshift_k.2 f₁ f₂ hf₁ hf₂ hann hbnn
  have huniq_DF : KeyUniqueOn ks (joinRows .inner p D F none) := by
    intro a ha b hb hkt
    rcases hDF_mem a ha with ⟨d₁, hd₁, f₁, hf₁, rfl, hdk₁⟩
    rcases hDF_mem b hb with ⟨d₂, hd₂, f₂, hf₂, rfl, hdk₂⟩
    rw [hprops.2.1 f₁ d₁ (hDlen d₁ hd₁), hprops.2.1 f₂ d₂ (hDlen d₂ hd₂)] at hkt
    have hck_eq : ck.map (Row.atCol f₁) = ck.map (Row.atCol f₂) := by
      apply List.map_congr_left
      intro c hc
      have hcmem : c ∈ ksF.map (·.col) :=
        List.contains_iff_mem.mp (List.all_eq_true.mp hFKeyCov c hc)
      rcases List.mem_map.mp hcmem with ⟨sk, hsk, rfl⟩
      have hidx := List.idxOf_lt_length_iff.mpr hsk
      have h1 := congrArg (fun row => row[ksF.idxOf sk]?) hkt
      simp only [keyTuple, List.getElem?_map, List.getElem?_eq_getElem hidx,
        List.getElem_idxOf hidx] at h1
      dsimp only [Option.map] at h1
      exact Option.some.inj h1
    have hf_eq : f₁ = f₂ := hFKey.determines hf₁ hf₂ hck_eq
    subst hf_eq
    have hd_eq : d₁ = d₂ := hPK.determines hd₁ hd₂ (by simp [hdk₁, hdk₂])
    rw [hd_eq]
  have hexact :
      limitRows fetch ((orderRows ks (joinRows .inner p D F none)).drop offset) =
      limitRows fetch ((orderRows ks ((joinRows .inner (.eq (.col fFk) (.col (wF + dPk))) F D none).map
        (project (swapRowExprs wD wF)))).drop offset) :=
    sortSlice_exact_of_keyUnique offset fetch hcomp_DF huniq_DF hperm
  rw [hexact]
  exact topK_project_innerJoin_left_eq hFlen hfFk hPK hNN hFK (Or.inl rfl) hremap hksF

/-- **Orientation 2 (`D ⋈ F`) when `D.length ≤ 1` (Exact `=`, even with ties!)**. -/
theorem topK_innerJoin_right_atMostOne_eq {D F : Table} {wD wF fFk dPk offset : Nat}
    {fetch : Option Nat} {ks ksF : List SortKey} {p : Pred}
    (hDlen : ∀ d ∈ D, d.length = wD)
    (hFlen : ∀ f ∈ F, f.length = wF)
    (hdPk : dPk < wD) (hfFk : fFk < wF)
    (hPK : StrictKey D [dPk])
    (hNN : NonNullOn F fFk)
    (hFK : ForeignKeyOn F fFk D dPk)
    (hp : p = .eq (.col dPk) (.col (wD + fFk)) ∨ p = .eq (.col (wD + fFk)) (.col dPk))
    (hshift : shiftRightSortKeys? wD ks = some ksF)
    (hksF : ∀ sk ∈ ksF, sk.col < wF)
    (hD1 : D.length ≤ 1) :
    limitRows fetch ((orderRows ks (joinRows .inner p D F none)).drop offset) =
      (joinRows .inner (.eq (.col fFk) (.col (wF + dPk)))
        (limitRows fetch ((orderRows ksF F).drop offset)) D none).map
        (project (swapRowExprs wD wF)) := by
  have hremap := remapSortKeys_swapRowExprs hshift hksF
  have hDF_eq :
      joinRows .inner p D F none =
      (joinRows .inner (.eq (.col fFk) (.col (wF + dPk))) F D none).map
        (project (swapRowExprs wD wF)) := by
    cases D with
    | nil =>
      cases F with
      | nil => simp [joinRows]
      | cons f fs =>
        exfalso
        rcases hFK f (by simp) (hNN f (by simp)) with ⟨_, hd, _⟩
        cases hd
    | cons d0 ds =>
      cases ds with
      | cons _ _ => simp at hD1
      | nil =>
        have hd0_len : d0.length = wD := hDlen d0 (by simp)
        have hall_match : ∀ f ∈ F, Row.atCol d0 dPk = Row.atCol f fFk := by
          intro f hf
          rcases hFK f hf (hNN f hf) with ⟨d', hd', heq⟩
          simp only [List.mem_singleton] at hd'; subst hd'
          exact heq
        have hL : joinRows .inner p [d0] F none = F.map (d0 ++ ·) := by
          rw [joinRows_inner_eq_flatMap]
          simp only [limitRows, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hkeep : F.filter (fun f => test p (d0 ++ f)) = F := by
            apply List.filter_eq_self.mpr
            intro f hf
            have hnorm : test p (d0 ++ f) = test (.eq (.col dPk) (.col (wD + fFk))) (d0 ++ f) := by
              rcases hp with rfl | rfl
              · rfl
              · exact test_eq_comm _ _ _
            rw [hnorm, test_eq_cols_iff hd0_len hdPk]
            have hnn : Row.atCol d0 dPk ≠ .null := (hall_match f hf).symm ▸ hNN f hf
            simp [bne_iff_ne, hnn, (hall_match f hf).symm]
          rw [hkeep]
        have hR : joinRows .inner (.eq (.col fFk) (.col (wF + dPk))) F [d0] none = F.map (· ++ d0) := by
          have h1 := joinRows_inner_unique_match_eq_map hFlen hfFk hPK hNN hFK (Or.inl rfl)
          dsimp only at h1
          rw [h1]
          apply List.map_congr_left
          intro f hf
          simp [hall_match f hf]
        rw [hL, hR, List.map_map]
        apply List.map_congr_left
        intro f hf
        exact (project_swapRowExprs (hFlen f hf) hd0_len).symm
  rw [hDF_eq]
  exact topK_project_innerJoin_left_eq hFlen hfFk hPK hNN hFK (Or.inl rfl) hremap hksF

/-- Check whether expression `e` (over `F ⋈ D` coordinates, `wF` left) depends only on columns
    in `ksCols` (plus `D` columns when `fFk ∈ ksCols`). -/
def exprDeterminedByKeys (wF fFk : Nat) (ksCols : List Nat) : Expr → Bool
  | .lit _ => true
  | .col c =>
    if c < wF then ksCols.contains c
    else ksCols.contains fFk
  | .abs a => exprDeterminedByKeys wF fFk ksCols a
  | .add a b | .mul a b | .call _ a b =>
    exprDeterminedByKeys wF fFk ksCols a && exprDeterminedByKeys wF fFk ksCols b

private theorem exprDeterminedByKeys_eq {wF fFk dPk : Nat} {ksF : List SortKey}
    {D : Table} (hPK : StrictKey D [dPk]) {e : Expr}
    (he : exprDeterminedByKeys wF fFk (ksF.map (·.col)) e = true)
    {f₁ f₂ d₁ d₂ : Row}
    (hf₁ : f₁.length = wF) (hf₂ : f₂.length = wF)
    (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D)
    (hdk₁ : Row.atCol d₁ dPk = Row.atCol f₁ fFk)
    (hdk₂ : Row.atCol d₂ dPk = Row.atCol f₂ fFk)
    (hkt : keyTuple ksF f₁ = keyTuple ksF f₂) :
    e.eval (f₁ ++ d₁) = e.eval (f₂ ++ d₂) := by
  have hat_ks : ∀ c ∈ ksF.map (·.col), Row.atCol f₁ c = Row.atCol f₂ c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨sk, hsk, rfl⟩
    have hidx := List.idxOf_lt_length_iff.mpr hsk
    have h1 := congrArg (fun row => row[ksF.idxOf sk]?) hkt
    simp only [keyTuple, List.getElem?_map, List.getElem?_eq_getElem hidx,
      List.getElem_idxOf hidx] at h1
    dsimp only [Option.map] at h1
    exact Option.some.inj h1
  induction e with
  | lit _ => rfl
  | col c =>
    simp only [exprDeterminedByKeys] at he
    split at he
    · next hlt =>
      simp only [Expr.eval]
      rw [atCol_append_lt (hf₁.symm ▸ hlt), atCol_append_lt (hf₂.symm ▸ hlt)]
      exact hat_ks c (List.contains_iff_mem.mp he)
    · next hnotlt =>
      have hge : wF ≤ c := Nat.le_of_not_lt hnotlt
      have hfk_eq : Row.atCol f₁ fFk = Row.atCol f₂ fFk :=
        hat_ks fFk (List.contains_iff_mem.mp he)
      have hd_eq : d₁ = d₂ := hPK.determines hd₁ hd₂ (by simp [hdk₁, hdk₂, hfk_eq])
      subst hd_eq
      simp only [Expr.eval]
      rw [atCol_append_ge hf₁ hge, atCol_append_ge hf₂ hge]
  | abs a ih => simp only [Expr.eval, ih he]
  | add a b iha ihb | mul a b iha ihb | call _ a b iha ihb =>
    simp only [exprDeterminedByKeys, Bool.and_eq_true] at he
    simp only [Expr.eval, iha he.1, ihb he.2]

/-- **Orientation 2 (`D ⋈ F`) with `.project es` when `es` is key-determined (Exact `=`)**. -/
theorem topK_project_innerJoin_right_keyDetermined_eq {D F : Table} {wD wF fFk dPk offset : Nat}
    {fetch : Option Nat} {ks ks' ksF : List SortKey} {es : List Expr} {p : Pred}
    (hDlen : ∀ d ∈ D, d.length = wD)
    (hFlen : ∀ f ∈ F, f.length = wF)
    (hdPk : dPk < wD) (hfFk : fFk < wF)
    (hPK : StrictKey D [dPk])
    (hNN : NonNullOn F fFk)
    (hFK : ForeignKeyOn F fFk D dPk)
    (hp : p = .eq (.col dPk) (.col (wD + fFk)) ∨ p = .eq (.col (wD + fFk)) (.col dPk))
    (hremap : ProjectionLaws.remapSortKeys es ks = some ks')
    (hshift : shiftRightSortKeys? wD ks' = some ksF)
    (hksF : ∀ sk ∈ ksF, sk.col < wF)
    (hcomp : KeysComparable (· ∈ F) ksF)
    (hdet : (es.map (Expr.substCols (swapRowExprs wD wF))).all
      (exprDeterminedByKeys wF fFk (ksF.map (·.col))) = true) :
    let esSwap := es.map (Expr.substCols (swapRowExprs wD wF))
    limitRows fetch ((orderRows ks ((joinRows .inner p D F none).map (project es))).drop offset) =
      (joinRows .inner (.eq (.col fFk) (.col (wF + dPk)))
        (limitRows fetch ((orderRows ksF F).drop offset)) D none).map (project esSwap) := by
  intro esSwap
  have hperm := joinRows_inner_right_eq_swap_perm hDlen hFlen hdPk hfFk hp
  have hremapSwap := remapSortKeys_swapRowExprs hshift hksF
  have hprops := shiftRightSortKeys?_props hshift
  rw [← ProjectionLaws.project_sortSlice_comm es ks ks' hremap offset fetch]
  have hDF_mem : ∀ r ∈ joinRows .inner p D F none,
      ∃ d ∈ D, ∃ f ∈ F, r = d ++ f ∧ Row.atCol d dPk = Row.atCol f fFk := by
    intro r hr
    simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨⟨d, hd, f, hf, rfl⟩, ht⟩
    have hnorm : test (.eq (.col dPk) (.col (wD + fFk))) (d ++ f) = true := by
      rcases hp with rfl | rfl
      · exact ht
      · rw [test_eq_comm]; exact ht
    have hspec := test_eq_cols_iff (wF := wD) (fFk := dPk) (dPk := fFk) (d := f) (hDlen d hd) hdPk
    rw [hnorm] at hspec
    have h2 := (Bool.and_eq_true _ _ |>.mp hspec.symm).2
    exact ⟨d, hd, f, hf, rfl, (beq_iff_eq.mp h2).symm⟩
  have hcomp_DF : KeysComparable (· ∈ joinRows .inner p D F none) ks' := by
    intro k hk a b ha hb hann hbnn
    rcases hDF_mem a ha with ⟨d₁, hd₁, f₁, hf₁, rfl, _⟩
    rcases hDF_mem b hb with ⟨d₂, hd₂, f₂, hf₂, rfl, _⟩
    have hshift_k := shiftRightSortKeys?_mem hshift hk
    rw [atCol_append_ge (hDlen d₁ hd₁) hshift_k.1] at hann ⊢
    rw [atCol_append_ge (hDlen d₂ hd₂) hshift_k.1] at hbnn ⊢
    exact hcomp { k with col := k.col - wD } hshift_k.2 f₁ f₂ hf₁ hf₂ hann hbnn
  have hord_ties := orderRows_bag_to_orderModuloTies hcomp_DF hperm
  have hord_eq :
      (limitRows fetch ((orderRows ks' (joinRows .inner p D F none)).drop offset)).map (project es) =
      (limitRows fetch ((orderRows ks' ((joinRows .inner (.eq (.col fFk) (.col (wF + dPk))) F D none).map
        (project (swapRowExprs wD wF)))).drop offset)).map (project es) := by
    have hmap_eq :
        (orderRows ks' (joinRows .inner p D F none)).map (project es) =
        (orderRows ks' ((joinRows .inner (.eq (.col fFk) (.col (wF + dPk))) F D none).map
          (project (swapRowExprs wD wF)))).map (project es) := by
      have hm₁ : ∀ r ∈ orderRows ks' (joinRows .inner p D F none), r ∈ joinRows .inner p D F none :=
        fun r hr => (orderRows_perm _ _).subset hr
      have hm₂ : ∀ r ∈ orderRows ks' ((joinRows .inner (.eq (.col fFk) (.col (wF + dPk))) F D none).map
          (project (swapRowExprs wD wF))), r ∈ joinRows .inner p D F none :=
        fun r hr => (hperm.mem_iff r).mpr ((orderRows_perm _ _).subset hr)
      have hkt_eq := hord_ties.2
      clear hord_ties
      generalize orderRows ks' (joinRows .inner p D F none) = l₁ at hm₁ hkt_eq ⊢
      generalize orderRows ks' ((joinRows .inner (.eq (.col fFk) (.col (wF + dPk))) F D none).map
        (project (swapRowExprs wD wF))) = l₂ at hm₂ hkt_eq ⊢
      induction l₁ generalizing l₂ with
      | nil => cases l₂ <;> simp_all
      | cons x xs ih =>
        cases l₂ with
        | nil => simp at hkt_eq
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hkt_eq ⊢
          refine ⟨?_, ih (fun r hr => hm₁ r (by simp [hr])) ys (fun r hr => hm₂ r (by simp [hr])) hkt_eq.2⟩
          rcases hDF_mem x (hm₁ x (by simp)) with ⟨d₁, hd₁, f₁, hf₁, rfl, hdk₁⟩
          rcases hDF_mem y (hm₂ y (by simp)) with ⟨d₂, hd₂, f₂, hf₂, rfl, hdk₂⟩
          rw [hprops.2.1 f₁ d₁ (hDlen d₁ hd₁), hprops.2.1 f₂ d₂ (hDlen d₂ hd₂)] at hkt_eq
          have hp₁ : project es (d₁ ++ f₁) = project esSwap (f₁ ++ d₁) := by
            rw [← project_swapRowExprs (hFlen f₁ hf₁) (hDlen d₁ hd₁)]
            have := congrArg List.head? (ProjectionLaws.project_comp (swapRowExprs wD wF) es [f₁ ++ d₁])
            simpa [esSwap] using this
          have hp₂ : project es (d₂ ++ f₂) = project esSwap (f₂ ++ d₂) := by
            rw [← project_swapRowExprs (hFlen f₂ hf₂) (hDlen d₂ hd₂)]
            have := congrArg List.head? (ProjectionLaws.project_comp (swapRowExprs wD wF) es [f₂ ++ d₂])
            simpa [esSwap] using this
          rw [hp₁, hp₂]
          simp only [project]
          apply List.map_congr_left
          intro e he
          exact exprDeterminedByKeys_eq hPK (List.all_eq_true.mp hdet e he)
            (hFlen f₁ hf₁) (hFlen f₂ hf₂) hd₁ hd₂ hdk₁ hdk₂ hkt_eq.1
    rw [ProjectionLaws.project_slice, ProjectionLaws.project_slice, hmap_eq]
  rw [hord_eq, ← ProjectionLaws.project_sortSlice_comm (swapRowExprs wD wF) ks' ksF hremapSwap offset fetch,
      topK_innerJoin_left_eq hFlen hfFk hPK hNN hFK (Or.inl rfl) hksF,
      ProjectionLaws.project_comp]

/-! ## 4b. Order Idempotence, Stability, and Commutation Through Left-Driven Joins -/

private theorem merge_of_pairwise {α : Type} (le : α → α → Bool) :
    ∀ xs ys : List α, (xs ++ ys).Pairwise (fun a b => le a b = true) →
      List.merge xs ys le = xs ++ ys
  | [], ys, _ => by simp [List.merge]
  | x :: xs, [], _ => by simp [List.merge]
  | x :: xs, y :: ys, h => by
    simp only [List.cons_append, List.pairwise_cons] at h
    have hxy : le x y = true := h.1 y (by simp)
    simp only [List.merge, hxy, ↓reduceIte, List.cons_append, List.cons.injEq, true_and]
    exact merge_of_pairwise le xs (y :: ys) h.2

private theorem mergeSort_of_pairwise {α : Type} (le : α → α → Bool) (l : List α)
    (h : l.Pairwise (fun a b => le a b = true)) :
    l.mergeSort le = l := by
  have hgo : ∀ (n : Nat) (xs : List α), xs.length ≤ n →
      xs.Pairwise (fun a b => le a b = true) → xs.mergeSort le = xs := by
    intro n
    induction n with
    | zero =>
      intro xs hle _
      cases xs with
      | nil => simp [List.mergeSort]
      | cons _ _ => simp at hle
    | succ n ih =>
      intro xs hle hpw
      match xs with
      | [] => simp [List.mergeSort.eq_1]
      | [a] => simp [List.mergeSort.eq_2]
      | a :: b :: rest =>
        rw [List.mergeSort.eq_3]
        simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd,
          List.length_cons]
        set m := (rest.length + 1 + 1 + 1) / 2
        set l1 := List.take m (a :: b :: rest)
        set l2 := List.drop m (a :: b :: rest)
        have hsplit : l1 ++ l2 = a :: b :: rest := List.take_append_drop m (a :: b :: rest)
        have hpw12 : (l1 ++ l2).Pairwise (fun x y => le x y = true) := hsplit ▸ hpw
        have hpw1 : l1.Pairwise (fun x y => le x y = true) := (List.pairwise_append.mp hpw12).1
        have hpw2 : l2.Pairwise (fun x y => le x y = true) := (List.pairwise_append.mp hpw12).2.1
        have h1len : l1.length ≤ n := by
          simp only [l1, List.length_take, List.length_cons] at hle ⊢; omega
        have h2len : l2.length ≤ n := by
          simp only [l2, List.length_drop, List.length_cons] at hle ⊢; omega
        rw [ih l1 h1len hpw1, ih l2 h2len hpw2, merge_of_pairwise le l1 l2 hpw12, hsplit]
  exact hgo l.length l (Nat.le_refl _) h

/-- Sorting an already-ordered table (even with ties) is an exact identity (`=`). -/
theorem orderRows_of_pairwise {ks : List SortKey} {l : Table}
    (hpw : l.Pairwise (fun a b => compareRows a b ks ≠ .gt)) :
    orderRows ks l = l := by
  unfold orderRows
  split
  · rfl
  · exact mergeSort_of_pairwise (fun a b => compareRows a b ks != .gt) l
      (hpw.imp fun h => by simpa [bne_iff_ne] using h)

/-- Re-sorting any `OFFSET` / `LIMIT` slice of `orderRows ks inp` by `ks` is an exact identity (`=`)
    whenever `KeysComparable (· ∈ inp) ks`. -/
theorem orderRows_sortSlice_idempotent {ks : List SortKey} {inp : Table}
    (hc : KeysComparable (· ∈ inp) ks) (offset : Nat) (fetch : Option Nat) :
    orderRows ks (limitRows fetch ((orderRows ks inp).drop offset)) =
      limitRows fetch ((orderRows ks inp).drop offset) := by
  have hpw0 : (orderRows ks inp).Pairwise (fun a b => compareRows a b ks ≠ .gt) :=
    orderRows_sorted hc
  have hpw1 : ((orderRows ks inp).drop offset).Pairwise (fun a b => compareRows a b ks ≠ .gt) :=
    hpw0.sublist (List.drop_sublist offset _)
  have hpw2 : (limitRows fetch ((orderRows ks inp).drop offset)).Pairwise
      (fun a b => compareRows a b ks ≠ .gt) := by
    cases fetch with
    | none => exact hpw1
    | some k => exact hpw1.sublist (List.take_sublist k _)
  exact orderRows_of_pairwise hpw2

private theorem merge_filter_eq {P : Row → Prop} {cmp : Row → Row → Ordering}
    (h : TotalPreorderOn P cmp) {r : Row} (hr : P r) :
    ∀ (xs ys : Table),
      (∀ x ∈ xs, P x) → (∀ y ∈ ys, P y) →
      xs.Pairwise (fun a b => cmp a b ≠ .gt) →
      ys.Pairwise (fun a b => cmp a b ≠ .gt) →
      (List.merge xs ys (fun a b => cmp a b != .gt)).filter (fun z => cmp z r == .eq) =
        xs.filter (fun z => cmp z r == .eq) ++ ys.filter (fun z => cmp z r == .eq)
  | [], ys, _, _, _, _ => by simp [List.merge]
  | x :: xs, [], _, _, _, _ => by simp [List.merge]
  | x :: xs, y :: ys, hxs, hys, hpwX, hpwY => by
    simp only [List.merge]
    cases hle : (cmp x y != .gt) with
    | true =>
      simp only [↓reduceIte]
      have ih := merge_filter_eq h hr xs (y :: ys)
        (fun a ha => hxs a (by simp [ha])) hys (List.pairwise_cons.mp hpwX).2 hpwY
      rw [List.filter_cons, ih]
      conv_rhs => rw [List.filter_cons]
      cases (cmp x r == .eq) <;> simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := merge_filter_eq h hr (x :: xs) ys
        hxs (fun b hb => hys b (by simp [hb])) hpwX (List.pairwise_cons.mp hpwY).2
      rw [List.filter_cons, ih]
      conv_rhs => rhs; rw [List.filter_cons]
      cases hyr : (cmp y r == .eq) with
      | false => simp
      | true =>
        have hyr' : cmp y r = .eq := beq_iff_eq.mp hyr
        have hxy_gt : cmp x y = .gt := by
          cases hxy : cmp x y <;> simp [hxy] at hle; rfl
        have hxP : P x := hxs x (by simp)
        have hyP : P y := hys y (by simp)
        have hyx_lt : cmp y x = .lt := (h.gt_iff_lt hxP hyP).mp hxy_gt
        have hnil : (x :: xs).filter (fun z => cmp z r == .eq) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz hzr
          have hzP : P z := hxs z hz
          have hxz_le : cmp x z ≠ .gt := by
            rcases List.mem_cons.mp hz with rfl | hz'
            · simp [h.refl hxP]
            · exact (List.pairwise_cons.mp hpwX).1 z hz'
          have hyz_lt : cmp y z = .lt := h.lt_of_lt_of_le hyP hxP hzP hyx_lt hxz_le
          have hzr' : cmp z r = .eq := beq_iff_eq.mp hzr
          have hrz' : cmp r z = .eq := by rw [h.swap z r hzP hr, hzr']; rfl
          have hyz_eq : cmp y z = .eq := h.eq_trans hyP hr hzP hyr' hrz'
          rw [hyz_lt] at hyz_eq
          cases hyz_eq
        simp [hnil]

private theorem mergeSort_sorted_on {P : Row → Prop} {cmp : Row → Row → Ordering}
    (h : TotalPreorderOn P cmp) (l : Table) (hl : ∀ x ∈ l, P x) :
    (l.mergeSort (fun a b => cmp a b != .gt)).Pairwise (fun a b => cmp a b ≠ .gt) := by
  let Sub := { x : Row // P x }
  let leSub : Sub → Sub → Bool := fun a b => cmp a.val b.val != .gt
  let leRow : Row → Row → Bool := fun a b => cmp a b != .gt
  have htrans : ∀ a b c : Sub, leSub a b = true → leSub b c = true → leSub a c = true := by
    intro a b c hab hbc
    simp only [leSub, bne_iff_ne, ne_eq] at hab hbc ⊢
    exact h.trans a.val b.val c.val a.property b.property c.property hab hbc
  have htotal : ∀ a b : Sub, (leSub a b || leSub b a) = true := by
    intro a b
    simp only [leSub, Bool.or_eq_true, bne_iff_ne, ne_eq]
    rw [h.swap a.val b.val a.property b.property]
    cases cmp a.val b.val <;> simp [Ordering.swap]
  let subL : List Sub := l.pmap Subtype.mk hl
  have hmap_id : subL.map Subtype.val = l := by
    simp [subL, List.map_pmap]
  have hpw : (subL.mergeSort leSub).Pairwise (fun a b => leSub a b = true) :=
    List.sorted_mergeSort htrans htotal subL
  have hcomm : (subL.mergeSort leSub).map Subtype.val = l.mergeSort leRow := by
    rw [List.mergeSort_map_comm Subtype.val leSub leRow (fun _ _ => rfl), hmap_id]
  rw [← hcomm, List.pairwise_map]
  exact hpw.imp fun hp => by simpa [leSub, bne_iff_ne] using hp

private theorem mergeSort_filter_eq {P : Row → Prop} {cmp : Row → Row → Ordering}
    (h : TotalPreorderOn P cmp) {r : Row} (hr : P r) (l : Table) (hl : ∀ x ∈ l, P x) :
    (l.mergeSort (fun a b => cmp a b != .gt)).filter (fun z => cmp z r == .eq) =
      l.filter (fun z => cmp z r == .eq) := by
  have hgo : ∀ (n : Nat) (xs : Table), xs.length ≤ n → (∀ x ∈ xs, P x) →
      (xs.mergeSort (fun a b => cmp a b != .gt)).filter (fun z => cmp z r == .eq) =
        xs.filter (fun z => cmp z r == .eq) := by
    intro n
    induction n with
    | zero =>
      intro xs hle _
      cases xs with
      | nil => simp [List.mergeSort]
      | cons _ _ => simp at hle
    | succ n ih =>
      intro xs hle hxs
      match xs with
      | [] => simp [List.mergeSort.eq_1]
      | [a] => simp [List.mergeSort.eq_2]
      | a :: b :: rest =>
        rw [List.mergeSort.eq_3]
        simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd,
          List.length_cons]
        set m := (rest.length + 1 + 1 + 1) / 2
        set l1 := List.take m (a :: b :: rest)
        set l2 := List.drop m (a :: b :: rest)
        have hsplit : l1 ++ l2 = a :: b :: rest := List.take_append_drop m (a :: b :: rest)
        have hl1P : ∀ x ∈ l1, P x := fun x hx => hxs x (List.mem_of_mem_take hx)
        have hl2P : ∀ x ∈ l2, P x := fun x hx => hxs x (List.mem_of_mem_drop hx)
        have h1len : l1.length ≤ n := by
          simp only [l1, List.length_take, List.length_cons] at hle ⊢; omega
        have h2len : l2.length ≤ n := by
          simp only [l2, List.length_drop, List.length_cons] at hle ⊢; omega
        have hms1P : ∀ x ∈ l1.mergeSort (fun a b => cmp a b != .gt), P x :=
          fun x hx => hl1P x ((List.mergeSort_perm l1 _).subset hx)
        have hms2P : ∀ x ∈ l2.mergeSort (fun a b => cmp a b != .gt), P x :=
          fun x hx => hl2P x ((List.mergeSort_perm l2 _).subset hx)
        rw [merge_filter_eq h hr _ _ hms1P hms2P
              (mergeSort_sorted_on h l1 hl1P) (mergeSort_sorted_on h l2 hl2P),
            ih l1 h1len hl1P, ih l2 h2len hl2P, ← List.filter_append, hsplit]
  exact hgo l.length l (Nat.le_refl _) hl

/-- Stability of `orderRows`: every key-equivalence class preserves its exact input order. -/
theorem orderRows_filter_eq {ks : List SortKey} {t : Table}
    (hc : KeysComparable (· ∈ t) ks) {r : Row} (hr : r ∈ t) :
    (orderRows ks t).filter (fun z => compareRows z r ks == .eq) =
      t.filter (fun z => compareRows z r ks == .eq) := by
  unfold orderRows
  split
  · rfl
  · exact mergeSort_filter_eq (compareRows_totalPreorderOn hc) hr t (fun _ h => h)

private theorem sorted_eq_of_perm_filter_eq {P : Row → Prop} {cmp : Row → Row → Ordering}
    (h : TotalPreorderOn P cmp) :
    ∀ {l₁ l₂ : Table},
      (∀ x ∈ l₁, P x) → (∀ x ∈ l₂, P x) →
      l₁.Pairwise (fun a b => cmp a b ≠ .gt) →
      l₂.Pairwise (fun a b => cmp a b ≠ .gt) →
      l₁.Perm l₂ →
      (∀ r ∈ l₁, l₁.filter (fun z => cmp z r == .eq) = l₂.filter (fun z => cmp z r == .eq)) →
      l₁ = l₂
  | [], l₂, _, _, _, _, hp, _ => List.Perm.nil_eq hp
  | x :: xs, [], _, _, _, _, hp, _ => nomatch (List.Perm.nil_eq hp.symm)
  | x :: xs, y :: ys, h₁, h₂, hpw₁, hpw₂, hp, hfilt => by
    have hties := sorted_perm_ties h h₁ h₂ hpw₁ hpw₂ hp
    have hxy_eq : cmp x y = .eq := (List.forall₂_cons.mp hties).1
    have hxP : P x := h₁ x (by simp)
    have hyP : P y := h₂ y (by simp)
    have hyx_eq : cmp y x = .eq := by rw [h.swap x y hxP hyP, hxy_eq]; rfl
    have hfx := hfilt x (by simp)
    simp only [List.filter_cons, h.refl hxP, hyx_eq, beq_self_eq_true, ↓reduceIte,
      List.cons.injEq] at hfx
    rcases hfx with ⟨rfl, _⟩
    have hxs_perm : xs.Perm ys := (List.perm_cons x).mp hp
    have hxs_filt : ∀ r ∈ xs, xs.filter (fun z => cmp z r == .eq) = ys.filter (fun z => cmp z r == .eq) := by
      intro r hr
      have hfr := hfilt r (by simp [hr])
      simp only [List.filter_cons] at hfr
      split at hfr
      · exact (List.cons.inj hfr).2
      · exact hfr
    exact congrArg (x :: ·) (sorted_eq_of_perm_filter_eq h
      (fun a ha => h₁ a (by simp [ha])) (fun b hb => h₂ b (by simp [hb]))
      (List.pairwise_cons.mp hpw₁).2 (List.pairwise_cons.mp hpw₂).2 hxs_perm hxs_filt)

private theorem compareRows_append_left {a b sa sb : Row} {w : Nat}
    (ha : a.length = w) (hb : b.length = w) {ks : List SortKey}
    (hks : ∀ sk ∈ ks, sk.col < w) :
    compareRows (a ++ sa) (b ++ sb) ks = compareRows a b ks := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    have hk : k.col < w := hks k (by simp)
    have h1 : Row.atCol (a ++ sa) k.col = Row.atCol a k.col := atCol_append_lt (ha.symm ▸ hk)
    have h2 : Row.atCol (b ++ sb) k.col = Row.atCol b k.col := atCol_append_lt (hb.symm ▸ hk)
    have hkc : k.compareRows (a ++ sa) (b ++ sb) = k.compareRows a b := by
      simp only [SortKey.compareRows, h1, h2]
    simp only [compareRows, hkc, ih (fun sk hsk => hks sk (by simp [hsk]))]

private theorem flatMap_hits_pairwise {S : Table} {wR : Nat} {ks : List SortKey} {p : Pred}
    (hks : ∀ sk ∈ ks, sk.col < wR) :
    ∀ {xs : Table}, (∀ r ∈ xs, r.length = wR) →
      xs.Pairwise (fun a b => compareRows a b ks ≠ .gt) →
      (xs.flatMap fun r => (S.filter fun s => test p (r ++ s)).map (r ++ ·)).Pairwise
        (fun a b => compareRows a b ks ≠ .gt)
  | [], _, _ => List.Pairwise.nil
  | r :: rs, hlen, hpw => by
    simp only [List.flatMap_cons]
    have hrlen : r.length = wR := hlen r (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    rw [List.pairwise_append]
    refine ⟨?_, flatMap_hits_pairwise hks (fun x hx => hlen x (by simp [hx])) hpw_cons.2, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
        rw [compareRows_append_left hrlen hrlen hks, compareRows_self]
        decide
    · intro x hx y hy
      rcases List.mem_map.mp hx with ⟨sx, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨r', hr', hy'⟩
      rcases List.mem_map.mp hy' with ⟨sy, _, rfl⟩
      rw [compareRows_append_left hrlen (hlen r' (by simp [hr'])) hks]
      exact hpw_cons.1 r' hr'

/-- Sorting an inner join `R ⋈ S` by `R`-only keys commutes **exactly (`=`)** with sorting `R`
    first, without requiring uniqueness on `R` or `S`, whenever `KeysComparable (· ∈ R) ks`. -/
theorem orderRows_innerJoin_left_comm {R S : Table} {wR : Nat} {ks : List SortKey} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hks : ∀ sk ∈ ks, sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks) :
    orderRows ks (joinRows .inner p R S none) =
      joinRows .inner p (orderRows ks R) S none := by
  let hits : Row → Table := fun r => (S.filter fun s => test p (r ++ s)).map (r ++ ·)
  rw [joinRows_inner_eq_flatMap, joinRows_inner_eq_flatMap]
  simp only [limitRows]
  let J := R.flatMap hits
  let LHS := orderRows ks J
  let RHS := (orderRows ks R).flatMap hits
  have hJ_mem : ∀ z ∈ J, ∃ r ∈ R, ∃ s ∈ S, z = r ++ s := by
    intro z hz
    rcases List.mem_flatMap.mp hz with ⟨r, hr, hz'⟩
    rcases List.mem_map.mp hz' with ⟨s, hs, rfl⟩
    exact ⟨r, hr, s, (List.mem_filter.mp hs).1, rfl⟩
  have hcomp_J : KeysComparable (· ∈ J) ks := by
    intro k hk a b ha hb hann hbnn
    rcases hJ_mem a ha with ⟨ra, hra, sa, _, rfl⟩
    rcases hJ_mem b hb with ⟨rb, hrb, sb, _, rfl⟩
    have hlt := hks k hk
    rw [atCol_append_lt ((hRlen ra hra).symm ▸ hlt)] at hann ⊢
    rw [atCol_append_lt ((hRlen rb hrb).symm ▸ hlt)] at hbnn ⊢
    exact hcomp k hk ra rb hra hrb hann hbnn
  have hperm_JR : J.Perm RHS := (orderRows_perm ks R).symm.flatMap (fun _ _ => List.Perm.refl _)
  have hperm : LHS.Perm RHS := (orderRows_perm ks J).trans hperm_JR
  have hpw_L : LHS.Pairwise (fun a b => compareRows a b ks ≠ .gt) := orderRows_sorted hcomp_J
  have hpw_R : RHS.Pairwise (fun a b => compareRows a b ks ≠ .gt) :=
    flatMap_hits_pairwise hks
      (fun r hr => hRlen r ((orderRows_perm ks R).subset hr)) (orderRows_sorted hcomp)
  have hfilt_flatMap : ∀ (xs : Table), (∀ r ∈ xs, r.length = wR) →
      ∀ (r0 s0 : Row), r0.length = wR →
      (xs.flatMap hits).filter (fun z => compareRows z (r0 ++ s0) ks == .eq) =
        (xs.filter (fun r => compareRows r r0 ks == .eq)).flatMap hits := by
    intro xs hxs r0 s0 hr0
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.filter_cons]
      have hrlen : r.length = wR := hxs r (by simp)
      have hhits_filt :
          (hits r).filter (fun z => compareRows z (r0 ++ s0) ks == .eq) =
            if compareRows r r0 ks == .eq then hits r else [] := by
        cases hcond : (compareRows r r0 ks == .eq) with
        | true =>
          simp only [↓reduceIte]
          apply List.filter_eq_self.mpr
          intro z hz
          rcases List.mem_map.mp hz with ⟨s, _, rfl⟩
          rw [compareRows_append_left hrlen hr0 hks]
          exact hcond
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply List.filter_eq_nil_iff.mpr
          intro z hz
          rcases List.mem_map.mp hz with ⟨s, _, rfl⟩
          rw [compareRows_append_left hrlen hr0 hks]
          simp [hcond]
      rw [hhits_filt, ih (fun x hx => hxs x (by simp [hx]))]
      cases (compareRows r r0 ks == .eq) <;> simp
  apply sorted_eq_of_perm_filter_eq (compareRows_totalPreorderOn hcomp_J)
    (fun z hz => (orderRows_perm ks J).subset hz)
    (fun z hz => (hperm_JR.mem_iff).mpr hz)
    hpw_L hpw_R hperm
  intro z hz
  have hzJ : z ∈ J := (orderRows_perm ks J).subset hz
  rcases hJ_mem z hzJ with ⟨r0, hr0, s0, _, rfl⟩
  rw [orderRows_filter_eq hcomp_J hzJ,
      hfilt_flatMap R hRlen r0 s0 (hRlen r0 hr0),
      ← orderRows_filter_eq hcomp hr0,
      ← hfilt_flatMap (orderRows ks R) (fun r hr => hRlen r ((orderRows_perm ks R).subset hr))
        r0 s0 (hRlen r0 hr0)]

/-- **Rule A outer-order preservation**: wrapping an outer `.sort ks 0 none` around `TopK(F) ⋈ D`
    is an exact identity (`=`) whenever `KeysComparable (· ∈ F) ks`. -/
theorem topK_innerJoin_left_outerSort_eq {F D : Table} {wF fFk dPk offset : Nat}
    {fetch : Option Nat} {ks : List SortKey} {p : Pred}
    (hFlen : ∀ f ∈ F, f.length = wF)
    (hfFk : fFk < wF)
    (hPK : StrictKey D [dPk])
    (hNN : NonNullOn F fFk)
    (hFK : ForeignKeyOn F fFk D dPk)
    (hp : p = .eq (.col fFk) (.col (wF + dPk)) ∨ p = .eq (.col (wF + dPk)) (.col fFk))
    (hks : ∀ sk ∈ ks, sk.col < wF)
    (hcomp : KeysComparable (· ∈ F) ks) :
    limitRows fetch ((orderRows ks (joinRows .inner p F D none)).drop offset) =
      orderRows ks (joinRows .inner p (limitRows fetch ((orderRows ks F).drop offset)) D none) := by
  have hcompJ : KeysComparable (· ∈ joinRows .inner p F D none) ks := by
    intro k hk a b ha hb hann hbnn
    simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at ha hb
    rcases ha.1 with ⟨fa, hfa, _, _, rfl⟩
    rcases hb.1 with ⟨fb, hfb, _, _, rfl⟩
    have hlt := hks k hk
    rw [atCol_append_lt ((hFlen fa hfa).symm ▸ hlt)] at hann ⊢
    rw [atCol_append_lt ((hFlen fb hfb).symm ▸ hlt)] at hbnn ⊢
    exact hcomp k hk fa fb hfa hfb hann hbnn
  rw [← topK_innerJoin_left_eq hFlen hfFk hPK hNN hFK hp hks,
      orderRows_sortSlice_idempotent hcompJ offset fetch]

/-! ## 4c. Rule B — Top-K Pushdown Through LEFT JOIN (`TopK(R ⟕ S) = TopK(R) ⟕ S`) -/

private theorem filter_length_le_one_of_strictKey {S : Table} {sPk : Nat}
    (hPK : StrictKey S [sPk]) (v : Cell) :
    (S.filter fun s => Row.atCol s sPk == v).length ≤ 1 := by
  induction S with
  | nil => simp
  | cons s ss ih =>
    rw [StrictKey, List.map_cons, List.nodup_cons] at hPK
    simp only [List.filter_cons]
    by_cases hsv : Row.atCol s sPk = v
    · have hbeq : (Row.atCol s sPk == v) = true := beq_iff_eq.mpr hsv
      simp only [hbeq, ↓reduceIte, List.length_cons]
      have hnil : ss.filter (fun s' => Row.atCol s' sPk == v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s' hs' hcond
        have hs'v : Row.atCol s' sPk = v := beq_iff_eq.mp hcond
        exact hPK.1 (List.mem_map.mpr ⟨s', hs', by simp [hsv, hs'v]⟩)
      simp [hnil]
    · have hbeq : (Row.atCol s sPk == v) = false := beq_false_of_ne hsv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hPK.2

/-- Under `StrictKey S [sPk]` (NO foreign-key completeness or non-nullability needed!), every row
    `r ∈ R` produces **EXACTLY ONE** row in `R ⟕ S`, so `joinRows (.left rw) p R S none` is
    literally `R.map extLeft`. -/
theorem joinRows_left_atMostOne_eq_map {R S : Table} {wR rw rFk sPk : Nat} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hrFk : rFk < wR)
    (hPK : StrictKey S [sPk])
    (hp : p = .eq (.col rFk) (.col (wR + sPk)) ∨ p = .eq (.col (wR + sPk)) (.col rFk)) :
    let extLeft : Row → Row := fun r =>
      r ++ ((S.filter fun s => test p (r ++ s)).head?.getD (List.replicate rw .null))
    joinRows (.left rw) p R S none = R.map extLeft := by
  intro extLeft
  simp only [joinRows, limitRows]
  have hgo : ∀ (xs : Table), (∀ r ∈ xs, r.length = wR) →
      (xs.flatMap fun r => extend r (some rw) (S.filter fun s => test p (r ++ s))) = xs.map extLeft := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro hxs
      have hrlen : r.length = wR := hxs r (by simp)
      have hlen1 : (S.filter fun s => test p (r ++ s)).length ≤ 1 := by
        by_cases hnn : Row.atCol r rFk = .null
        · have hnil : S.filter (fun s => test p (r ++ s)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro s _ ht
            have hnorm : test p (r ++ s) = test (.eq (.col rFk) (.col (wR + sPk))) (r ++ s) := by
              rcases hp with rfl | rfl
              · rfl
              · exact test_eq_comm _ _ _
            rw [hnorm, test_eq_cols_iff hrlen hrFk] at ht
            simp [hnn] at ht
          simp [hnil]
        · have hcong : S.filter (fun s => test p (r ++ s)) =
              S.filter (fun s => Row.atCol s sPk == Row.atCol r rFk) := by
            apply List.filter_congr
            intro s _
            have hnorm : test p (r ++ s) = test (.eq (.col rFk) (.col (wR + sPk))) (r ++ s) := by
              rcases hp with rfl | rfl
              · rfl
              · exact test_eq_comm _ _ _
            rw [hnorm, test_eq_cols_iff hrlen hrFk]
            simp [bne_iff_ne, hnn]
          rw [hcong]
          exact filter_length_le_one_of_strictKey hPK (Row.atCol r rFk)
      simp only [List.flatMap_cons, List.map_cons]
      have hhead : extend r (some rw) (S.filter fun s => test p (r ++ s)) = [extLeft r] := by
        dsimp only [extLeft]
        cases hfilt : S.filter (fun s => test p (r ++ s)) with
        | nil => rfl
        | cons s rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rw [hfilt] at hlen1; simp at hlen1
      rw [hhead, List.singleton_append, ih (fun x hx => hxs x (by simp [hx]))]
  exact hgo R hRlen

/-- **Rule B — Top-K Pushdown Through a LEFT JOIN (Exact `=`)**.

Requires ONLY `StrictKey S [sPk]` — NO foreign-key completeness or non-nullability needed! -/
theorem topK_leftJoin_eq {R S : Table} {wR rw rFk sPk offset : Nat}
    {fetch : Option Nat} {ks : List SortKey} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hrFk : rFk < wR)
    (hPK : StrictKey S [sPk])
    (hp : p = .eq (.col rFk) (.col (wR + sPk)) ∨ p = .eq (.col (wR + sPk)) (.col rFk))
    (hks : ∀ sk ∈ ks, sk.col < wR) :
    limitRows fetch ((orderRows ks (joinRows (.left rw) p R S none)).drop offset) =
      joinRows (.left rw) p (limitRows fetch ((orderRows ks R).drop offset)) S none := by
  let extLeft : Row → Row := fun r =>
    r ++ ((S.filter fun s => test p (r ++ s)).head?.getD (List.replicate rw .null))
  have hJ : joinRows (.left rw) p R S none = R.map extLeft :=
    joinRows_left_atMostOne_eq_map hRlen hrFk hPK hp
  have hord : orderRows ks (R.map extLeft) = (orderRows ks R).map extLeft := by
    apply orderRows_map_comm_on rfl
    intro a ha b hb
    exact compareRows_append_left (hRlen a ha) (hRlen b hb) hks
  have hsub : ∀ r ∈ limitRows fetch ((orderRows ks R).drop offset), r ∈ R := by
    intro r hr
    have h1 : r ∈ (orderRows ks R).drop offset := by
      cases fetch with
      | none => exact hr
      | some _ => exact List.mem_of_mem_take hr
    exact (orderRows_perm ks R).subset (List.mem_of_mem_drop h1)
  have hJ_top :
      joinRows (.left rw) p (limitRows fetch ((orderRows ks R).drop offset)) S none =
        (limitRows fetch ((orderRows ks R).drop offset)).map extLeft :=
    joinRows_left_atMostOne_eq_map (fun r hr => hRlen r (hsub r hr)) hrFk hPK hp
  rw [hJ, hord, ← List.map_drop, limitRows_map_comm, hJ_top]

/-- **Rule B with an intervening column-forwarding `.project es` (Exact `=`)**. -/
theorem topK_project_leftJoin_eq {R S : Table} {wR rw rFk sPk offset : Nat}
    {fetch : Option Nat} {ks ks' : List SortKey} {es : List Expr} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hrFk : rFk < wR)
    (hPK : StrictKey S [sPk])
    (hp : p = .eq (.col rFk) (.col (wR + sPk)) ∨ p = .eq (.col (wR + sPk)) (.col rFk))
    (hremap : ProjectionLaws.remapSortKeys es ks = some ks')
    (hks' : ∀ sk ∈ ks', sk.col < wR) :
    limitRows fetch ((orderRows ks ((joinRows (.left rw) p R S none).map (project es))).drop offset) =
      (joinRows (.left rw) p (limitRows fetch ((orderRows ks' R).drop offset)) S none).map (project es) := by
  rw [← ProjectionLaws.project_sortSlice_comm es ks ks' hremap offset fetch,
      topK_leftJoin_eq hRlen hrFk hPK hp hks']

/-! ## 4d. Rule D & Rule C — Top-K Through Minimum Join Multiplicity & One-to-Many Joins -/

/-- Ceiling-division bound: for `m ≥ 1`, `n ≤ ⌈n / m⌉ * m`. -/
theorem le_ceilDiv_mul (n m : Nat) (hm : 1 ≤ m) :
    n ≤ ((n + m - 1) / m) * m := by
  have hdiv := Nat.div_add_mod (n + m - 1) m
  have hmod := Nat.mod_lt (n + m - 1) (by omega : 0 < m)
  rw [Nat.mul_comm] at hdiv
  omega

private theorem flatMap_length_ge {α β : Type} (f : α → List β) (m : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, m ≤ (f x).length) → xs.length * m ≤ (xs.flatMap f).length
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have hxs := flatMap_length_ge f m xs (fun y hy => h y (by simp [hy]))
    omega

/-- **Rule D — Top-K Through Minimum Join Multiplicity (Exact `=`, general `offset` & `k`)**.

When `m_min ≥ 1`, every `r ∈ R` has at least `m_min` matches in `S`, and `KeysComparable (· ∈ R) ks`,
taking only `K_inner = ⌈(offset + k) / m_min⌉` rows from `R` before joining with `S` and re-taking
`offset`/`k` produces the **EXACT** same list (`=`) as `TopK(R ⋈ S)`. -/
theorem topK_innerJoin_minMultiplicity_eq {R S : Table} {wR offset k m_min : Nat}
    {ks : List SortKey} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hks : ∀ sk ∈ ks, sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks)
    (hm_pos : 1 ≤ m_min)
    (hmult : ∀ r ∈ R, m_min ≤ (S.filter fun s => test p (r ++ s)).length) :
    let kInner := (offset + k + m_min - 1) / m_min
    limitRows (some k) ((orderRows ks (joinRows .inner p R S none)).drop offset) =
      limitRows (some k) ((orderRows ks
        (joinRows .inner p (limitRows (some kInner) ((orderRows ks R).drop 0)) S none)).drop offset) := by
  intro kInner
  let hits : Row → Table := fun r => (S.filter fun s => test p (r ++ s)).map (r ++ ·)
  let Rs := orderRows ks R
  let Rtop := Rs.take kInner
  let Rrest := Rs.drop kInner
  have hL : orderRows ks (joinRows .inner p R S none) = Rs.flatMap hits := by
    rw [orderRows_innerJoin_left_comm hRlen hks hcomp, joinRows_inner_eq_flatMap]
    rfl
  have hRtop_sub : ∀ r ∈ Rtop, r ∈ R :=
    fun r hr => (orderRows_perm ks R).subset (List.mem_of_mem_take hr)
  have hRtop_pw : Rtop.Pairwise (fun a b => compareRows a b ks ≠ .gt) :=
    (orderRows_sorted hcomp).sublist (List.take_sublist kInner Rs)
  have hR : orderRows ks
      (joinRows .inner p (limitRows (some kInner) (Rs.drop 0)) S none) = Rtop.flatMap hits := by
    simp only [limitRows, List.drop_zero]
    rw [joinRows_inner_eq_flatMap]
    simp only [limitRows]
    exact orderRows_of_pairwise (flatMap_hits_pairwise hks
      (fun r hr => hRlen r (hRtop_sub r hr)) hRtop_pw)
  rw [hL, hR]
  simp only [limitRows]
  have hsplit : Rs = Rtop ++ Rrest := (List.take_append_drop kInner Rs).symm
  rw [hsplit, List.flatMap_append]
  by_cases hlen : Rs.length ≤ kInner
  · have hrest_nil : Rrest = [] := List.drop_eq_nil_of_le hlen
    simp [hrest_nil]
  · have hk_le : kInner ≤ Rs.length := Nat.le_of_not_le hlen
    have hRtop_len : Rtop.length = kInner := List.length_take_of_le hk_le
    have hhits_ge : ∀ r ∈ Rtop, m_min ≤ (hits r).length := by
      intro r hr
      simp only [hits, List.length_map]
      exact hmult r (hRtop_sub r hr)
    have hA_ge : offset + k ≤ (Rtop.flatMap hits).length := by
      have h1 := flatMap_length_ge hits m_min Rtop hhits_ge
      rw [hRtop_len] at h1
      exact Nat.le_trans (le_ceilDiv_mul (offset + k) m_min hm_pos) h1
    rw [List.drop_append_of_le_length (by omega : offset ≤ (Rtop.flatMap hits).length),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- **Rule D (`offset = 0` form, `K_inner = ⌈k / m_min⌉`, Exact `=`)**. -/
theorem topK_innerJoin_minMultiplicity_take_eq {R S : Table} {wR k m_min : Nat}
    {ks : List SortKey} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hks : ∀ sk ∈ ks, sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks)
    (hm_pos : 1 ≤ m_min)
    (hmult : ∀ r ∈ R, m_min ≤ (S.filter fun s => test p (r ++ s)).length) :
    (orderRows ks (joinRows .inner p R S none)).take k =
      (orderRows ks (joinRows .inner p ((orderRows ks R).take ((k + m_min - 1) / m_min)) S none)).take k := by
  simpa [limitRows] using
    topK_innerJoin_minMultiplicity_eq (offset := 0) (k := k) hRlen hks hcomp hm_pos hmult

/-- **Rule D with an intervening column-forwarding `.project es` (Exact `=`)**. -/
theorem topK_project_innerJoin_minMultiplicity_eq {R S : Table} {wR offset k m_min : Nat}
    {ks ks' : List SortKey} {es : List Expr} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hremap : ProjectionLaws.remapSortKeys es ks = some ks')
    (hks' : ∀ sk ∈ ks', sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks')
    (hm_pos : 1 ≤ m_min)
    (hmult : ∀ r ∈ R, m_min ≤ (S.filter fun s => test p (r ++ s)).length) :
    let kInner := (offset + k + m_min - 1) / m_min
    limitRows (some k) ((orderRows ks ((joinRows .inner p R S none).map (project es))).drop offset) =
      limitRows (some k) ((orderRows ks
        ((joinRows .inner p (limitRows (some kInner) ((orderRows ks' R).drop 0)) S none).map
          (project es))).drop offset) := by
  intro kInner
  rw [← ProjectionLaws.project_sortSlice_comm es ks ks' hremap offset (some k),
      ← ProjectionLaws.project_sortSlice_comm es ks ks' hremap offset (some k),
      topK_innerJoin_minMultiplicity_eq (offset := offset) (k := k) hRlen hks' hcomp hm_pos hmult]

/-- **Rule C — Top-K Through a One-to-Many Inner Join (`m_min = 1`, Exact `=`)**.

When every `r ∈ R` matches at least one `s ∈ S` (NO uniqueness needed on `S`!) and
`KeysComparable (· ∈ R) ks`, taking `k` rows from `R` before joining with `S` produces the
exact same Top-K output list (`=`). -/
theorem topK_innerJoin_oneToMany_eq {R S : Table} {wR k : Nat}
    {ks : List SortKey} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hks : ∀ sk ∈ ks, sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks)
    (hnonEmpty : ∀ r ∈ R, ∃ s ∈ S, test p (r ++ s) = true) :
    (orderRows ks (joinRows .inner p R S none)).take k =
      (orderRows ks (joinRows .inner p ((orderRows ks R).take k) S none)).take k := by
  have hmult : ∀ r ∈ R, 1 ≤ (S.filter fun s => test p (r ++ s)).length := by
    intro r hr
    rcases hnonEmpty r hr with ⟨s, hs, ht⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hs, ht⟩)
  have h := topK_innerJoin_minMultiplicity_take_eq (k := k) (m_min := 1) hRlen hks hcomp (Nat.le_refl 1) hmult
  simpa using h

/-- **Rule C specialized to `ForeignKeyOn` + `NonNullOn` (Exact `=`)**. -/
theorem topK_innerJoin_oneToMany_of_fk_eq {R S : Table} {wR rFk sPk k : Nat}
    {ks : List SortKey} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hrFk : rFk < wR)
    (hNN : NonNullOn R rFk)
    (hFK : ForeignKeyOn R rFk S sPk)
    (hp : p = .eq (.col rFk) (.col (wR + sPk)) ∨ p = .eq (.col (wR + sPk)) (.col rFk))
    (hks : ∀ sk ∈ ks, sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks) :
    (orderRows ks (joinRows .inner p R S none)).take k =
      (orderRows ks (joinRows .inner p ((orderRows ks R).take k) S none)).take k := by
  apply topK_innerJoin_oneToMany_eq hRlen hks hcomp
  intro r hr
  have hnn := hNN r hr
  rcases hFK r hr hnn with ⟨s, hs, hseq⟩
  refine ⟨s, hs, ?_⟩
  have hnorm : test p (r ++ s) = test (.eq (.col rFk) (.col (wR + sPk))) (r ++ s) := by
    rcases hp with rfl | rfl
    · rfl
    · exact test_eq_comm _ _ _
  rw [hnorm, test_eq_cols_iff (hRlen r hr) hrFk]
  simp [bne_iff_ne, hnn, hseq]

/-! ## 4e. Rule E — Top-K Without Referential Integrity via Eligibility Semi-Join -/

/-- Filtering the left input of an inner join by its eligibility semi-join `R ⋉ S` preserves
    the exact output row list (`=`). -/
theorem joinRows_inner_semi_eq (p : Pred) (R S : Table) :
    joinRows .inner p R S none = joinRows .inner p (joinRows .semi p R S none) S none := by
  rw [joinRows_inner_eq_flatMap, joinRows_inner_eq_flatMap]
  simp only [joinRows, limitRows]
  induction R with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases hf : S.filter (fun s => test p (r ++ s)) with
    | nil => simp [ih]
    | cons s ss => simp [hf, ih]

/-- **Rule E — Top-K Without Referential Integrity via Eligibility Semi-Join (Exact `=`, general `offset` & `k`)**.

Even WITHOUT foreign-key completeness or non-nullability, every surviving row of `R ⋉ S` has
`≥ 1` match in `S`, so Rule C applies cleanly to `R ⋉ S`. -/
theorem topK_innerJoin_semiEligibility_eq {R S : Table} {wR offset k : Nat}
    {ks : List SortKey} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hks : ∀ sk ∈ ks, sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks) :
    limitRows (some k) ((orderRows ks (joinRows .inner p R S none)).drop offset) =
      limitRows (some k) ((orderRows ks
        (joinRows .inner p
          (limitRows (some (offset + k)) ((orderRows ks (joinRows .semi p R S none)).drop 0))
          S none)).drop offset) := by
  let Rel := joinRows .semi p R S none
  have hsub : ∀ r ∈ Rel, r ∈ R := fun r hr => (List.mem_filter.mp hr).1
  have hmult : ∀ r ∈ Rel, 1 ≤ (S.filter fun s => test p (r ++ s)).length := by
    intro r hr
    have hne : !(S.filter fun s => test p (r ++ s)).isEmpty = true := by
      simpa [Rel, joinRows, limitRows] using (List.mem_filter.mp hr).2
    cases hf : S.filter (fun s => test p (r ++ s)) with
    | nil => simp [hf] at hne
    | cons _ _ => simp
  rw [joinRows_inner_semi_eq p R S]
  have h := topK_innerJoin_minMultiplicity_eq (R := Rel) (S := S) (offset := offset) (k := k)
    (m_min := 1) (fun r hr => hRlen r (hsub r hr)) hks (hcomp.mono hsub) (Nat.le_refl 1) hmult
  simpa using h

/-- **Rule E (`offset = 0` form, Exact `=`)**. -/
theorem topK_innerJoin_semiEligibility_take_eq {R S : Table} {wR k : Nat}
    {ks : List SortKey} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hks : ∀ sk ∈ ks, sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks) :
    (orderRows ks (joinRows .inner p R S none)).take k =
      (orderRows ks (joinRows .inner p ((orderRows ks (joinRows .semi p R S none)).take k) S none)).take k := by
  simpa [limitRows] using
    topK_innerJoin_semiEligibility_eq (offset := 0) (k := k) hRlen hks hcomp

/-- **Rule E with an intervening column-forwarding `.project es` (Exact `=`)**. -/
theorem topK_project_innerJoin_semiEligibility_eq {R S : Table} {wR offset k : Nat}
    {ks ks' : List SortKey} {es : List Expr} {p : Pred}
    (hRlen : ∀ r ∈ R, r.length = wR)
    (hremap : ProjectionLaws.remapSortKeys es ks = some ks')
    (hks' : ∀ sk ∈ ks', sk.col < wR)
    (hcomp : KeysComparable (· ∈ R) ks') :
    limitRows (some k) ((orderRows ks ((joinRows .inner p R S none).map (project es))).drop offset) =
      limitRows (some k) ((orderRows ks
        ((joinRows .inner p
          (limitRows (some (offset + k)) ((orderRows ks' (joinRows .semi p R S none)).drop 0))
          S none).map (project es))).drop offset) := by
  rw [← ProjectionLaws.project_sortSlice_comm es ks ks' hremap offset (some k),
      ← ProjectionLaws.project_sortSlice_comm es ks ks' hremap offset (some k),
      topK_innerJoin_semiEligibility_eq hRlen hks' hcomp]

/-! ## 5. Node-Level Exact Rewrites & Certified MultiRoot Passes -/

/-- Optionally wrap a `Replacement` with an outer `.sort ks 0 none` so that downstream
    physical hash-join build-side reorientation still returns final rows in exact `ks` order. -/
def wrapOuterSort (ks : List SortKey) (wrap : Bool) (rep : Replacement) : Replacement :=
  if wrap then ⟨.sort ks 0 none rep.output :: rep.nodes, 0⟩ else rep

theorem wrapOuterSort_result (ks : List SortKey) (wrap : Bool) (rep : Replacement)
    (db : DB) (g : Graph) :
    (wrapOuterSort ks wrap rep).result db g =
      if wrap then orderRows ks (rep.result db g) else rep.result db g := by
  cases wrap
  · rfl
  · simp [wrapOuterSort, Replacement.result, tables_cons, Node.exec, DAG.read, limitRows]

/-- Exact (`=`) soundness of `wrapOuterSort` whenever `rep` evaluates to an ordered slice
    over a `KeysComparable` input table. -/
theorem wrapOuterSort_eq {ks : List SortKey} {inp : Table} {offset : Nat} {fetch : Option Nat}
    {wrap : Bool} {rep : Replacement} {db : DB} {g : Graph}
    (hrep : rep.result db g = limitRows fetch ((orderRows ks inp).drop offset))
    (hcomp : wrap = true → KeysComparable (· ∈ inp) ks) :
    (wrapOuterSort ks wrap rep).result db g =
      limitRows fetch ((orderRows ks inp).drop offset) := by
  rw [wrapOuterSort_result]
  cases wrap with
  | false => exact hrep
  | true =>
    simp only [↓reduceIte, hrep]
    exact orderRows_sortSlice_idempotent (hcomp rfl) offset fetch

/-- Match a pure equi-join predicate equating column `< wL` with column `≥ wL`. -/
def matchPureJoinEq (wL : Nat) : Pred → Option (Nat × Nat)
  | .eq (.col a) (.col b) =>
    if decide (a < wL) && decide (wL ≤ b) then some (a, b - wL)
    else if decide (b < wL) && decide (wL ≤ a) then some (b, a - wL)
    else none
  | _ => none

theorem matchPureJoinEq_sound {wL lCol rCol : Nat} {p : Pred}
    (h : matchPureJoinEq wL p = some (lCol, rCol)) :
    lCol < wL ∧ (p = .eq (.col lCol) (.col (wL + rCol)) ∨ p = .eq (.col (wL + rCol)) (.col lCol)) := by
  cases p with
  | eq e1 e2 =>
    cases e1 with
    | col a =>
      cases e2 with
      | col b =>
        simp only [matchPureJoinEq] at h
        split at h
        · next hc1 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          exact ⟨hc1.1, Or.inl (by rw [Nat.add_sub_of_le hc1.2])⟩
        · split at h
          · next hc2 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
            injection h with hp; injection hp with h1 h2; subst h1; subst h2
            exact ⟨hc2.1, Or.inr (by rw [Nat.add_sub_of_le hc2.2])⟩
          · cases h
      | _ => simp [matchPureJoinEq] at h
    | _ => simp [matchPureJoinEq] at h
  | _ => simp [matchPureJoinEq] at h

/-- Try pushing `.sort ks offset (some k)` (with optional outer `.project es?` remapping `ks`
    to `ks'`) through `.join .inner p a b` in Orientation 1 (`F = a`, `D = b`, Rule A Left).
    Wraps an outer `.sort ks 0 none` when `sF.sortable ks'` so physical hash-join reorientation
    still returns rows in exact `ks` order. -/
def tryTopKPushLeft (ev : EvidenceBundle) (sources : Schemas) (g : Graph)
    (ks ks' : List SortKey) (offset k : Nat) (es? : Option (List Expr))
    (p : Pred) (a b : Nat) : Option Replacement :=
  let tab := tabulate (topKFactsTransfer ev sources) g
  let fF := DAG.read tab a
  let fD := DAG.read tab b
  match fF.effWidth with
  | some wF =>
    if ks'.all (fun sk => decide (sk.col < wF)) then
      match matchPureJoinEq wF p with
      | some (fFk, dPk) =>
        if fD.keys.contains [dPk] && fF.nonNull.contains fFk then
          match parentTableOf g b dPk (g.length + 1) with
          | some (dName, baseDPk) =>
            if fF.fks.contains ⟨fFk, dName, baseDPk⟩ then
              let sortableF := fF.schema.elim false (fun sF => sF.sortable ks')
              let core : Graph := [.join .inner p 0 (b + 1), .sort ks' offset (some k) a]
              let baseRep : Replacement :=
                match es? with
                | none => ⟨core, 0⟩
                | some es => ⟨.project es 0 :: core, 0⟩
              some (wrapOuterSort ks sortableF baseRep)
            else none
          | none => none
        else none
      | none => none
    else none
  | none => none

/-- Exactness guard for Orientation 2 (`D ⋈ F`): guarantees exact list equality (`=`)
    when reordering `D ⋈ F` to `π_swap (TopK(F) ⋈ D)`. -/
def rightExactGuard (fD fF : TopKFacts) (wD wF fFk : Nat) (ksF : List SortKey)
    (es? : Option (List Expr)) : Bool :=
  let swapEs := swapRowExprs wD wF
  let sortableF : Bool := fF.schema.elim false (fun sF => sF.sortable ksF)
  let ksFCols := ksF.map (·.col)
  let keyUniqueF : Bool :=
    sortableF && fF.keys.any fun ck => ck.all (ksFCols.contains ·)
  let keyDetProj : Bool :=
    es?.elim false fun es =>
      sortableF && (es.map (Expr.substCols swapEs)).all
        (exprDeterminedByKeys wF fFk ksFCols)
  fD.card.atMostOne || keyUniqueF || keyDetProj

/-- Try pushing `.sort ks offset (some k)` (with optional outer `.project es?` remapping `ks`
    to `ks'`) through `.join .inner p a b` in Orientation 2 (`D = a`, `F = b`, Rule A Right). -/
def tryTopKPushRight (ev : EvidenceBundle) (sources : Schemas) (g : Graph)
    (ks ks' : List SortKey) (offset k : Nat) (es? : Option (List Expr))
    (p : Pred) (a b : Nat) : Option Replacement :=
  let tab := tabulate (topKFactsTransfer ev sources) g
  let fD := DAG.read tab a
  let fF := DAG.read tab b
  match fD.effWidth, fF.effWidth with
  | some wD, some wF =>
    match shiftRightSortKeys? wD ks' with
    | some ksF =>
      if ksF.all (fun sk => decide (sk.col < wF)) then
        match matchPureJoinEq wD p with
        | some (dPk, fFk) =>
          if decide (fFk < wF) && fD.keys.contains [dPk] && fF.nonNull.contains fFk then
            match parentTableOf g a dPk (g.length + 1) with
            | some (dName, baseDPk) =>
              if fF.fks.contains ⟨fFk, dName, baseDPk⟩ then
                if rightExactGuard fD fF wD wF fFk ksF es? then
                  let sortableF := fF.schema.elim false (fun sF => sF.sortable ksF)
                  let swapEs := swapRowExprs wD wF
                  let outEs := es?.elim swapEs (fun es => es.map (Expr.substCols swapEs))
                  let pSwap := Pred.eq (.col fFk) (.col (wF + dPk))
                  let baseRep : Replacement :=
                    ⟨[.project outEs 0, .join .inner pSwap 0 (a + 1), .sort ksF offset (some k) b], 0⟩
                  some (wrapOuterSort ks sortableF baseRep)
                else none
              else none
            | none => none
          else none
        | none => none
      else none
    | none => none
  | _, _ => none

/-- **Rule B rewrite**: try pushing `.sort ks offset (some k)` (with optional outer `.project es?`)
    through `.join (.left rw) p a b`. Requires ONLY `StrictKey b [sPk]` (NO FK or NonNull!). -/
def tryTopKPushLeftJoin (ev : EvidenceBundle) (sources : Schemas) (g : Graph)
    (ks ks' : List SortKey) (offset k : Nat) (es? : Option (List Expr))
    (rw : Nat) (p : Pred) (a b : Nat) : Option Replacement :=
  let tab := tabulate (topKFactsTransfer ev sources) g
  let fR := DAG.read tab a
  let fS := DAG.read tab b
  match fR.effWidth with
  | some wR =>
    if ks'.all (fun sk => decide (sk.col < wR)) then
      match matchPureJoinEq wR p with
      | some (_, sPk) =>
        if fS.keys.contains [sPk] then
          let sortableR := fR.schema.elim false (fun sR => sR.sortable ks')
          let core : Graph := [.join (.left rw) p 0 (b + 1), .sort ks' offset (some k) a]
          let baseRep : Replacement :=
            match es? with
            | none => ⟨core, 0⟩
            | some es => ⟨.project es 0 :: core, 0⟩
          some (wrapOuterSort ks sortableR baseRep)
        else none
      | none => none
    else none
  | none => none

/-- Idempotence guard for Rules C/D: returns `true` when `idx` is already a `.sort ks 0 (some _) _`. -/
def alreadyTopK (g : Graph) (idx : Nat) (ks : List SortKey) : Bool :=
  match prior g idx with
  | .sort ks0 0 (some _) _ => ks0 == ks
  | _ => false

/-- Best certified minimum join multiplicity `m_min` for `rFk → (sName, baseSPk)` combining
    `fR.fks` (`m_min = 1`) and `fR.minMult` (`mm.minMatches`). Returns `0` when uncertified. -/
def bestMinMult (fR : TopKFacts) (rFk : Nat) (sName : String) (baseSPk : Nat) : Nat :=
  let fromFK := if fR.fks.contains ⟨rFk, sName, baseSPk⟩ then 1 else 0
  fR.minMult.foldl (fun acc mm =>
    if mm.col == rFk && mm.parentTable == sName && mm.parentCol == baseSPk then
      max acc mm.minMatches
    else acc) fromFK

/-- **Rules D & C rewrite**: try pushing `.sort ks' 0 (some K_inner)` (with `K_inner = ⌈(offset + k) / m_min⌉`)
    below a one-to-many / minimum-multiplicity inner join `.join .inner p a b` when `m_min ≥ 1`
    and `a` is not already `.sort ks' 0 (some _) _`. -/
def tryTopKPushMinMult (ev : EvidenceBundle) (sources : Schemas) (g : Graph)
    (ks ks' : List SortKey) (offset k : Nat) (es? : Option (List Expr))
    (p : Pred) (a b : Nat) : Option Replacement :=
  if alreadyTopK g a ks' then none
  else
    let tab := tabulate (topKFactsTransfer ev sources) g
    let fR := DAG.read tab a
    match fR.effWidth with
    | some wR =>
      let sortableR := fR.schema.elim false (fun sR => sR.sortable ks')
      if sortableR && ks'.all (fun sk => decide (sk.col < wR)) then
        match matchPureJoinEq wR p with
        | some (rFk, sPk) =>
          if fR.nonNull.contains rFk then
            match parentTableOf g b sPk (g.length + 1) with
            | some (sName, baseSPk) =>
              let mMin := bestMinMult fR rFk sName baseSPk
              if 1 ≤ mMin then
                let kInner := (offset + k + mMin - 1) / mMin
                let core : Graph := [.join .inner p 0 (b + 1), .sort ks' 0 (some kInner) a]
                match es? with
                | none => some ⟨.sort ks offset (some k) 0 :: core, 0⟩
                | some es => some ⟨.sort ks offset (some k) 0 :: .project es 0 :: core, 0⟩
              else none
            | none => none
          else none
        | none => none
      else none
    | none => none

/-- Node-level exact (`=`) rewrite for Top-K pushdown through joins (Rules A, B, C, and D). -/
def topKJoinPushApply (ev : EvidenceBundle) (sources : Schemas) (g : Graph) (n : Node) :
    Replacement :=
  match n with
  | .sort ks offset (some k) i =>
    match prior g i with
    | .join .inner p a b =>
      match tryTopKPushLeft ev sources g ks ks offset k none p a b with
      | some rep => rep
      | none =>
        match tryTopKPushRight ev sources g ks ks offset k none p a b with
        | some rep => rep
        | none => (tryTopKPushMinMult ev sources g ks ks offset k none p a b).getD (.keep n)
    | .join (.left rw) p a b =>
      (tryTopKPushLeftJoin ev sources g ks ks offset k none rw p a b).getD (.keep n)
    | .project es j =>
      match prior g j with
      | .join .inner p a b =>
        match ProjectionLaws.remapSortKeys es ks with
        | some ks' =>
          match tryTopKPushLeft ev sources g ks ks' offset k (some es) p a b with
          | some rep => rep
          | none =>
            match tryTopKPushRight ev sources g ks ks' offset k (some es) p a b with
            | some rep => rep
            | none => (tryTopKPushMinMult ev sources g ks ks' offset k (some es) p a b).getD (.keep n)
        | none => .keep n
      | .join (.left rw) p a b =>
        match ProjectionLaws.remapSortKeys es ks with
        | some ks' =>
          (tryTopKPushLeftJoin ev sources g ks ks' offset k (some es) rw p a b).getD (.keep n)
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  | _ => .keep n

private theorem fk_to_dim {db : DB} {F D : Table} {fFk dPk baseDPk : Nat} {dName : String}
    (hfk : ForeignKeyOn F fFk (db dName) baseDPk)
    (hpar : ∀ l ∈ db dName, ∃ d ∈ D, Row.atCol d dPk = Row.atCol l baseDPk) :
    ForeignKeyOn F fFk D dPk := by
  intro r hr hnn
  obtain ⟨l, hl, hkeq⟩ := hfk r hr hnn
  obtain ⟨d, hd, hdcol⟩ := hpar l hl
  exact ⟨d, hd, hdcol.trans hkeq⟩

private theorem keysComparable_of_schema_sortable {f : TopKFacts} {db : DB} {t : Table}
    {ks : List SortKey} (hf : f.holds db t)
    (hsort : f.schema.elim false (fun s => s.sortable ks) = true) :
    KeysComparable (· ∈ t) ks := by
  cases hs : f.schema with
  | none => simp [hs] at hsort
  | some s =>
    simp only [hs, Option.elim_some] at hsort
    have hconf := hf.1 s hs
    have hord : ∀ sk ∈ ks, (s[sk.col]?.all DataType.ordered) = true := by
      intro sk hsk
      have h1 := List.all_eq_true.mp hsort sk hsk
      cases hg : s[sk.col]? with
      | none => simp [hg] at h1
      | some dt => simpa [hg] using h1
    exact (Schema.accepts_keysComparable s ks hord).mono (fun r hr => List.all_eq_true.mp hconf r hr)

private theorem remapSortKeys_mem {es : List Expr} {ks ks' : List SortKey}
    (hrem : ProjectionLaws.remapSortKeys es ks = some ks') {k : SortKey} (hk : k ∈ ks) :
    ∃ k' ∈ ks', es[k.col]? = some (.col k'.col) := by
  induction ks generalizing ks' with
  | nil => cases hk
  | cons k0 rest ih =>
    unfold ProjectionLaws.remapSortKeys at hrem
    cases h0 : ProjectionLaws.remapSortKey es k0 with
    | none => simp [h0] at hrem
    | some k0' =>
      cases hrest : ProjectionLaws.remapSortKeys es rest with
      | none => simp [h0, hrest] at hrem
      | some rest' =>
        simp [h0, hrest] at hrem
        subst hrem
        rcases List.mem_cons.mp hk with rfl | hmem
        · unfold ProjectionLaws.remapSortKey at h0
          cases he : es[k.col]? with
          | none => rw [he] at h0; cases h0
          | some e =>
            cases e with
            | col j =>
              rw [he] at h0; injection h0 with hk0; subst hk0
              exact ⟨{ k with col := j }, by simp, rfl⟩
            | _ => rw [he] at h0; cases h0
        · obtain ⟨k', hk', he⟩ := ih hrest hmem
          exact ⟨k', List.mem_cons_of_mem _ hk', he⟩

private theorem keysComparable_of_remap {es : List Expr} {ks ks' : List SortKey} {T : Table}
    (hrem : ProjectionLaws.remapSortKeys es ks = some ks')
    (hcomp : KeysComparable (· ∈ T) ks') :
    KeysComparable (· ∈ T.map (project es)) ks := by
  intro k hk a b ha hb hann hbnn
  rcases List.mem_map.mp ha with ⟨ra, hra, rfl⟩
  rcases List.mem_map.mp hb with ⟨rb, hrb, rfl⟩
  obtain ⟨k', hk', he⟩ := remapSortKeys_mem hrem hk
  have hatA : Row.atCol (project es ra) k.col = Row.atCol ra k'.col := by
    simp [Row.atCol, project, List.getElem?_map, he, Expr.eval]
  have hatB : Row.atCol (project es rb) k.col = Row.atCol rb k'.col := by
    simp [Row.atCol, project, List.getElem?_map, he, Expr.eval]
  rw [hatA] at hann ⊢
  rw [hatB] at hbnn ⊢
  exact hcomp k' hk' ra rb hra hrb hann hbnn

private theorem keysComparable_of_append_left {A T : Table} {wA : Nat} {ks : List SortKey}
    (hmem : ∀ r ∈ T, ∃ a ∈ A, ∃ tail, r = a ++ tail ∧ a.length = wA)
    (hks : ∀ sk ∈ ks, sk.col < wA)
    (hcomp : KeysComparable (· ∈ A) ks) :
    KeysComparable (· ∈ T) ks := by
  intro k hk x y hx hy hxnn hynn
  rcases hmem x hx with ⟨ax, hax, tx, rfl, haxlen⟩
  rcases hmem y hy with ⟨ay, hay, ty, rfl, haylen⟩
  have hlt := hks k hk
  rw [atCol_append_lt (haxlen.symm ▸ hlt)] at hxnn ⊢
  rw [atCol_append_lt (haylen.symm ▸ hlt)] at hynn ⊢
  exact hcomp k hk ax ay hax hay hxnn hynn

private theorem keysComparable_of_append_right {D F T : Table} {wD : Nat} {ks ksF : List SortKey}
    (hmem : ∀ r ∈ T, ∃ d ∈ D, ∃ f ∈ F, r = d ++ f ∧ d.length = wD)
    (hshift : shiftRightSortKeys? wD ks = some ksF)
    (hcomp : KeysComparable (· ∈ F) ksF) :
    KeysComparable (· ∈ T) ks := by
  intro k hk x y hx hy hxnn hynn
  rcases hmem x hx with ⟨dx, _, fx, hfx, rfl, hdxlen⟩
  rcases hmem y hy with ⟨dy, _, fy, hfy, rfl, hdylen⟩
  have hsk := shiftRightSortKeys?_mem hshift hk
  rw [atCol_append_ge hdxlen hsk.1] at hxnn ⊢
  rw [atCol_append_ge hdylen hsk.1] at hynn ⊢
  exact hcomp { k with col := k.col - wD } hsk.2 fx fy hfx hfy hxnn hynn

private theorem tryTopKPushLeft_sound {ev : EvidenceBundle} {sources : Schemas}
    {db : DB} (hreq : db.Conforms sources ∧ ev.holds db) (g : Graph)
    {ks ks' : List SortKey} {offset k : Nat} {es? : Option (List Expr)}
    {p : Pred} {a b : Nat} {rep : Replacement}
    (hrem : match es? with | none => ks = ks' | some es => ProjectionLaws.remapSortKeys es ks = some ks')
    (h : tryTopKPushLeft ev sources g ks ks' offset k es? p a b = some rep) :
    rep.result db g =
      let joined := joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none
      let inp := match es? with | none => joined | some es => joined.map (project es)
      limitRows (some k) ((orderRows ks inp).drop offset) := by
  unfold tryTopKPushLeft at h
  dsimp only at h
  set tab := tabulate (topKFactsTransfer ev sources) g
  cases hwF : (DAG.read tab a).effWidth with
  | none => rw [hwF] at h; cases h
  | some wF =>
    rw [hwF] at h; dsimp only at h
    split at h
    · next hksLt =>
      cases hmp : matchPureJoinEq wF p with
      | none => rw [hmp] at h; cases h
      | some fkd =>
        rcases fkd with ⟨fFk, dPk⟩
        rw [hmp] at h; dsimp only at h
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
          rcases hcond with ⟨hpkMem, hnnMem⟩
          cases hpar : parentTableOf g b dPk (g.length + 1) with
          | none => rw [hpar] at h; cases h
          | some dp =>
            rcases dp with ⟨dName, baseDPk⟩
            rw [hpar] at h; dsimp only at h
            split at h
            · next hfkMem =>
              injection h with hrep; subst hrep
              have hFfacts := topKFacts_correct ev sources db hreq g a
              have hDfacts := topKFacts_correct ev sources db hreq g b
              have hFlen := TopKFacts.effWidth_sound hFfacts hwF
              obtain ⟨hfFk, hp_eq⟩ := matchPureJoinEq_sound hmp
              have hPK : StrictKey (DAG.read (tables db g) b) [dPk] := hDfacts.2.2.2.1 [dPk] hpkMem
              have hNN : NonNullOn (DAG.read (tables db g) a) fFk := hFfacts.2.2.1 fFk hnnMem
              have hFK_base := hFfacts.2.2.2.2.1 ⟨fFk, dName, baseDPk⟩ (List.contains_iff_mem.mp hfkMem)
              have hFK := fk_to_dim hFK_base (parentTableOf_sound db g b dPk (g.length + 1) hpar)
              have hks' : ∀ sk ∈ ks', sk.col < wF := fun sk hsk =>
                of_decide_eq_true (List.all_eq_true.mp hksLt sk hsk)
              have hb_read :
                  DAG.read (tables db (Node.sort ks' offset (some k) a :: g)) (b + 1) =
                    DAG.read (tables db g) b := by
                simpa using read_append db [Node.sort ks' offset (some k) a] g b
              have hJmem : ∀ r ∈ joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none,
                  ∃ f ∈ DAG.read (tables db g) a, ∃ d, r = f ++ d ∧ f.length = wF := by
                intro r hr
                simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
                rcases hr.1 with ⟨f, hf, d, _, rfl⟩
                exact ⟨f, hf, d, rfl, hFlen f hf⟩
              apply wrapOuterSort_eq
              · cases es? with
                | none =>
                  dsimp only at hrem ⊢; subst hrem
                  unfold Replacement.result
                  have hstep :
                      DAG.read (tables db ([Node.join .inner p 0 (b + 1), Node.sort ks offset (some k) a] ++ g)) 0 =
                        joinRows .inner p (limitRows (some k) ((orderRows ks (DAG.read (tables db g) a)).drop offset))
                          (DAG.read (tables db g) b) none := by
                    simp [tables_cons, Node.exec, DAG.read, hb_read]
                  rw [hstep]
                  exact (topK_innerJoin_left_eq hFlen hfFk hPK hNN hFK hp_eq hks').symm
                | some es =>
                  dsimp only at hrem ⊢
                  unfold Replacement.result
                  have hstep :
                      DAG.read (tables db ([Node.project es 0, Node.join .inner p 0 (b + 1),
                        Node.sort ks' offset (some k) a] ++ g)) 0 =
                        (joinRows .inner p (limitRows (some k) ((orderRows ks' (DAG.read (tables db g) a)).drop offset))
                          (DAG.read (tables db g) b) none).map (project es) := by
                    simp [tables_cons, Node.exec, DAG.read, hb_read]
                  rw [hstep]
                  exact (topK_project_innerJoin_left_eq hFlen hfFk hPK hNN hFK hp_eq hrem hks').symm
              · intro hsort
                have hcompF := keysComparable_of_schema_sortable hFfacts hsort
                have hcompJ := keysComparable_of_append_left hJmem hks' hcompF
                cases es? with
                | none => dsimp only at hrem ⊢; subst hrem; exact hcompJ
                | some es => exact keysComparable_of_remap hrem hcompJ
            · cases h
        · cases h
    · cases h

private theorem tryTopKPushRight_sound {ev : EvidenceBundle} {sources : Schemas}
    {db : DB} (hreq : db.Conforms sources ∧ ev.holds db) (g : Graph)
    {ks ks' : List SortKey} {offset k : Nat} {es? : Option (List Expr)}
    {p : Pred} {a b : Nat} {rep : Replacement}
    (hrem : match es? with | none => ks = ks' | some es => ProjectionLaws.remapSortKeys es ks = some ks')
    (h : tryTopKPushRight ev sources g ks ks' offset k es? p a b = some rep) :
    rep.result db g =
      let joined := joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none
      let inp := match es? with | none => joined | some es => joined.map (project es)
      limitRows (some k) ((orderRows ks inp).drop offset) := by
  unfold tryTopKPushRight at h
  dsimp only at h
  set tab := tabulate (topKFactsTransfer ev sources) g
  cases hwD : (DAG.read tab a).effWidth with
  | none => rw [hwD] at h; cases h
  | some wD =>
    cases hwF : (DAG.read tab b).effWidth with
    | none => rw [hwD, hwF] at h; cases h
    | some wF =>
      rw [hwD, hwF] at h; dsimp only at h
      cases hsh : shiftRightSortKeys? wD ks' with
      | none => rw [hsh] at h; cases h
      | some ksF =>
        rw [hsh] at h; dsimp only at h
        split at h
        · next hksLt =>
          cases hmp : matchPureJoinEq wD p with
          | none => rw [hmp] at h; cases h
          | some dkf =>
            rcases dkf with ⟨dPk, fFk⟩
            rw [hmp] at h; dsimp only at h
            split at h
            · next hcond =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcond
              rcases hcond with ⟨⟨hfFk, hpkMem⟩, hnnMem⟩
              cases hpar : parentTableOf g a dPk (g.length + 1) with
              | none => rw [hpar] at h; cases h
              | some dp =>
                rcases dp with ⟨dName, baseDPk⟩
                rw [hpar] at h; dsimp only at h
                split at h
                · next hfkMem =>
                  split at h
                  · next hexactGuard =>
                    injection h with hrep; subst hrep
                    have hDfacts := topKFacts_correct ev sources db hreq g a
                    have hFfacts := topKFacts_correct ev sources db hreq g b
                    have hDlen := TopKFacts.effWidth_sound hDfacts hwD
                    have hFlen := TopKFacts.effWidth_sound hFfacts hwF
                    obtain ⟨hdPk, hp_eq⟩ := matchPureJoinEq_sound hmp
                    have hPK : StrictKey (DAG.read (tables db g) a) [dPk] := hDfacts.2.2.2.1 [dPk] hpkMem
                    have hNN : NonNullOn (DAG.read (tables db g) b) fFk := hFfacts.2.2.1 fFk hnnMem
                    have hFK_base := hFfacts.2.2.2.2.1 ⟨fFk, dName, baseDPk⟩ (List.contains_iff_mem.mp hfkMem)
                    have hFK := fk_to_dim hFK_base (parentTableOf_sound db g a dPk (g.length + 1) hpar)
                    have hksF : ∀ sk ∈ ksF, sk.col < wF := fun sk hsk =>
                      of_decide_eq_true (List.all_eq_true.mp hksLt sk hsk)
                    have ha_read :
                        DAG.read (tables db (Node.sort ksF offset (some k) b :: g)) (a + 1) =
                          DAG.read (tables db g) a := by
                      simpa using read_append db [Node.sort ksF offset (some k) b] g a
                    have hJmem : ∀ r ∈ joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none,
                        ∃ d ∈ DAG.read (tables db g) a, ∃ f ∈ DAG.read (tables db g) b,
                          r = d ++ f ∧ d.length = wD := by
                      intro r hr
                      simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
                      rcases hr.1 with ⟨d, hd, f, hf, rfl⟩
                      exact ⟨d, hd, f, hf, rfl, hDlen d hd⟩
                    apply wrapOuterSort_eq
                    · have hres :
                          (Replacement.mk
                            [.project (es?.elim (swapRowExprs wD wF) (fun es => es.map (Expr.substCols (swapRowExprs wD wF)))) 0,
                             .join .inner (.eq (.col fFk) (.col (wF + dPk))) 0 (a + 1),
                             .sort ksF offset (some k) b] 0).result db g =
                          (joinRows .inner (.eq (.col fFk) (.col (wF + dPk)))
                            (limitRows (some k) ((orderRows ksF (DAG.read (tables db g) b)).drop offset))
                            (DAG.read (tables db g) a) none).map
                            (project (es?.elim (swapRowExprs wD wF) (fun es => es.map (Expr.substCols (swapRowExprs wD wF))))) := by
                        unfold Replacement.result
                        simp [tables_cons, Node.exec, DAG.read, ha_read]
                      rw [hres]
                      unfold rightExactGuard at hexactGuard
                      dsimp only at hexactGuard
                      simp only [Bool.or_eq_true, Bool.and_eq_true] at hexactGuard
                      rcases hexactGuard with (hat1 | ⟨hsort, hku⟩) | hkd
                      · have hD1 : (DAG.read (tables db g) a).length ≤ 1 :=
                          CardBound.length_le_one_of_atMostOne hat1 hDfacts.2.2.2.2.2.1
                        have hbase := topK_innerJoin_right_atMostOne_eq (offset := offset) (fetch := some k)
                          hDlen hFlen hdPk hfFk hPK hNN hFK hp_eq hsh hksF hD1
                        cases es? with
                        | none =>
                          dsimp only [Option.elim] at hrem ⊢; subst hrem; exact hbase.symm
                        | some es =>
                          dsimp only [Option.elim] at hrem ⊢
                          rw [← ProjectionLaws.project_sortSlice_comm es ks ks' hrem offset (some k),
                              hbase, ProjectionLaws.project_comp]
                      · have hcomp := keysComparable_of_schema_sortable hFfacts hsort
                        rcases List.any_eq_true.mp hku with ⟨ck, hck_mem, hck_cov⟩
                        have hFKey := hFfacts.2.2.2.1 ck hck_mem
                        have hbase := topK_innerJoin_right_keyUnique_eq (offset := offset) (fetch := some k)
                          hDlen hFlen hdPk hfFk hPK hNN hFK hp_eq hsh hksF hcomp hFKey hck_cov
                        cases es? with
                        | none =>
                          dsimp only [Option.elim] at hrem ⊢; subst hrem; exact hbase.symm
                        | some es =>
                          dsimp only [Option.elim] at hrem ⊢
                          rw [← ProjectionLaws.project_sortSlice_comm es ks ks' hrem offset (some k),
                              hbase, ProjectionLaws.project_comp]
                      · cases es? with
                        | none => simp at hkd
                        | some es =>
                          dsimp only [Option.elim] at hrem hkd ⊢
                          simp only [Bool.and_eq_true] at hkd
                          have hcomp := keysComparable_of_schema_sortable hFfacts hkd.1
                          exact (topK_project_innerJoin_right_keyDetermined_eq
                            hDlen hFlen hdPk hfFk hPK hNN hFK hp_eq hrem hsh hksF hcomp hkd.2).symm
                    · intro hsort
                      have hcompF := keysComparable_of_schema_sortable hFfacts hsort
                      have hcompJ := keysComparable_of_append_right hJmem hsh hcompF
                      cases es? with
                      | none => dsimp only at hrem ⊢; subst hrem; exact hcompJ
                      | some es => exact keysComparable_of_remap hrem hcompJ
                  · cases h
                · cases h
            · cases h
        · cases h

private theorem tryTopKPushLeftJoin_sound {ev : EvidenceBundle} {sources : Schemas}
    {db : DB} (hreq : db.Conforms sources ∧ ev.holds db) (g : Graph)
    {ks ks' : List SortKey} {offset k rw : Nat} {es? : Option (List Expr)}
    {p : Pred} {a b : Nat} {rep : Replacement}
    (hrem : match es? with | none => ks = ks' | some es => ProjectionLaws.remapSortKeys es ks = some ks')
    (h : tryTopKPushLeftJoin ev sources g ks ks' offset k es? rw p a b = some rep) :
    rep.result db g =
      let joined := joinRows (.left rw) p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none
      let inp := match es? with | none => joined | some es => joined.map (project es)
      limitRows (some k) ((orderRows ks inp).drop offset) := by
  unfold tryTopKPushLeftJoin at h
  dsimp only at h
  set tab := tabulate (topKFactsTransfer ev sources) g
  cases hwR : (DAG.read tab a).effWidth with
  | none => rw [hwR] at h; cases h
  | some wR =>
    rw [hwR] at h; dsimp only at h
    split at h
    · next hksLt =>
      cases hmp : matchPureJoinEq wR p with
      | none => rw [hmp] at h; cases h
      | some rs =>
        rcases rs with ⟨rFk, sPk⟩
        rw [hmp] at h; dsimp only at h
        split at h
        · next hpkMem =>
          injection h with hrep; subst hrep
          have hRfacts := topKFacts_correct ev sources db hreq g a
          have hSfacts := topKFacts_correct ev sources db hreq g b
          have hRlen := TopKFacts.effWidth_sound hRfacts hwR
          obtain ⟨hrFk, hp_eq⟩ := matchPureJoinEq_sound hmp
          have hPK : StrictKey (DAG.read (tables db g) b) [sPk] :=
            hSfacts.2.2.2.1 [sPk] (List.contains_iff_mem.mp hpkMem)
          have hks' : ∀ sk ∈ ks', sk.col < wR := fun sk hsk =>
            of_decide_eq_true (List.all_eq_true.mp hksLt sk hsk)
          have hb_read :
              DAG.read (tables db (Node.sort ks' offset (some k) a :: g)) (b + 1) =
                DAG.read (tables db g) b := by
            simpa using read_append db [Node.sort ks' offset (some k) a] g b
          have hJmem : ∀ r ∈ joinRows (.left rw) p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none,
              ∃ x ∈ DAG.read (tables db g) a, ∃ tail, r = x ++ tail ∧ x.length = wR := by
            intro r hr
            simp only [joinRows, List.mem_flatMap] at hr
            rcases hr with ⟨x, hx, hxt⟩
            unfold extend at hxt
            split at hxt
            · simp only [List.mem_singleton] at hxt; subst hxt
              exact ⟨x, hx, List.replicate _ .null, rfl, hRlen x hx⟩
            · rcases List.mem_map.mp hxt with ⟨y, _, rfl⟩
              exact ⟨x, hx, y, rfl, hRlen x hx⟩
          apply wrapOuterSort_eq
          · cases es? with
            | none =>
              dsimp only at hrem ⊢; subst hrem
              unfold Replacement.result
              have hstep :
                  DAG.read (tables db ([Node.join (.left rw) p 0 (b + 1), Node.sort ks offset (some k) a] ++ g)) 0 =
                    joinRows (.left rw) p (limitRows (some k) ((orderRows ks (DAG.read (tables db g) a)).drop offset))
                      (DAG.read (tables db g) b) none := by
                simp [tables_cons, Node.exec, DAG.read, hb_read]
              rw [hstep]
              exact (topK_leftJoin_eq hRlen hrFk hPK hp_eq hks').symm
            | some es =>
              dsimp only at hrem ⊢
              unfold Replacement.result
              have hstep :
                  DAG.read (tables db ([Node.project es 0, Node.join (.left rw) p 0 (b + 1),
                    Node.sort ks' offset (some k) a] ++ g)) 0 =
                    (joinRows (.left rw) p (limitRows (some k) ((orderRows ks' (DAG.read (tables db g) a)).drop offset))
                      (DAG.read (tables db g) b) none).map (project es) := by
                simp [tables_cons, Node.exec, DAG.read, hb_read]
              rw [hstep]
              exact (topK_project_leftJoin_eq hRlen hrFk hPK hp_eq hrem hks').symm
          · intro hsort
            have hcompR := keysComparable_of_schema_sortable hRfacts hsort
            have hcompJ := keysComparable_of_append_left hJmem hks' hcompR
            cases es? with
            | none => dsimp only at hrem ⊢; subst hrem; exact hcompJ
            | some es => exact keysComparable_of_remap hrem hcompJ
        · cases h
    · cases h

private theorem bestMinMult_sound {fR : TopKFacts} {db : DB} {R : Table}
    (hfR : fR.holds db R) {rFk baseSPk : Nat} {sName : String} :
    MinMultiplicityOn R rFk (db sName) baseSPk (bestMinMult fR rFk sName baseSPk) := by
  unfold bestMinMult
  have hbase : MinMultiplicityOn R rFk (db sName) baseSPk
      (if fR.fks.contains ⟨rFk, sName, baseSPk⟩ then 1 else 0) := by
    split
    · next hmem =>
      have hfk := hfR.2.2.2.2.1 ⟨rFk, sName, baseSPk⟩ (List.contains_iff_mem.mp hmem)
      intro r hr hnn
      rcases hfk r hr hnn with ⟨l, hl, hleq⟩
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hl, beq_iff_eq.mpr hleq⟩)
    · intro _ _ _; exact Nat.zero_le _
  have hfold : ∀ (mms : MMSet) (acc : Nat),
      (∀ mm ∈ mms, MinMultiplicityOn R mm.col (db mm.parentTable) mm.parentCol mm.minMatches) →
      MinMultiplicityOn R rFk (db sName) baseSPk acc →
      MinMultiplicityOn R rFk (db sName) baseSPk
        (mms.foldl (fun a mm =>
          if mm.col == rFk && mm.parentTable == sName && mm.parentCol == baseSPk then
            max a mm.minMatches
          else a) acc) := by
    intro mms
    induction mms with
    | nil => intro acc _ hacc; exact hacc
    | cons mm rest ih =>
      intro acc hmms hacc
      simp only [List.foldl_cons]
      apply ih _ (fun m hm => hmms m (by simp [hm]))
      split
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨h1, h2⟩, h3⟩
        have hmm := hmms mm (by simp)
        rw [h1, h2, h3] at hmm
        intro r hr hnn
        exact Nat.max_le.mpr ⟨hacc r hr hnn, hmm r hr hnn⟩
      · exact hacc
  exact hfold fR.minMult _ hfR.2.2.2.2.2.2 hbase

private theorem tryTopKPushMinMult_sound {ev : EvidenceBundle} {sources : Schemas}
    {db : DB} (hreq : db.Conforms sources ∧ ev.holds db) (g : Graph)
    {ks ks' : List SortKey} {offset k : Nat} {es? : Option (List Expr)}
    {p : Pred} {a b : Nat} {rep : Replacement}
    (hrem : match es? with | none => ks = ks' | some es => ProjectionLaws.remapSortKeys es ks = some ks')
    (h : tryTopKPushMinMult ev sources g ks ks' offset k es? p a b = some rep) :
    rep.result db g =
      let joined := joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none
      let inp := match es? with | none => joined | some es => joined.map (project es)
      limitRows (some k) ((orderRows ks inp).drop offset) := by
  unfold tryTopKPushMinMult at h
  split at h
  · cases h
  · dsimp only at h
    set tab := tabulate (topKFactsTransfer ev sources) g
    cases hwR : (DAG.read tab a).effWidth with
    | none => rw [hwR] at h; cases h
    | some wR =>
      rw [hwR] at h; dsimp only at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨hsort, hksLt⟩
        cases hmp : matchPureJoinEq wR p with
        | none => rw [hmp] at h; cases h
        | some rs =>
          rcases rs with ⟨rFk, sPk⟩
          rw [hmp] at h; dsimp only at h
          split at h
          · next hnnMem =>
            cases hpar : parentTableOf g b sPk (g.length + 1) with
            | none => rw [hpar] at h; cases h
            | some sp =>
              rcases sp with ⟨sName, baseSPk⟩
              rw [hpar] at h; dsimp only at h
              split at h
              · next hm_pos =>
                have hRfacts := topKFacts_correct ev sources db hreq g a
                have hRlen := TopKFacts.effWidth_sound hRfacts hwR
                obtain ⟨hrFk, hp_eq⟩ := matchPureJoinEq_sound hmp
                have hNN : NonNullOn (DAG.read (tables db g) a) rFk :=
                  hRfacts.2.2.1 rFk (List.contains_iff_mem.mp hnnMem)
                have hks' : ∀ sk ∈ ks', sk.col < wR := fun sk hsk =>
                  of_decide_eq_true (List.all_eq_true.mp hksLt sk hsk)
                have hcompR := keysComparable_of_schema_sortable hRfacts hsort
                set mMin := bestMinMult (DAG.read tab a) rFk sName baseSPk
                have hmm_base := bestMinMult_sound hRfacts (rFk := rFk) (sName := sName) (baseSPk := baseSPk)
                have hmult : ∀ r ∈ DAG.read (tables db g) a,
                    mMin ≤ ((DAG.read (tables db g) b).filter fun s => test p (r ++ s)).length := by
                  intro r hr
                  have hnn := hNN r hr
                  have hcong : (DAG.read (tables db g) b).filter (fun s => test p (r ++ s)) =
                      (DAG.read (tables db g) b).filter (fun s => Row.atCol s sPk == Row.atCol r rFk) := by
                    apply List.filter_congr
                    intro s _
                    have hnorm : test p (r ++ s) = test (.eq (.col rFk) (.col (wR + sPk))) (r ++ s) := by
                      rcases hp_eq with rfl | rfl
                      · rfl
                      · exact test_eq_comm _ _ _
                    rw [hnorm, test_eq_cols_iff (hRlen r hr) hrFk]
                    simp [bne_iff_ne, hnn]
                  rw [hcong, parentTableOf_count_eq db g b sPk (g.length + 1) hpar (Row.atCol r rFk)]
                  exact hmm_base r hr hnn
                set kInner := (offset + k + mMin - 1) / mMin
                have hb_read :
                    DAG.read (tables db (Node.sort ks' 0 (some kInner) a :: g)) (b + 1) =
                      DAG.read (tables db g) b := by
                  simpa using read_append db [Node.sort ks' 0 (some kInner) a] g b
                cases es? with
                | none =>
                  dsimp only at h hrem; subst hrem
                  injection h with hrep; subst hrep
                  unfold Replacement.result
                  have hstep :
                      DAG.read (tables db ([Node.sort ks offset (some k) 0,
                        Node.join .inner p 0 (b + 1), Node.sort ks 0 (some kInner) a] ++ g)) 0 =
                        limitRows (some k) ((orderRows ks
                          (joinRows .inner p (limitRows (some kInner) ((orderRows ks (DAG.read (tables db g) a)).drop 0))
                            (DAG.read (tables db g) b) none)).drop offset) := by
                    simp [tables_cons, Node.exec, DAG.read, hb_read]
                  rw [hstep]
                  exact (topK_innerJoin_minMultiplicity_eq hRlen hks' hcompR hm_pos hmult).symm
                | some es =>
                  dsimp only at h hrem
                  injection h with hrep; subst hrep
                  unfold Replacement.result
                  have hstep :
                      DAG.read (tables db ([Node.sort ks offset (some k) 0, Node.project es 0,
                        Node.join .inner p 0 (b + 1), Node.sort ks' 0 (some kInner) a] ++ g)) 0 =
                        limitRows (some k) ((orderRows ks
                          ((joinRows .inner p (limitRows (some kInner) ((orderRows ks' (DAG.read (tables db g) a)).drop 0))
                            (DAG.read (tables db g) b) none).map (project es))).drop offset) := by
                    simp [tables_cons, Node.exec, DAG.read, hb_read]
                  rw [hstep]
                  exact (topK_project_innerJoin_minMultiplicity_eq hRlen hrem hks' hcompR hm_pos hmult).symm
              · cases h
          · cases h
      · cases h

/-- **Exact List-Equality (`=`) Soundness of `topKJoinPushApply` (Rules A, B, C, and D)**.

Directly plugs into `ConditionalExpansion (fun db => db.Conforms sources ∧ ev.holds db)`. -/
theorem topKJoinPushApply_sound (ev : EvidenceBundle) (sources : Schemas) :
    ∀ db, (db.Conforms sources ∧ ev.holds db) → ∀ g n,
      (topKJoinPushApply ev sources g n).result db g =
        n.exec db (DAG.read (tables db g)) := by
  intro db hreq g n
  unfold topKJoinPushApply
  cases n with
  | sort ks offset fetch i =>
    cases fetch with
    | none => rfl
    | some k =>
      dsimp only
      have hpriorI : DAG.read (tables db g) i = (prior g i).exec db (DAG.read (tables db g)) :=
        (prior_exec db g i).symm
      cases hpI : prior g i with
      | join kind p a b =>
        rw [hpI] at hpriorI
        cases kind with
        | inner =>
          dsimp only
          cases hL : tryTopKPushLeft ev sources g ks ks offset k none p a b with
          | some rep =>
            dsimp only
            change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
            rw [hpriorI]
            exact tryTopKPushLeft_sound hreq g (es? := none) rfl hL
          | none =>
            dsimp only
            cases hR : tryTopKPushRight ev sources g ks ks offset k none p a b with
            | some rep =>
              dsimp only
              change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
              rw [hpriorI]
              exact tryTopKPushRight_sound hreq g (es? := none) rfl hR
            | none =>
              dsimp only
              cases hM : tryTopKPushMinMult ev sources g ks ks offset k none p a b with
              | none => rfl
              | some rep =>
                simp only [Option.getD_some]
                change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
                rw [hpriorI]
                exact tryTopKPushMinMult_sound hreq g (es? := none) rfl hM
        | left rw =>
          dsimp only
          cases hLJ : tryTopKPushLeftJoin ev sources g ks ks offset k none rw p a b with
          | none => rfl
          | some rep =>
            simp only [Option.getD_some]
            change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
            rw [hpriorI]
            exact tryTopKPushLeftJoin_sound hreq g (es? := none) rfl hLJ
        | _ => rfl
      | project es j =>
        rw [hpI] at hpriorI
        dsimp only
        have hpriorJ : DAG.read (tables db g) j = (prior g j).exec db (DAG.read (tables db g)) :=
          (prior_exec db g j).symm
        cases hpJ : prior g j with
        | join kind p a b =>
          rw [hpJ] at hpriorJ
          cases kind with
          | inner =>
            dsimp only
            cases hrem : ProjectionLaws.remapSortKeys es ks with
            | none => rfl
            | some ks' =>
              dsimp only
              cases hL : tryTopKPushLeft ev sources g ks ks' offset k (some es) p a b with
              | some rep =>
                dsimp only
                change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
                rw [hpriorI, Node.exec, hpriorJ]
                exact tryTopKPushLeft_sound hreq g (es? := some es) hrem hL
              | none =>
                dsimp only
                cases hR : tryTopKPushRight ev sources g ks ks' offset k (some es) p a b with
                | some rep =>
                  dsimp only
                  change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
                  rw [hpriorI, Node.exec, hpriorJ]
                  exact tryTopKPushRight_sound hreq g (es? := some es) hrem hR
                | none =>
                  dsimp only
                  cases hM : tryTopKPushMinMult ev sources g ks ks' offset k (some es) p a b with
                  | none => rfl
                  | some rep =>
                    simp only [Option.getD_some]
                    change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
                    rw [hpriorI, Node.exec, hpriorJ]
                    exact tryTopKPushMinMult_sound hreq g (es? := some es) hrem hM
          | left rw =>
            dsimp only
            cases hrem : ProjectionLaws.remapSortKeys es ks with
            | none => rfl
            | some ks' =>
              dsimp only
              cases hLJ : tryTopKPushLeftJoin ev sources g ks ks' offset k (some es) rw p a b with
              | none => rfl
              | some rep =>
                simp only [Option.getD_some]
                change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
                rw [hpriorI, Node.exec, hpriorJ]
                exact tryTopKPushLeftJoin_sound hreq g (es? := some es) hrem hLJ
          | _ => rfl
        | _ => rfl
      | _ => rfl
  | _ => rfl

/-- Bottom-up exact graph rebuild using `topKJoinPushApply`. -/
def topKJoinPushRebuildGraph (ev : EvidenceBundle) (sources : Schemas) : Graph → Rebuild
  | [] => ⟨[], id⟩
  | n :: g =>
    let b := topKJoinPushRebuildGraph ev sources g
    let node := n.mapRefs b.translate
    b.prepend (topKJoinPushApply ev sources b.graph node)

theorem topKJoinPushRebuildGraph_correct (ev : EvidenceBundle) (sources : Schemas)
    (db : DB) (hreq : db.Conforms sources ∧ ev.holds db) (g : Graph) (i : Nat) :
    let b := topKJoinPushRebuildGraph ev sources g
    DAG.read (tables db b.graph) (b.translate i) = DAG.read (tables db g) i := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    let b := topKJoinPushRebuildGraph ev sources g
    let node := n.mapRefs b.translate
    let a := topKJoinPushApply ev sources b.graph node
    cases i with
    | succ i =>
      exact (read_append db a.nodes b.graph (b.translate i)).trans (ih i)
    | zero =>
      change a.result db b.graph = n.exec db (DAG.read (tables db g))
      rw [topKJoinPushApply_sound ev sources db hreq b.graph node]
      unfold node
      rw [mapRefs_exec]
      exact exec_congr _ _ _ _ (fun j _ => ih j)

/-- Single-pass exact `MultiRoot` Top-K join pushdown pass (Rules A, B, C, and D). -/
def topKJoinPush (ev : EvidenceBundle) (sources : Schemas) (m : MultiRoot) : MultiRoot :=
  let b := topKJoinPushRebuildGraph ev sources m.graph
  ⟨b.graph, m.roots.map b.translate⟩

theorem topKJoinPush_refines_exact (ev : EvidenceBundle) (sources : Schemas) (m : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ ev.holds db) .exact
      (topKJoinPush ev sources m) m := by
  refine Refines.of_roots_rel (by simp [topKJoinPush]) fun k ha hb db hreq => ?_
  simp only [topKJoinPush, List.getElem_map]
  exact topKJoinPushRebuildGraph_correct ev sources db hreq m.graph m.roots[k]

theorem topKJoinPush_refines_bag (ev : EvidenceBundle) (sources : Schemas) (m : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag
      (topKJoinPush ev sources m) m :=
  Refines.of_exact .bag (topKJoinPush_refines_exact ev sources m)

/-- Bounded iterated exact `MultiRoot` pass pushing Top-K through chains of joins. -/
def topKJoinPushFix (fuel : Nat) (ev : EvidenceBundle) (sources : Schemas) :
    MultiRoot → MultiRoot
  | m => match fuel with
    | 0 => m
    | k + 1 =>
      let m' := topKJoinPush ev sources m
      if m' == m then m else topKJoinPushFix k ev sources m'

theorem topKJoinPushFix_refines_exact (fuel : Nat) (ev : EvidenceBundle) (sources : Schemas)
    (m : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ ev.holds db) .exact
      (topKJoinPushFix fuel ev sources m) m := by
  induction fuel generalizing m with
  | zero => exact Refines.refl _ _ _
  | succ k ih =>
    unfold topKJoinPushFix
    dsimp only
    split
    · exact Refines.refl _ _ _
    · exact Refines.trans (ih _) (topKJoinPush_refines_exact ev sources m)

theorem topKJoinPushFix_refines_bag (fuel : Nat) (ev : EvidenceBundle) (sources : Schemas)
    (m : MultiRoot) :
    Refines (fun db => db.Conforms sources ∧ ev.holds db) .bag
      (topKJoinPushFix fuel ev sources m) m :=
  Refines.of_exact .bag (topKJoinPushFix_refines_exact fuel ev sources m)

/-! ## 6. Rule E — Opt-In Eligibility Semi-Join Rewrite (`topKSemiEligibilityApply`) -/

/-- Collect distinct column indices of the right side (`≥ wL`, shifted by `- wL`) referenced
    in an expression `e`. -/
def exprRightCols (wL : Nat) : Expr → List Nat
  | .lit _ => []
  | .col c => if wL ≤ c then [c - wL] else []
  | .abs a => exprRightCols wL a
  | .add a b | .mul a b | .call _ a b => (exprRightCols wL a ++ exprRightCols wL b).eraseDups

/-- Collect distinct column indices of the right side (`≥ wL`, shifted by `- wL`) referenced
    in a predicate `p`. -/
def predRightCols (wL : Nat) : Pred → List Nat
  | .const _ | .unknown => []
  | .isNull e => exprRightCols wL e
  | .notDistinct a b | .gt a b | .eq a b => (exprRightCols wL a ++ exprRightCols wL b).eraseDups
  | .neg p => predRightCols wL p
  | .and p q | .or p q => (predRightCols wL p ++ predRightCols wL q).eraseDups

/-- Loop-prevention guard for Rule E: returns `true` when `idx` is already a Top-K on `ks`
    or already a `.join .semi`. -/
def isAlreadyTopKOrSemi (g : Graph) (idx : Nat) (ks : List SortKey) : Bool :=
  match prior g idx with
  | .sort ks0 0 (some _) _ => ks0 == ks
  | .join .semi _ _ _ => true
  | _ => false

/-- Try applying Rule E (`TopK(R ⋈ S) → TopK(TopK(R ⋉ S) ⋈ S)`) without requiring foreign-key
    completeness. Guarded so it cannot loop and only fires when `S` carries payload columns
    beyond the join-key columns referenced in `p`. -/
def tryTopKSemiEligibility (sources : Schemas) (g : Graph)
    (ks ks' : List SortKey) (offset k : Nat) (es? : Option (List Expr))
    (p : Pred) (a b : Nat) : Option Replacement :=
  if isAlreadyTopKOrSemi g a ks' then none
  else
    let schemas := tabulate (Node.schema sources) g
    match DAG.read schemas a, DAG.read schemas b with
    | some sR, some sS =>
      let wR := sR.length
      let wS := sS.length
      let keyCols := (predRightCols wR p).length
      if sR.sortable ks' && ks'.all (fun sk => decide (sk.col < wR)) &&
         decide (0 < keyCols) && decide (keyCols < wS) then
        let core : Graph :=
          [.join .inner p 0 (b + 2),
           .sort ks' 0 (some (offset + k)) 0,
           .join .semi p a b]
        match es? with
        | none => some ⟨.sort ks offset (some k) 0 :: core, 0⟩
        | some es => some ⟨.sort ks offset (some k) 0 :: .project es 0 :: core, 0⟩
      else none
    | _, _ => none

/-- Node-level exact (`=`) rewrite for Rule E (eligibility semi-join Top-K pushdown).
    Plugs directly into `ConditionalExpansion (fun db => db.Conforms sources)`. -/
def topKSemiEligibilityApply (sources : Schemas) (g : Graph) (n : Node) : Replacement :=
  match n with
  | .sort ks offset (some k) i =>
    match prior g i with
    | .join .inner p a b =>
      (tryTopKSemiEligibility sources g ks ks offset k none p a b).getD (.keep n)
    | .project es j =>
      match prior g j with
      | .join .inner p a b =>
        match ProjectionLaws.remapSortKeys es ks with
        | some ks' =>
          (tryTopKSemiEligibility sources g ks ks' offset k (some es) p a b).getD (.keep n)
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  | _ => .keep n

private theorem tryTopKSemiEligibility_sound {sources : Schemas}
    {db : DB} (hconf : db.Conforms sources) (g : Graph)
    {ks ks' : List SortKey} {offset k : Nat} {es? : Option (List Expr)}
    {p : Pred} {a b : Nat} {rep : Replacement}
    (hrem : match es? with | none => ks = ks' | some es => ProjectionLaws.remapSortKeys es ks = some ks')
    (h : tryTopKSemiEligibility sources g ks ks' offset k es? p a b = some rep) :
    rep.result db g =
      let joined := joinRows .inner p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none
      let inp := match es? with | none => joined | some es => joined.map (project es)
      limitRows (some k) ((orderRows ks inp).drop offset) := by
  unfold tryTopKSemiEligibility at h
  split at h
  · cases h
  · dsimp only at h
    cases hsR : DAG.read (tabulate (Node.schema sources) g) a with
    | none => rw [hsR] at h; cases h
    | some sR =>
      cases hsS : DAG.read (tabulate (Node.schema sources) g) b with
      | none => rw [hsR, hsS] at h; cases h
      | some sS =>
        rw [hsR, hsS] at h; dsimp only at h
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          rcases hcond with ⟨⟨⟨hsort, hksLt⟩, _⟩, _⟩
          have hRconf : (DAG.read (tables db g) a).Conforms sR :=
            schemaProperty_correct hconf g a hsR
          have hRlen : ∀ r ∈ DAG.read (tables db g) a, r.length = sR.length := by
            intro r hr
            have hacc := List.all_eq_true.mp hRconf r hr
            simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at hacc
            exact hacc.1.symm
          have hks' : ∀ sk ∈ ks', sk.col < sR.length := fun sk hsk =>
            of_decide_eq_true (List.all_eq_true.mp hksLt sk hsk)
          have hord : ∀ sk ∈ ks', (sR[sk.col]?.all DataType.ordered) = true := by
            intro sk hsk
            have h1 := List.all_eq_true.mp hsort sk hsk
            cases hg : sR[sk.col]? with
            | none => simp [hg] at h1
            | some dt => simpa [hg] using h1
          have hcompR : KeysComparable (· ∈ DAG.read (tables db g) a) ks' :=
            (Schema.accepts_keysComparable sR ks' hord).mono (fun r hr => List.all_eq_true.mp hRconf r hr)
          have hb_read :
              DAG.read (tables db ([Node.sort ks' 0 (some (offset + k)) 0, Node.join .semi p a b] ++ g))
                (b + 2) = DAG.read (tables db g) b := by
            simpa using read_append db [Node.sort ks' 0 (some (offset + k)) 0, Node.join .semi p a b] g b
          cases es? with
          | none =>
            dsimp only at h hrem; subst hrem
            injection h with hrep; subst hrep
            unfold Replacement.result
            have hstep :
                DAG.read (tables db ([Node.sort ks offset (some k) 0, Node.join .inner p 0 (b + 2),
                  Node.sort ks 0 (some (offset + k)) 0, Node.join .semi p a b] ++ g)) 0 =
                  limitRows (some k) ((orderRows ks
                    (joinRows .inner p
                      (limitRows (some (offset + k))
                        ((orderRows ks (joinRows .semi p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none)).drop 0))
                      (DAG.read (tables db g) b) none)).drop offset) := by
              simp [tables_cons, Node.exec, DAG.read, hb_read]
            rw [hstep]
            exact (topK_innerJoin_semiEligibility_eq hRlen hks' hcompR).symm
          | some es =>
            dsimp only at h hrem
            injection h with hrep; subst hrep
            unfold Replacement.result
            have hstep :
                DAG.read (tables db ([Node.sort ks offset (some k) 0, Node.project es 0,
                  Node.join .inner p 0 (b + 2), Node.sort ks' 0 (some (offset + k)) 0,
                  Node.join .semi p a b] ++ g)) 0 =
                  limitRows (some k) ((orderRows ks
                    ((joinRows .inner p
                      (limitRows (some (offset + k))
                        ((orderRows ks' (joinRows .semi p (DAG.read (tables db g) a) (DAG.read (tables db g) b) none)).drop 0))
                      (DAG.read (tables db g) b) none).map (project es))).drop offset) := by
              simp [tables_cons, Node.exec, DAG.read, hb_read]
            rw [hstep]
            exact (topK_project_innerJoin_semiEligibility_eq hRlen hrem hks' hcompR).symm
        · cases h

/-- **Exact List-Equality (`=`) Soundness of `topKSemiEligibilityApply` (Rule E)**. -/
theorem topKSemiEligibilityApply_sound (sources : Schemas) :
    ∀ db, db.Conforms sources → ∀ g n,
      (topKSemiEligibilityApply sources g n).result db g =
        n.exec db (DAG.read (tables db g)) := by
  intro db hconf g n
  unfold topKSemiEligibilityApply
  cases n with
  | sort ks offset fetch i =>
    cases fetch with
    | none => rfl
    | some k =>
      dsimp only
      have hpriorI : DAG.read (tables db g) i = (prior g i).exec db (DAG.read (tables db g)) :=
        (prior_exec db g i).symm
      cases hpI : prior g i with
      | join kind p a b =>
        rw [hpI] at hpriorI
        cases kind with
        | inner =>
          dsimp only
          cases hE : tryTopKSemiEligibility sources g ks ks offset k none p a b with
          | none => rfl
          | some rep =>
            simp only [Option.getD_some]
            change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
            rw [hpriorI]
            exact tryTopKSemiEligibility_sound hconf g (es? := none) rfl hE
        | _ => rfl
      | project es j =>
        rw [hpI] at hpriorI
        dsimp only
        have hpriorJ : DAG.read (tables db g) j = (prior g j).exec db (DAG.read (tables db g)) :=
          (prior_exec db g j).symm
        cases hpJ : prior g j with
        | join kind p a b =>
          rw [hpJ] at hpriorJ
          cases kind with
          | inner =>
            dsimp only
            cases hrem : ProjectionLaws.remapSortKeys es ks with
            | none => rfl
            | some ks' =>
              dsimp only
              cases hE : tryTopKSemiEligibility sources g ks ks' offset k (some es) p a b with
              | none => rfl
              | some rep =>
                simp only [Option.getD_some]
                change rep.result db g = limitRows (some k) ((orderRows ks (DAG.read (tables db g) i)).drop offset)
                rw [hpriorI, Node.exec, hpriorJ]
                exact tryTopKSemiEligibility_sound hconf g (es? := some es) hrem hE
          | _ => rfl
        | _ => rfl
      | _ => rfl
  | _ => rfl

/-- Bottom-up exact graph rebuild using `topKSemiEligibilityApply` (Rule E). -/
def topKSemiEligibilityRebuildGraph (sources : Schemas) : Graph → Rebuild
  | [] => ⟨[], id⟩
  | n :: g =>
    let b := topKSemiEligibilityRebuildGraph sources g
    let node := n.mapRefs b.translate
    b.prepend (topKSemiEligibilityApply sources b.graph node)

theorem topKSemiEligibilityRebuildGraph_correct (sources : Schemas)
    (db : DB) (hconf : db.Conforms sources) (g : Graph) (i : Nat) :
    let b := topKSemiEligibilityRebuildGraph sources g
    DAG.read (tables db b.graph) (b.translate i) = DAG.read (tables db g) i := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    let b := topKSemiEligibilityRebuildGraph sources g
    let node := n.mapRefs b.translate
    let a := topKSemiEligibilityApply sources b.graph node
    cases i with
    | succ i =>
      exact (read_append db a.nodes b.graph (b.translate i)).trans (ih i)
    | zero =>
      change a.result db b.graph = n.exec db (DAG.read (tables db g))
      rw [topKSemiEligibilityApply_sound sources db hconf b.graph node]
      unfold node
      rw [mapRefs_exec]
      exact exec_congr _ _ _ _ (fun j _ => ih j)

/-- Single-pass exact `MultiRoot` Rule E pass (eligibility semi-join Top-K pushdown). -/
def topKSemiEligibility (sources : Schemas) (m : MultiRoot) : MultiRoot :=
  let b := topKSemiEligibilityRebuildGraph sources m.graph
  ⟨b.graph, m.roots.map b.translate⟩

theorem topKSemiEligibility_refines_exact (sources : Schemas) (m : MultiRoot) :
    Refines (fun db => db.Conforms sources) .exact
      (topKSemiEligibility sources m) m := by
  refine Refines.of_roots_rel (by simp [topKSemiEligibility]) fun k ha hb db hconf => ?_
  simp only [topKSemiEligibility, List.getElem_map]
  exact topKSemiEligibilityRebuildGraph_correct sources db hconf m.graph m.roots[k]

theorem topKSemiEligibility_refines_bag (sources : Schemas) (m : MultiRoot) :
    Refines (fun db => db.Conforms sources) .bag
      (topKSemiEligibility sources m) m :=
  Refines.of_exact .bag (topKSemiEligibility_refines_exact sources m)

end SummonDB.Rules.Sort.TopKJoinPush
