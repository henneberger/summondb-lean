import SummonDB.Physical.Policy
import SummonDB.Physical.Join.Keys
import SummonDB.Metadata.Width

namespace SummonDB.Physical

/-!
## Dynamic Join Filter Planning and Column Provenance Tracing

Traces probe-side join key columns down through filters, projections, calcs, and
left-preserving joins to their originating base `.scan` nodes and column indices,
with a formal soundness proof that every probe row's key value originates from a
row of that base scan.
-/

/-- Target base scan and column receiving a dynamic filter from equi-join key `condIdx`. -/
structure DynamicFilterTarget where
  condIdx : Nat
  scanNode : Nat
  scanCol : Nat
  deriving Repr, DecidableEq, Hashable

private def traceProbeColToScanAux (g : DAG.Graph) (widths : List (Option Nat)) :
    Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, node, col =>
    match g[node]? with
    | some (.scan _) => some (node, col)
    | some (.filter _ c) => traceProbeColToScanAux g widths fuel (node + 1 + c) col
    | some (.project es c) =>
      match es[col]? with
      | some (.col k) => traceProbeColToScanAux g widths fuel (node + 1 + c) k
      | _ => none
    | some (.calc _ es c) =>
      match es[col]? with
      | some (.col k) => traceProbeColToScanAux g widths fuel (node + 1 + c) k
      | _ => none
    | some (.join kind _ l _) =>
      match kind with
      | .semi | .anti =>
        traceProbeColToScanAux g widths fuel (node + 1 + l) col
      | .inner | .left _ =>
        let leftNode := node + 1 + l
        match DAG.read widths leftNode with
        | some lw =>
          if col < lw then traceProbeColToScanAux g widths fuel leftNode col
          else none
        | none => none
      | _ => none
    | _ => none

/-- Walk down from `startNode` in `g` tracking column `col` through `.filter`, `.calc`,
    `.project` (when `es[col]? = some (.col k)`), and left-preserving `.join` nodes
    (`.inner`, `.semi`, `.anti`, `.left _` using `rowWidthProperty`), returning
    `some (scanNode, scanCol)` upon reaching a `.scan _` node. -/
def traceProbeColToScan (g : DAG.Graph) (startNode : Nat) (col : Nat) : Option (Nat × Nat) :=
  let widths := DAG.tabulate DAG.rowWidthProperty.derive g
  traceProbeColToScanAux g widths (g.length - startNode) startNode col

private theorem read_tables_of_getElem? (db : DB) (g : DAG.Graph) (k : Nat) (n : DAG.Node)
    (h : g[k]? = some n) :
    DAG.read (DAG.tables db g) k =
      n.exec db (fun c => DAG.read (DAG.tables db g) (k + 1 + c)) := by
  induction g generalizing k with
  | nil => simp at h
  | cons m g ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [DAG.tables_cons, DAG.read, List.getElem?_cons_zero, Option.getD_some]
      congr 1
      funext c
      simp [DAG.read, Nat.add_comm]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [DAG.tables_cons, DAG.read_cons, ih k h]
      congr 1
      funext c
      have heq : k + 1 + 1 + c = (k + 1 + c) + 1 := by omega
      rw [heq, DAG.read_cons]

private theorem atCol_project_col (es : List Expr) (col k : Nat) (r : Row)
    (h : es[col]? = some (.col k)) :
    Row.atCol (project es r) col = Row.atCol r k := by
  simp only [Row.atCol, project, List.getElem?_map, h]
  rfl

private theorem traceProbeColToScanAux_isScan (g : DAG.Graph) (widths : List (Option Nat))
    (fuel node col scanNode scanCol : Nat)
    (h : traceProbeColToScanAux g widths fuel node col = some (scanNode, scanCol)) :
    ∃ name, g[scanNode]? = some (.scan name) := by
  induction fuel generalizing node col with
  | zero => simp [traceProbeColToScanAux] at h
  | succ fuel ih =>
    unfold traceProbeColToScanAux at h
    cases hn : g[node]? with
    | none => simp [hn] at h
    | some n =>
      rw [hn] at h
      cases n with
      | scan name =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨name, hn⟩
      | filter _ c =>
        exact ih (node + 1 + c) col h
      | project es c =>
        dsimp only at h
        cases he : es[col]? with
        | none => simp [he] at h
        | some e =>
          rw [he] at h
          cases e with
          | col k => exact ih (node + 1 + c) k h
          | _ => simp at h
      | «calc» _ es c =>
        dsimp only at h
        cases he : es[col]? with
        | none => simp [he] at h
        | some e =>
          rw [he] at h
          cases e with
          | col k => exact ih (node + 1 + c) k h
          | _ => simp at h
      | join kind _ l _ =>
        dsimp only at h
        cases kind with
        | semi | anti => exact ih (node + 1 + l) col h
        | inner | left _ =>
          dsimp only at h
          cases hw : DAG.read widths (node + 1 + l) with
          | none => simp [hw] at h
          | some lw =>
            simp only [hw] at h
            split at h
            · exact ih (node + 1 + l) col h
            · cases h
        | _ => simp at h
      | _ => simp at h

theorem traceProbeColToScan_isScan (g : DAG.Graph) (startNode col scanNode scanCol : Nat)
    (h : traceProbeColToScan g startNode col = some (scanNode, scanCol)) :
    ∃ name, g[scanNode]? = some (.scan name) :=
  traceProbeColToScanAux_isScan g _ _ startNode col scanNode scanCol h

private theorem traceProbeColToScanAux_sound (db : DB) (g : DAG.Graph)
    (fuel node col scanNode scanCol : Nat)
    (h : traceProbeColToScanAux g (DAG.tabulate DAG.rowWidthProperty.derive g)
      fuel node col = some (scanNode, scanCol)) :
    ∀ r ∈ DAG.read (DAG.tables db g) node,
      ∃ s ∈ DAG.read (DAG.tables db g) scanNode,
        Row.atCol r col = Row.atCol s scanCol := by
  induction fuel generalizing node col with
  | zero => simp [traceProbeColToScanAux] at h
  | succ fuel ih =>
    unfold traceProbeColToScanAux at h
    cases hn : g[node]? with
    | none => simp [hn] at h
    | some n =>
      rw [hn] at h
      cases n with
      | scan name =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro r hr
        exact ⟨r, hr, rfl⟩
      | filter p c =>
        intro r hr
        rw [read_tables_of_getElem? db g node _ hn] at hr
        simp only [DAG.Node.exec, List.mem_filter] at hr
        exact ih (node + 1 + c) col h r hr.1
      | project es c =>
        dsimp only at h
        cases he : es[col]? with
        | none => simp [he] at h
        | some e =>
          rw [he] at h
          cases e with
          | col k =>
            intro r hr
            rw [read_tables_of_getElem? db g node _ hn] at hr
            simp only [DAG.Node.exec, List.mem_map] at hr
            rcases hr with ⟨r', hr', rfl⟩
            obtain ⟨s, hs, hcol⟩ := ih (node + 1 + c) k h r' hr'
            exact ⟨s, hs, (atCol_project_col es col k r' he).trans hcol⟩
          | _ => simp at h
      | «calc» p es c =>
        dsimp only at h
        cases he : es[col]? with
        | none => simp [he] at h
        | some e =>
          rw [he] at h
          cases e with
          | col k =>
            intro r hr
            rw [read_tables_of_getElem? db g node _ hn] at hr
            simp only [DAG.Node.exec, List.mem_map, List.mem_filter] at hr
            rcases hr with ⟨r', ⟨hr', _⟩, rfl⟩
            obtain ⟨s, hs, hcol⟩ := ih (node + 1 + c) k h r' hr'
            exact ⟨s, hs, (atCol_project_col es col k r' he).trans hcol⟩
          | _ => simp at h
      | join kind p l j =>
        dsimp only at h
        cases kind with
        | semi =>
          intro r hr
          rw [read_tables_of_getElem? db g node _ hn] at hr
          simp only [DAG.Node.exec, joinRows, List.mem_filter] at hr
          exact ih (node + 1 + l) col h r hr.1
        | anti =>
          intro r hr
          rw [read_tables_of_getElem? db g node _ hn] at hr
          simp only [DAG.Node.exec, joinRows, List.mem_filter] at hr
          exact ih (node + 1 + l) col h r hr.1
        | inner =>
          dsimp only at h
          cases hw : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) (node + 1 + l) with
          | none => simp [hw] at h
          | some lw =>
            simp only [hw] at h
            split at h
            · rename_i hlt
              intro r hr
              rw [read_tables_of_getElem? db g node _ hn] at hr
              simp only [DAG.Node.exec, joinRows, List.mem_filter, List.mem_flatMap,
                List.mem_map] at hr
              rcases hr.1 with ⟨a, ha, b, _, rfl⟩
              have halen : a.length = lw :=
                DAG.rowWidthProperty.correct db trivial g (node + 1 + l) lw hw a ha
              obtain ⟨s, hs, hcol⟩ := ih (node + 1 + l) col h a ha
              exact ⟨s, hs, (atCol_append_left a b (halen ▸ hlt)).trans hcol⟩
            · cases h
        | left rw_ =>
          dsimp only at h
          cases hw : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) (node + 1 + l) with
          | none => simp [hw] at h
          | some lw =>
            simp only [hw] at h
            split at h
            · rename_i hlt
              intro r hr
              rw [read_tables_of_getElem? db g node _ hn] at hr
              simp only [DAG.Node.exec, joinRows, List.mem_flatMap] at hr
              rcases hr with ⟨a, ha, hxt⟩
              have halen : a.length = lw :=
                DAG.rowWidthProperty.correct db trivial g (node + 1 + l) lw hw a ha
              obtain ⟨s, hs, hcol⟩ := ih (node + 1 + l) col h a ha
              unfold extend at hxt
              split at hxt
              · simp only [List.mem_singleton] at hxt
                subst hxt
                exact ⟨s, hs, (atCol_append_left a _ (halen ▸ hlt)).trans hcol⟩
              · rcases List.mem_map.mp hxt with ⟨b, _, rfl⟩
                exact ⟨s, hs, (atCol_append_left a b (halen ▸ hlt)).trans hcol⟩
            · cases h
        | _ => simp at h
      | _ => simp at h

/-- Soundness of `traceProbeColToScan`: if tracing column `col` from `startNode` reaches
    `(scanNode, scanCol)`, then every row produced at `startNode` has its `col` value
    present in column `scanCol` of some row of `scanNode`. -/
theorem traceProbeColToScan_sound (db : DB) (g : DAG.Graph)
    (startNode col scanNode scanCol : Nat)
    (h : traceProbeColToScan g startNode col = some (scanNode, scanCol)) :
    ∀ r ∈ DAG.read (DAG.tables db g) startNode,
      ∃ s ∈ DAG.read (DAG.tables db g) scanNode,
        Row.atCol r col = Row.atCol s scanCol :=
  traceProbeColToScanAux_sound db g (g.length - startNode) startNode col scanNode scanCol h

/-- Plan dynamic join filter targets for a hash-joined `.inner` or `.semi` node at `joinNode`,
    extracting probe-side equi-join key columns via `extractEquiSpec` and tracing each key
    column to an originating scan column via `traceProbeColToScan`. -/
def planDynamicJoinFilters (g : DAG.Graph) (policy : Policy) (joinNode : Nat) :
    List DynamicFilterTarget :=
  match g[joinNode]?, policy.widthAt joinNode with
  | some (.join kind p l _), some leftWidth =>
    match kind with
    | .inner | .semi =>
      let spec := extractEquiSpec leftWidth p
      if spec.eligible then
        let probeNode := joinNode + 1 + l
        spec.keys.zipIdx.filterMap fun (k, condIdx) =>
          match traceProbeColToScan g probeNode k.leftCol with
          | some (scanNode, scanCol) => some { condIdx, scanNode, scanCol }
          | none => none
      else []
    | _ => []
  | _, _ => []

private theorem mem_zipIdx_zero_getElem? {α : Type} (xs : List α) {x : α} {i : Nat}
    (h : (x, i) ∈ xs.zipIdx) : xs[i]? = some x := by
  have hgo : ∀ (ys : List α) (k : Nat), (x, i) ∈ ys.zipIdx k → k ≤ i ∧ ys[i - k]? = some x := by
    intro ys
    induction ys with
    | nil => intro k hk; cases hk
    | cons y ys ih =>
      intro k hk
      simp only [List.zipIdx_cons, List.mem_cons] at hk
      rcases hk with ⟨rfl, rfl⟩ | htl
      · exact ⟨Nat.le_refl _, by simp⟩
      · obtain ⟨hle, hget⟩ := ih (k + 1) htl
        refine ⟨Nat.le_of_succ_le hle, ?_⟩
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        exact hget
  simpa using (hgo xs 0 h).2

/-- Every planned dynamic join filter target corresponds to an equi-join key on a hash-joined
    `.inner` or `.semi` node whose probe-side column traces soundly to `target.scanNode`. -/
theorem planDynamicJoinFilters_sound (db : DB) (g : DAG.Graph) (policy : Policy)
    (joinNode : Nat) (target : DynamicFilterTarget)
    (ht : target ∈ planDynamicJoinFilters g policy joinNode) :
    ∃ kind p l r leftWidth k,
      g[joinNode]? = some (.join kind p l r) ∧
      (kind = .inner ∨ kind = .semi) ∧
      policy.widthAt joinNode = some leftWidth ∧
      (extractEquiSpec leftWidth p).keys[target.condIdx]? = some k ∧
      traceProbeColToScan g (joinNode + 1 + l) k.leftCol = some (target.scanNode, target.scanCol) ∧
      ∀ row ∈ DAG.read (DAG.tables db g) (joinNode + 1 + l),
        ∃ s ∈ DAG.read (DAG.tables db g) target.scanNode,
          Row.atCol row k.leftCol = Row.atCol s target.scanCol := by
  unfold planDynamicJoinFilters at ht
  cases hg : g[joinNode]? with
  | none => simp [hg] at ht
  | some n =>
    rw [hg] at ht
    cases hw : policy.widthAt joinNode with
    | none => simp [hw] at ht
    | some leftWidth =>
      rw [hw] at ht
      cases n with
      | join kind p l r =>
        dsimp only at ht
        cases kind with
        | inner | semi =>
          dsimp only at ht
          split at ht
          · rw [List.mem_filterMap] at ht
            rcases ht with ⟨⟨k, condIdx⟩, hmem, htrace⟩
            have hk : (extractEquiSpec leftWidth p).keys[condIdx]? = some k :=
              mem_zipIdx_zero_getElem? _ hmem
            cases htr : traceProbeColToScan g (joinNode + 1 + l) k.leftCol with
            | none => simp [htr] at htrace
            | some sc =>
              rcases sc with ⟨sn, sc⟩
              simp only [htr, Option.some.injEq] at htrace
              subst htrace
              refine ⟨_, p, l, r, leftWidth, k, rfl, ?_, rfl, hk, htr,
                traceProbeColToScan_sound db g (joinNode + 1 + l) k.leftCol sn sc htr⟩
              first | exact .inl rfl | exact .inr rfl
          · cases ht
        | _ => simp at ht
      | _ => simp at ht

/-- Plan dynamic join filter targets on the right-hand (probe) side of a build-left hash-joined
    `.inner`, `.semi`, or `.anti` node at `joinNode`, extracting equi-join key columns via
    `extractEquiSpec` and tracing each key's `rightCol` down from the right child
    `joinNode + 1 + r` to an originating scan column via `traceProbeColToScan`. -/
def planDynamicJoinFiltersRight (g : DAG.Graph) (policy : Policy) (joinNode : Nat) :
    List DynamicFilterTarget :=
  match g[joinNode]?, policy.widthAt joinNode with
  | some (.join kind p _ r), some leftWidth =>
    match kind with
    | .inner | .semi | .anti =>
      let spec := extractEquiSpec leftWidth p
      if spec.eligible then
        let probeNode := joinNode + 1 + r
        spec.keys.zipIdx.filterMap fun (k, condIdx) =>
          match traceProbeColToScan g probeNode k.rightCol with
          | some (scanNode, scanCol) => some { condIdx, scanNode, scanCol }
          | none => none
      else []
    | _ => []
  | _, _ => []

/-- Every planned right-side dynamic join filter target corresponds to an equi-join key on a
    hash-joined `.inner`, `.semi`, or `.anti` node whose right-side column traces soundly from
    the right child `joinNode + 1 + r` to `target.scanNode`. -/
theorem planDynamicJoinFiltersRight_sound (db : DB) (g : DAG.Graph) (policy : Policy)
    (joinNode : Nat) (target : DynamicFilterTarget)
    (ht : target ∈ planDynamicJoinFiltersRight g policy joinNode) :
    ∃ kind p l r leftWidth k,
      g[joinNode]? = some (.join kind p l r) ∧
      (kind = .inner ∨ kind = .semi ∨ kind = .anti) ∧
      policy.widthAt joinNode = some leftWidth ∧
      (extractEquiSpec leftWidth p).keys[target.condIdx]? = some k ∧
      traceProbeColToScan g (joinNode + 1 + r) k.rightCol = some (target.scanNode, target.scanCol) ∧
      ∀ row ∈ DAG.read (DAG.tables db g) (joinNode + 1 + r),
        ∃ s ∈ DAG.read (DAG.tables db g) target.scanNode,
          Row.atCol row k.rightCol = Row.atCol s target.scanCol := by
  unfold planDynamicJoinFiltersRight at ht
  cases hg : g[joinNode]? with
  | none => simp [hg] at ht
  | some n =>
    rw [hg] at ht
    cases hw : policy.widthAt joinNode with
    | none => simp [hw] at ht
    | some leftWidth =>
      rw [hw] at ht
      cases n with
      | join kind p l r =>
        dsimp only at ht
        cases kind with
        | inner | semi | anti =>
          dsimp only at ht
          split at ht
          · rw [List.mem_filterMap] at ht
            rcases ht with ⟨⟨k, condIdx⟩, hmem, htrace⟩
            have hk : (extractEquiSpec leftWidth p).keys[condIdx]? = some k :=
              mem_zipIdx_zero_getElem? _ hmem
            cases htr : traceProbeColToScan g (joinNode + 1 + r) k.rightCol with
            | none => simp [htr] at htrace
            | some sc =>
              rcases sc with ⟨sn, sc⟩
              simp only [htr, Option.some.injEq] at htrace
              subst htrace
              refine ⟨_, p, l, r, leftWidth, k, rfl, ?_, rfl, hk, htr,
                traceProbeColToScan_sound db g (joinNode + 1 + r) k.rightCol sn sc htr⟩
              first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
          · cases ht
        | _ => simp at ht
      | _ => simp at ht

end SummonDB.Physical
