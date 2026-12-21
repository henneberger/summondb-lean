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
    | some (.aggregate spec c) =>
      if spec.sets.isNone then
        match spec.keys[col]? with
        | some (.col k) => traceProbeColToScanAux g widths fuel (node + 1 + c) k
        | _ => none
      else none
    | some (.sort _ offset fetch c) =>
      if offset == 0 && fetch.isNone then
        traceProbeColToScanAux g widths fuel (node + 1 + c) col
      else none
    | some (.exchange _ c) | some (.tableSpool c) | some (.sortExchange _ _ c)
    | some (.snapshot _ _ _ c) =>
      traceProbeColToScanAux g widths fuel (node + 1 + c) col
    | some (.join kind _ l r) =>
      match kind with
      | .semi | .anti =>
        traceProbeColToScanAux g widths fuel (node + 1 + l) col
      | .inner =>
        let leftNode := node + 1 + l
        match DAG.read widths leftNode with
        | some lw =>
          if col < lw then traceProbeColToScanAux g widths fuel leftNode col
          else traceProbeColToScanAux g widths fuel (node + 1 + r) (col - lw)
        | none => none
      | .left _ =>
        let leftNode := node + 1 + l
        match DAG.read widths leftNode with
        | some lw =>
          if col < lw then traceProbeColToScanAux g widths fuel leftNode col
          else none
        | none => none
      | .right leftPad =>
        let leftNode := node + 1 + l
        match DAG.read widths leftNode with
        | some lw =>
          if leftPad == lw && !(col < lw) then
            traceProbeColToScanAux g widths fuel (node + 1 + r) (col - lw)
          else none
        | none => none
      | _ => none
    | _ => none

/-- Walk down from `startNode` in `g` tracking column `col` through `.filter`, `.calc`,
    `.project` (when `es[col]? = some (.col k)`), `.aggregate` (on `GROUP BY` keys when
    `sets = none`), pure `.sort` (no offset/limit), `.exchange`/`.tableSpool`/`.sortExchange`/
    `.snapshot`, and column-preserving `.join` nodes (`.inner` on both sides, `.semi`, `.anti`,
    `.left _` on left, `.right _` on right using `rowWidthProperty`), returning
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
      | aggregate spec c =>
        dsimp only at h
        split at h
        · cases he : spec.keys[col]? with
          | none => simp [he] at h
          | some e =>
            rw [he] at h
            cases e with
            | col k => exact ih (node + 1 + c) k h
            | _ => simp at h
        · cases h
      | sort _ offset fetch c =>
        dsimp only at h
        split at h
        · exact ih (node + 1 + c) col h
        · cases h
      | exchange _ c | tableSpool c | sortExchange _ _ c | snapshot _ _ _ c =>
        exact ih (node + 1 + c) col h
      | join kind _ l r =>
        dsimp only at h
        cases kind with
        | semi | anti => exact ih (node + 1 + l) col h
        | inner =>
          dsimp only at h
          cases hw : DAG.read widths (node + 1 + l) with
          | none => simp [hw] at h
          | some lw =>
            simp only [hw] at h
            split at h
            · exact ih (node + 1 + l) col h
            · exact ih (node + 1 + r) (col - lw) h
        | left _ =>
          dsimp only at h
          cases hw : DAG.read widths (node + 1 + l) with
          | none => simp [hw] at h
          | some lw =>
            simp only [hw] at h
            split at h
            · exact ih (node + 1 + l) col h
            · cases h
        | right leftPad =>
          dsimp only at h
          cases hw : DAG.read widths (node + 1 + l) with
          | none => simp [hw] at h
          | some lw =>
            simp only [hw] at h
            split at h
            · exact ih (node + 1 + r) (col - lw) h
            · cases h
        | _ => simp at h
      | _ => simp at h

theorem traceProbeColToScan_isScan (g : DAG.Graph) (startNode col scanNode scanCol : Nat)
    (h : traceProbeColToScan g startNode col = some (scanNode, scanCol)) :
    ∃ name, g[scanNode]? = some (.scan name) :=
  traceProbeColToScanAux_isScan g _ _ startNode col scanNode scanCol h

private theorem mem_of_mem_eraseDups {α : Type} [BEq α] {xs : List α} {x : α}
    (h : x ∈ xs.eraseDups) : x ∈ xs := by
  have hgo : ∀ (ys acc : List α), x ∈ List.eraseDups.loop ys acc → x ∈ ys ∨ x ∈ acc := by
    intro ys
    induction ys with
    | nil =>
      intro acc hx
      simp only [List.eraseDups.loop, List.mem_reverse] at hx
      exact .inr hx
    | cons y ys ih =>
      intro acc hx
      simp only [List.eraseDups.loop] at hx
      split at hx
      · rcases ih acc hx with hys | hacc
        · exact .inl (List.mem_cons_of_mem y hys)
        · exact .inr hacc
      · rcases ih (y :: acc) hx with hys | hacc
        · exact .inl (List.mem_cons_of_mem y hys)
        · rcases List.mem_cons.mp hacc with rfl | hacc'
          · exact .inl List.mem_cons_self
          · exact .inr hacc'
  rcases hgo xs [] h with hx | hx
  · exact hx
  · cases hx

private theorem getElem?_zipIdx_eq {α : Type} (xs : List α) (i k : Nat) (x : α)
    (h : xs[i]? = some x) : (xs.zipIdx k)[i]? = some (x, k + i) := by
  induction xs generalizing i k with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.zipIdx_cons]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.zipIdx_cons, List.getElem?_cons_succ]
      have h1 := ih i (k + 1) h
      have hadd : k + 1 + i = k + (i + 1) := by omega
      simpa [hadd] using h1

private theorem atCol_grouping_key (keys : List Expr) (col k : Nat) (r' : Row) (aggVals : Row)
    (he : keys[col]? = some (.col k)) :
    let indices := List.range keys.length
    let gKey := (project keys r').zipIdx.map fun (x, i) =>
      if indices.contains i then x else Cell.null
    Row.atCol (gKey ++ aggVals) col = Row.atCol r' k := by
  intro indices gKey
  have hlt : col < keys.length := by
    cases h : keys[col]? with
    | none => rw [h] at he; cases he
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  have hlen : gKey.length = keys.length := by
    simp [gKey, project]
  have hltG : col < gKey.length := hlen ▸ hlt
  rw [atCol_append_left gKey aggVals hltG]
  have hproj : (project keys r')[col]? = some (Row.atCol r' k) := by
    simp [project, he, Expr.eval]
  have hzip : ((project keys r').zipIdx)[col]? = some (Row.atCol r' k, col) := by
    simpa using getElem?_zipIdx_eq (project keys r') col 0 (Row.atCol r' k) hproj
  have hmem : col ∈ indices := List.mem_range.mpr hlt
  simp [Row.atCol, gKey, List.getElem?_map, hzip, hmem]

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
      | aggregate spec c =>
        dsimp only at h
        split at h
        · rename_i hsets
          have hsetsNone : spec.sets = none := Option.isNone_iff_eq_none.mp hsets
          cases he : spec.keys[col]? with
          | none => simp [he] at h
          | some e =>
            rw [he] at h
            cases e with
            | col k =>
              intro r hr
              rw [read_tables_of_getElem? db g node _ hn] at hr
              simp only [DAG.Node.exec, Grouping.run, hsetsNone, Option.getD_none,
                List.flatMap_cons, List.flatMap_nil, List.append_nil] at hr
              have hne : (List.range spec.keys.length).isEmpty = false := by
                have hlt : col < spec.keys.length := (List.getElem?_eq_some_iff.mp he).1
                cases hlen : spec.keys.length with
                | zero => omega
                | succ m =>
                  simp [List.range_succ]
              simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hr
              rcases hr with ⟨gKey, hgMem, rfl⟩
              have hgMap : gKey ∈ (DAG.read (DAG.tables db g) (node + 1 + c)).map
                  (fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
                    if (List.range spec.keys.length).contains i then x else Cell.null) :=
                mem_of_mem_eraseDups hgMem
              rcases List.mem_map.mp hgMap with ⟨r', hr', rfl⟩
              obtain ⟨s, hs, hcol⟩ := ih (node + 1 + c) k h r' hr'
              exact ⟨s, hs, (atCol_grouping_key spec.keys col k r' _ he).trans hcol⟩
            | _ => simp at h
        · cases h
      | sort keys offset fetch c =>
        dsimp only at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hcond
          rcases hcond with ⟨hoff, hfetch⟩
          intro r hr
          rw [read_tables_of_getElem? db g node _ hn] at hr
          simp only [DAG.Node.exec, hoff, hfetch, limitRows, List.drop_zero] at hr
          exact ih (node + 1 + c) col h r ((orderRows_perm keys _).subset hr)
        · cases h
      | exchange _ c =>
        intro r hr
        rw [read_tables_of_getElem? db g node _ hn] at hr
        exact ih (node + 1 + c) col h r hr
      | tableSpool c =>
        intro r hr
        rw [read_tables_of_getElem? db g node _ hn] at hr
        exact ih (node + 1 + c) col h r hr
      | sortExchange _ keys c =>
        intro r hr
        rw [read_tables_of_getElem? db g node _ hn] at hr
        exact ih (node + 1 + c) col h r ((orderRows_perm keys _).subset hr)
      | snapshot _ _ _ c =>
        intro r hr
        rw [read_tables_of_getElem? db g node _ hn] at hr
        simp only [DAG.Node.exec, List.mem_filter] at hr
        exact ih (node + 1 + c) col h r hr.1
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
            · rename_i hnlt
              intro r hr
              rw [read_tables_of_getElem? db g node _ hn] at hr
              simp only [DAG.Node.exec, joinRows, List.mem_filter, List.mem_flatMap,
                List.mem_map] at hr
              rcases hr.1 with ⟨a, ha, b, hb, rfl⟩
              have halen : a.length = lw :=
                DAG.rowWidthProperty.correct db trivial g (node + 1 + l) lw hw a ha
              have hge : a.length ≤ col := by omega
              obtain ⟨s, hs, hcol⟩ := ih (node + 1 + j) (col - lw) h b hb
              refine ⟨s, hs, ?_⟩
              have hright : Row.atCol (a ++ b) col = Row.atCol b (col - lw) := by
                simp [Row.atCol, List.getElem?_append_right hge, halen]
              exact hright.trans hcol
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
        | right leftPad =>
          dsimp only at h
          cases hw : DAG.read (DAG.tabulate DAG.rowWidthProperty.derive g) (node + 1 + l) with
          | none => simp [hw] at h
          | some lw =>
            simp only [hw] at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                decide_eq_false_iff_not] at hcond
              rcases hcond with ⟨hpad, hnlt⟩
              intro r hr
              rw [read_tables_of_getElem? db g node _ hn] at hr
              simp only [DAG.Node.exec, joinRows, List.mem_append] at hr
              rcases hr with hmatch | hunmatch
              · simp only [List.mem_flatMap, extend, List.mem_map, limitRows,
                  List.mem_filter] at hmatch
                rcases hmatch with ⟨a, ha, b, ⟨hb, _⟩, rfl⟩
                have halen : a.length = lw :=
                  DAG.rowWidthProperty.correct db trivial g (node + 1 + l) lw hw a ha
                have hge : a.length ≤ col := by omega
                obtain ⟨s, hs, hcol⟩ := ih (node + 1 + j) (col - lw) h b hb
                have hright : Row.atCol (a ++ b) col = Row.atCol b (col - lw) := by
                  simp [Row.atCol, List.getElem?_append_right hge, halen]
                exact ⟨s, hs, hright.trans hcol⟩
              · simp only [List.mem_map, List.mem_filter] at hunmatch
                rcases hunmatch with ⟨b, ⟨hb, _⟩, rfl⟩
                have hge : (List.replicate leftPad Cell.null).length ≤ col := by
                  simp [hpad]; omega
                obtain ⟨s, hs, hcol⟩ := ih (node + 1 + j) (col - lw) h b hb
                have hright : Row.atCol (List.replicate leftPad Cell.null ++ b) col =
                    Row.atCol b (col - lw) := by
                  rw [Row.atCol, Row.atCol, List.getElem?_append_right hge,
                    List.length_replicate, hpad]
                exact ⟨s, hs, hright.trans hcol⟩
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

/-- Plan dynamic join filter targets for a hash-joined `.inner`, `.semi`, or `.right _` node at
    `joinNode`, extracting probe-side equi-join key columns via `extractEquiSpec` and tracing
    each key column to an originating scan column via `traceProbeColToScan`. -/
def planDynamicJoinFilters (g : DAG.Graph) (policy : Policy) (joinNode : Nat) :
    List DynamicFilterTarget :=
  match g[joinNode]?, policy.widthAt joinNode with
  | some (.join kind p l _), some leftWidth =>
    match kind with
    | .inner | .semi | .right _ =>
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
    `.inner`, `.semi`, or `.right _` node whose probe-side column traces soundly to
    `target.scanNode`. -/
theorem planDynamicJoinFilters_sound (db : DB) (g : DAG.Graph) (policy : Policy)
    (joinNode : Nat) (target : DynamicFilterTarget)
    (ht : target ∈ planDynamicJoinFilters g policy joinNode) :
    ∃ kind p l r leftWidth k,
      g[joinNode]? = some (.join kind p l r) ∧
      (kind = .inner ∨ kind = .semi ∨ ∃ lw', kind = .right lw') ∧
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
        | inner | semi | right lw' =>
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
              first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨lw', rfl⟩)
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
