import SummonDB.Physical.Join.RightBuild
import SummonDB.DAG.BagReplacement
import SummonDB.Metadata.Width

namespace SummonDB.Physical

/-!
## Physical Orientation of Inner Hash Joins

When an inner hash join has an estimated left input strictly smaller than its right input
(and known input widths `lw`, `rw` with non-empty equi-join keys), swapping the two inputs
so that the hash table is built on the smaller side (`L`) and probed by the larger side (`R`),
with `swapJoinPred lw rw p` and a restoring projection `restoreCols lw rw`, preserves
bag-equivalence while recording `.hashJoin rw` on the reoriented join node.
-/

/-- Projection expressions that restore `(a ++ b)` column order from `(b ++ a)`
    when `a.length = lw` and `b.length = rw`. -/
def restoreCols (lw rw : Nat) : List Expr :=
  (List.range' rw lw ++ List.range rw).map Expr.col

private theorem map_range'_atCol_append (a b : Row) :
    (List.range' b.length a.length).map (Row.atCol (b ++ a)) = a := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Row.atCol]
    have hge : b.length ≤ b.length + i := Nat.le_add_right _ _
    rw [List.getElem?_append_right hge]
    have hsub : b.length + i - b.length = i := Nat.add_sub_cancel_left _ _
    rw [hsub, List.getElem?_eq_getElem h2]
    rfl

private theorem map_range_atCol_append (a b : Row) :
    (List.range b.length).map (Row.atCol (b ++ a)) = b := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Row.atCol]
    rw [List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
    rfl

/-- Evaluating `restoreCols lw rw` on `(b ++ a)` restores `(a ++ b)`. -/
theorem restoreCols_eval (lw rw : Nat) (a b : Row)
    (ha : a.length = lw) (hb : b.length = rw) :
    project (restoreCols lw rw) (b ++ a) = a ++ b := by
  subst ha
  subst hb
  simp only [restoreCols, project, List.map_append, List.map_map]
  have hfn : (Expr.eval (b ++ a) ∘ Expr.col) = Row.atCol (b ++ a) := rfl
  rw [hfn, map_range'_atCol_append, map_range_atCol_append]

/-- Single-step bag-equivalence for inner-join orientation: swapping inputs `(R, L)` with
    `swapJoinPred lw rw p` and projecting via `restoreCols lw rw` is bag-equivalent to
    `joinRows .inner p L R`. -/
theorem orientInner_step_bagEq (lw rw : Nat) (p : Pred) (L R : Table)
    (hL : ∀ a ∈ L, a.length = lw) (hR : ∀ b ∈ R, b.length = rw) :
    BagEq ((joinRows .inner (swapJoinPred lw rw p) R L).map (project (restoreCols lw rw)))
      (joinRows .inner p L R) := by
  have heq :
      (joinRows .inner (swapJoinPred lw rw p) R L).map (project (restoreCols lw rw)) =
        buildLeftInnerRows lw rw p R L := by
    unfold buildLeftInnerRows
    apply List.map_congr_left
    intro r hr
    simp only [joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
    rcases hr.1 with ⟨b, hb, a, ha, rfl⟩
    have hal : a.length = lw := hL a ha
    have hbl : b.length = rw := hR b hb
    rw [restoreCols_eval lw rw a b hal hbl, ← hbl, List.drop_left, List.take_left]
  rw [heq]
  exact buildLeftInnerRows_bagEq lw rw p L R hL hR

/-- State accumulated while rebuilding a DAG bottom-up for inner-join orientation. -/
structure OrientState where
  rebuild : DAG.Rebuild
  decisions : List (Nat × Decision)
  widths : List (Option Nat)

private def splitJoinConjuncts : Pred → List Pred
  | .and a b => splitJoinConjuncts a ++ splitJoinConjuncts b
  | p => [p]

private def exprAllBelow (w : Nat) : Expr → Bool
  | .abs x => exprAllBelow w x
  | .lit _ => true
  | .col i => decide (i < w)
  | .add a b | .mul a b | .call _ a b => exprAllBelow w a && exprAllBelow w b

private def predAllBelow (w : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprAllBelow w a
  | .notDistinct a b | .gt a b | .eq a b => exprAllBelow w a && exprAllBelow w b
  | .and a b | .or a b => predAllBelow w a && predAllBelow w b
  | .neg p => predAllBelow w p

private def exprAllFrom (lo : Nat) : Expr → Bool
  | .abs x => exprAllFrom lo x
  | .lit _ => true
  | .col i => decide (lo ≤ i)
  | .add a b | .mul a b | .call _ a b => exprAllFrom lo a && exprAllFrom lo b

private def predAllFrom (lo : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprAllFrom lo a
  | .notDistinct a b | .gt a b | .eq a b => exprAllFrom lo a && exprAllFrom lo b
  | .and a b | .or a b => predAllFrom lo a && predAllFrom lo b
  | .neg p => predAllFrom lo p

private def shiftDownExpr (w : Nat) : Expr → Expr
  | .abs x => .abs (shiftDownExpr w x)
  | .lit v => .lit v
  | .col i => .col (i - w)
  | .add a b => .add (shiftDownExpr w a) (shiftDownExpr w b)
  | .mul a b => .mul (shiftDownExpr w a) (shiftDownExpr w b)
  | .call fn a b => .call fn (shiftDownExpr w a) (shiftDownExpr w b)

private def conjoinSidePreds : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (conjoinSidePreds ps)

/-- Estimate effective post-filter row counts for both sides of an inner join,
    applying `stats.refine` (or `stats.kept`) to any single-side conjuncts still
    attached to `p` so build-side orientation uses post-filter cardinalities even
    when a single-side predicate has not yet been split below the join. -/
def effectiveSideRows (stats : Stats) (lw : Nat) (p : Pred)
    (psL psR : PlanStats) : Nat × Nat :=
  let cs := splitJoinConjuncts p
  let leftCs := cs.filter fun c => c != .const true && predAllBelow lw c
  let rightCs := (cs.filter fun c => c != .const true && predAllFrom lw c).map
    (fun c => c.mapExpr (shiftDownExpr lw))
  let refineSide := fun (ps : PlanStats) (sideCs : List Pred) =>
    match sideCs with
    | [] => ps.rows
    | _ =>
      let q := conjoinSidePreds sideCs
      let fallback := stats.kept q ps.rows
      match stats.refine with
      | some step => (step (fun _ => ps) (.filter q 0) fallback).rows
      | none => fallback
  (refineSide psL leftCs, refineSide psR rightCs)

/-- Single-node step for bottom-up inner-join orientation. -/
def orientInnerStep (statsTable : List PlanStats) (policy : Policy)
    (origIdx : Nat) (n : DAG.Node) (st : OrientState)
    (stats? : Option Stats := none) : OrientState :=
  let b := st.rebuild
  let node := n.mapRefs b.translate
  let keepStep : OrientState :=
    let a := DAG.Replacement.keep node
    let shifted := st.decisions.map fun (off, d) => (off + 1, d)
    let decisions' := match policy.decisionAt origIdx with
      | some d => (0, d) :: shifted
      | none => shifted
    let w := DAG.rowWidthProperty.derive (DAG.read st.widths) node
    ⟨b.prepend a, decisions', w :: st.widths⟩
  match n with
  | .join .inner p l r =>
    match policy.widthAt origIdx with
    | some lw =>
      let l' := b.translate l
      let r' := b.translate r
      match DAG.read st.widths l', DAG.read st.widths r' with
      | some lw', some rw' =>
        let psL := DAG.read statsTable (origIdx + 1 + l)
        let psR := DAG.read statsTable (origIdx + 1 + r)
        let (lRows, rRows) := match stats? with
          | some stats => effectiveSideRows stats lw' p psL psR
          | none => (psL.rows, psR.rows)
        if lw' == lw &&
           !(extractEquiSpec lw p).keys.isEmpty &&
           decide (smallerBuild { psL with rows := lRows } { psR with rows := rRows }) then
          let joinNode : DAG.Node := .join .inner (swapJoinPred lw' rw' p) r' l'
          let projNode : DAG.Node := .project (restoreCols lw' rw') 0
          let a : DAG.Replacement := ⟨[projNode, joinNode], 0⟩
          let shifted := st.decisions.map fun (off, d) => (off + 2, d)
          let wJoin := DAG.rowWidthProperty.derive (DAG.read st.widths) joinNode
          let wProj := DAG.rowWidthProperty.derive (DAG.read (wJoin :: st.widths)) projNode
          ⟨b.prepend a, (1, .hashJoin rw') :: shifted, wProj :: wJoin :: st.widths⟩
        else
          keepStep
      | _, _ => keepStep
    | none => keepStep
  | _ => keepStep

/-- Bottom-up traversal rewriting eligible inner hash joins to build on their smaller
    estimated input, while tracking `DAG.Rebuild`, translated `Policy` decisions, and
    tabulated `rowWidthProperty` values on the rebuilt graph. -/
def orientInnerGo (statsTable : List PlanStats) (policy : Policy)
    (origIdx : Nat) (g : DAG.Graph) (stats? : Option Stats := none) : OrientState :=
  match g with
  | [] => ⟨⟨[], id⟩, [], []⟩
  | n :: rest =>
    orientInnerStep statsTable policy origIdx n
      (orientInnerGo statsTable policy (origIdx + 1) rest stats?) stats?

/-- Rebuild a DAG and translate its physical `Policy`, returning both the `DAG.Rebuild`
    (with offset translation) and the updated `Policy`. -/
def orientInnerRebuild (stats : Stats) (g : DAG.Graph) (policy : Policy) :
    DAG.Rebuild × Policy :=
  let statsTable := DAG.tabulate (DAG.Node.planStats stats) g
  let st := orientInnerGo statsTable policy 0 g (some stats)
  (st.rebuild, { decisions := st.decisions, maxBuildRows := policy.maxBuildRows })

/-- Reorient eligible inner hash joins in `g` so that the smaller estimated side is on the
    right (build side), returning the rewritten graph and translated physical `Policy`. -/
def orientInnerGraph (stats : Stats) (g : DAG.Graph) (policy : Policy) :
    DAG.Graph × Policy :=
  let (b, policy') := orientInnerRebuild stats g policy
  (b.graph, policy')

private theorem orientInnerStep_widths (statsTable : List PlanStats) (policy : Policy)
    (origIdx : Nat) (n : DAG.Node) (st : OrientState) (stats? : Option Stats)
    (h : st.widths = DAG.tabulate DAG.rowWidthProperty.derive st.rebuild.graph) :
    (orientInnerStep statsTable policy origIdx n st stats?).widths =
      DAG.tabulate DAG.rowWidthProperty.derive
        (orientInnerStep statsTable policy origIdx n st stats?).rebuild.graph := by
  unfold orientInnerStep
  dsimp only
  cases n with
  | join kind p l r =>
    cases kind with
    | inner =>
      dsimp only
      cases policy.widthAt origIdx with
      | none =>
        simp only [DAG.Rebuild.prepend, DAG.Replacement.keep, List.singleton_append,
          DAG.tabulate, h]
      | some lw =>
        dsimp only
        cases DAG.read st.widths (st.rebuild.translate l) with
        | none =>
          simp only [DAG.Rebuild.prepend, DAG.Replacement.keep, List.singleton_append,
            DAG.tabulate, h]
        | some lw' =>
          cases DAG.read st.widths (st.rebuild.translate r) with
          | none =>
            simp only [DAG.Rebuild.prepend, DAG.Replacement.keep, List.singleton_append,
              DAG.tabulate, h]
          | some rw' =>
            dsimp only
            cases stats? <;> dsimp only <;> split
            all_goals simp only [DAG.Rebuild.prepend, DAG.Replacement.keep,
              List.cons_append, List.singleton_append, List.nil_append, DAG.tabulate, h]
    | _ =>
      simp only [DAG.Rebuild.prepend, DAG.Replacement.keep, List.singleton_append,
        DAG.tabulate, h]
  | _ =>
    simp only [DAG.Rebuild.prepend, DAG.Replacement.keep, List.singleton_append,
      DAG.tabulate, h]

theorem orientInnerGo_widths (statsTable : List PlanStats) (policy : Policy) :
    ∀ (origIdx : Nat) (g : DAG.Graph) (stats? : Option Stats := none),
      (orientInnerGo statsTable policy origIdx g stats?).widths =
        DAG.tabulate DAG.rowWidthProperty.derive
          (orientInnerGo statsTable policy origIdx g stats?).rebuild.graph
  | _, [], _ => rfl
  | origIdx, n :: rest, stats? =>
    orientInnerStep_widths statsTable policy origIdx n _ stats?
      (orientInnerGo_widths statsTable policy (origIdx + 1) rest stats?)

private theorem orientInnerStep_translate_zero (statsTable : List PlanStats) (policy : Policy)
    (origIdx : Nat) (n : DAG.Node) (st : OrientState) (stats? : Option Stats) :
    (orientInnerStep statsTable policy origIdx n st stats?).rebuild.translate 0 = 0 := by
  unfold orientInnerStep
  dsimp only
  cases n with
  | join kind p l r =>
    cases kind with
    | inner =>
      dsimp only
      cases policy.widthAt origIdx with
      | none => rfl
      | some lw =>
        dsimp only
        cases DAG.read st.widths (st.rebuild.translate l) with
        | none => rfl
        | some lw' =>
          cases DAG.read st.widths (st.rebuild.translate r) with
          | none => rfl
          | some rw' =>
            dsimp only
            cases stats? <;> dsimp only <;> split <;> rfl
    | _ => rfl
  | _ => rfl

theorem orientInnerGo_translate_zero (statsTable : List PlanStats) (policy : Policy)
    (origIdx : Nat) (g : DAG.Graph) (stats? : Option Stats := none) :
    (orientInnerGo statsTable policy origIdx g stats?).rebuild.translate 0 = 0 := by
  cases g with
  | nil => rfl
  | cons n rest =>
    exact orientInnerStep_translate_zero statsTable policy origIdx n _ stats?

private theorem keep_step_bagEq (db : DB) (n : DAG.Node) (rest : DAG.Graph)
    (b : DAG.Rebuild) (hn : n.preservesBag = true)
    (ih : ∀ j, BagEq (DAG.read (DAG.tables db b.graph) (b.translate j))
      (DAG.read (DAG.tables db rest) j)) (i : Nat) :
    let b' := b.prepend (DAG.Replacement.keep (n.mapRefs b.translate))
    BagEq (DAG.read (DAG.tables db b'.graph) (b'.translate i))
      (DAG.read (DAG.tables db (n :: rest)) i) := by
  cases i with
  | succ i =>
    have hread := DAG.read_append db [n.mapRefs b.translate] b.graph (b.translate i)
    simpa [DAG.Rebuild.prepend, DAG.Replacement.keep, hread] using ih i
  | zero =>
    change BagEq ((n.mapRefs b.translate).exec db (DAG.read (DAG.tables db b.graph)))
      (n.exec db (DAG.read (DAG.tables db rest)))
    rw [DAG.mapRefs_exec]
    exact DAG.Node.exec_bag_congr db n hn _ _ (fun j _ => ih j)

private theorem orientInnerStep_bagEq (statsTable : List PlanStats) (policy : Policy)
    (db : DB) (origIdx : Nat) (n : DAG.Node) (rest : DAG.Graph) (st : OrientState)
    (stats? : Option Stats)
    (hn : n.preservesBag = true)
    (hwidths : st.widths = DAG.tabulate DAG.rowWidthProperty.derive st.rebuild.graph)
    (ih : ∀ j, BagEq (DAG.read (DAG.tables db st.rebuild.graph) (st.rebuild.translate j))
      (DAG.read (DAG.tables db rest) j))
    (i : Nat) :
    let b' := (orientInnerStep statsTable policy origIdx n st stats?).rebuild
    BagEq (DAG.read (DAG.tables db b'.graph) (b'.translate i))
      (DAG.read (DAG.tables db (n :: rest)) i) := by
  unfold orientInnerStep
  dsimp only
  cases n with
  | join kind p l r =>
    cases kind with
    | inner =>
      dsimp only
      cases policy.widthAt origIdx with
      | none => exact keep_step_bagEq db _ rest st.rebuild hn ih i
      | some lw =>
        dsimp only
        cases hl' : DAG.read st.widths (st.rebuild.translate l) with
        | none => exact keep_step_bagEq db _ rest st.rebuild hn ih i
        | some lw' =>
          cases hr' : DAG.read st.widths (st.rebuild.translate r) with
          | none => exact keep_step_bagEq db _ rest st.rebuild hn ih i
          | some rw' =>
            dsimp only
            have hswap_ok :
                BagEq (DAG.read (DAG.tables db (st.rebuild.prepend
                  ⟨[.project (restoreCols lw' rw') 0,
                    .join .inner (swapJoinPred lw' rw' p)
                      (st.rebuild.translate r) (st.rebuild.translate l)], 0⟩).graph)
                  ((st.rebuild.prepend
                    ⟨[.project (restoreCols lw' rw') 0,
                      .join .inner (swapJoinPred lw' rw' p)
                        (st.rebuild.translate r) (st.rebuild.translate l)], 0⟩).translate i))
                  (DAG.read (DAG.tables db (.join .inner p l r :: rest)) i) := by
              cases i with
              | succ i =>
                let joinNode : DAG.Node :=
                  .join .inner (swapJoinPred lw' rw' p)
                    (st.rebuild.translate r) (st.rebuild.translate l)
                let projNode : DAG.Node := .project (restoreCols lw' rw') 0
                have hread := DAG.read_append db [projNode, joinNode]
                  st.rebuild.graph (st.rebuild.translate i)
                simpa [DAG.Rebuild.prepend, hread] using ih i
              | zero =>
                let L := DAG.read (DAG.tables db st.rebuild.graph) (st.rebuild.translate l)
                let R := DAG.read (DAG.tables db st.rebuild.graph) (st.rebuild.translate r)
                have hL : ∀ a ∈ L, a.length = lw' := by
                  have hc := DAG.Property.correct DAG.rowWidthProperty db trivial
                    st.rebuild.graph (st.rebuild.translate l)
                  rw [← hwidths, hl'] at hc
                  exact hc lw' rfl
                have hR : ∀ b ∈ R, b.length = rw' := by
                  have hc := DAG.Property.correct DAG.rowWidthProperty db trivial
                    st.rebuild.graph (st.rebuild.translate r)
                  rw [← hwidths, hr'] at hc
                  exact hc rw' rfl
                have hstep :
                    BagEq ((joinRows .inner (swapJoinPred lw' rw' p) R L).map
                      (project (restoreCols lw' rw')))
                      (joinRows .inner p L R) :=
                  orientInner_step_bagEq lw' rw' p L R hL hR
                have hcong :
                    BagEq (joinRows .inner p L R)
                      (DAG.read (DAG.tables db (.join .inner p l r :: rest)) 0) :=
                  DAG.Node.exec_bag_congr db (.join .inner p l r) hn
                    (fun j => DAG.read (DAG.tables db st.rebuild.graph) (st.rebuild.translate j))
                    (DAG.read (DAG.tables db rest))
                    (fun j _ => ih j)
                exact BagEq.trans hstep hcong
            cases stats? <;> dsimp only <;> split
            · exact hswap_ok
            · exact keep_step_bagEq db _ rest st.rebuild hn ih i
            · exact hswap_ok
            · exact keep_step_bagEq db _ rest st.rebuild hn ih i
    | _ => exact keep_step_bagEq db _ rest st.rebuild hn ih i
  | _ => exact keep_step_bagEq db _ rest st.rebuild hn ih i

/-- Bottom-up `orientInnerGo` preserves bag-equivalence at every translated node offset
    when all nodes in the graph preserve bag-equivalence. -/
theorem orientInnerGo_bagEq (statsTable : List PlanStats) (policy : Policy) (db : DB) :
    ∀ (origIdx : Nat) (g : DAG.Graph) (stats? : Option Stats := none),
      (∀ n ∈ g, n.preservesBag = true) →
      ∀ (i : Nat),
        let b := (orientInnerGo statsTable policy origIdx g stats?).rebuild
        BagEq (DAG.read (DAG.tables db b.graph) (b.translate i))
          (DAG.read (DAG.tables db g) i)
  | _, [], _, _, _ => BagEq.refl _
  | origIdx, n :: rest, stats?, hbag, i =>
    orientInnerStep_bagEq statsTable policy db origIdx n rest _ stats?
      (hbag n (by simp))
      (orientInnerGo_widths statsTable policy (origIdx + 1) rest stats?)
      (orientInnerGo_bagEq statsTable policy db (origIdx + 1) rest stats?
        (fun m hm => hbag m (by simp [hm])))
      i

/-- End-to-end bag-equivalence of `orientInnerRebuild` at every translated offset. -/
theorem orientInnerRebuild_bagEq (stats : Stats) (g : DAG.Graph) (policy : Policy)
    (db : DB) (hbag : ∀ n ∈ g, n.preservesBag = true) (i : Nat) :
    let (b, _) := orientInnerRebuild stats g policy
    BagEq (DAG.read (DAG.tables db b.graph) (b.translate i))
      (DAG.read (DAG.tables db g) i) :=
  orientInnerGo_bagEq (DAG.tabulate (DAG.Node.planStats stats) g) policy db 0 g (some stats) hbag i

/-- End-to-end root bag-equivalence of `orientInnerGraph`. -/
theorem orientInnerGraph_bagEq (stats : Stats) (g : DAG.Graph) (policy : Policy)
    (db : DB) (hbag : ∀ n ∈ g, n.preservesBag = true) :
    BagEq (DAG.eval db (orientInnerGraph stats g policy).1) (DAG.eval db g) := by
  have h0 := orientInnerRebuild_bagEq stats g policy db hbag 0
  have htr := orientInnerGo_translate_zero (DAG.tabulate (DAG.Node.planStats stats) g) policy 0 g (some stats)
  simpa [orientInnerGraph, orientInnerRebuild, htr, DAG.read_drop] using h0

theorem orientInnerGraph_maxBuildRows (stats : Stats) (g : DAG.Graph) (policy : Policy) :
    (orientInnerGraph stats g policy).2.maxBuildRows = policy.maxBuildRows := rfl

end SummonDB.Physical
