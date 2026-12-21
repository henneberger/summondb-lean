import SummonDB.DAG.References
import SummonDB.Cost.Accounting.Policy
import SummonDB.Cost.Operators.Physical
import SummonDB.Physical.Policy
import SummonDB.DAG.Compaction.Dense

namespace SummonDB.Physical

/-- Whether an expression is a pure column reference (no computation). -/
def isPureColExpr : Expr → Bool
  | .col _ => true
  | _ => false

/-- Leaf nodes that are cheap to re-scan inline rather than materializing as a CTE. -/
def isCheapLeaf : DAG.Node → Bool
  | .scan _ => true
  | .values _ _ => true
  | _ => false

/-- Whether node `n` at offset `i` in `g` is cheap to re-scan inline rather than materializing
as a CTE: either a cheap leaf (`.scan`, `.values`), or a pure column `.project` directly over
a cheap leaf (which would otherwise block per-consumer scan pushdown without avoiding work). -/
def isCheapCteCandidate (g : DAG.Graph) (i : Nat) (n : DAG.Node) : Bool :=
  isCheapLeaf n ||
  match n with
  | .project es child =>
    es.all isPureColExpr &&
      match g[i + 1 + child]? with
      | some c => isCheapLeaf c
      | none => false
  | _ => false

/-- Whether offset `i` in a compacted single-root graph `g` (with root `0`) should be
materialized as a CTE producer: it must be an in-bounds non-root, non-cheap node
with structural reference count strictly greater than `1`. -/
def isCteProducer (g : DAG.Graph) (i : Nat) : Bool :=
  match g[i]? with
  | none => false
  | some n => decide (0 < i) && !isCheapCteCandidate g i n && decide (DAG.refCount g [0] i > 1)

/-- Ordered list of CTE producer offsets for a compacted single-root graph `g` (with root `0`),
in bottom-up topological order (largest offset first, strictly descending).
Because every dependency edge `src → dst` in `DAG.Graph` satisfies `src < dst`,
no CTE producer in this schedule can depend on any later CTE producer. -/
def cteProducers (g : DAG.Graph) : List Nat :=
  (List.range g.length).reverse.filter (isCteProducer g)

/-- A private scan can receive its own column layout and runtime filter. Keep
    selective filters and expensive expressions shared. For two consumers,
    also allow a simple column comparison when writing and rereading the
    filtered rows would touch at least as many rows as another scan. -/
private def inlineScan (g : DAG.Graph) (rows : Nat → Nat) (i readers : Nat) :
    Option DAG.Graph := do
  let rec walk : Nat → Nat → Bool → Option DAG.Graph
    | 0, _, _ => none
    | fuel+1, j, filtered => do
      let n ← g[j]?
      match n with
      | .scan _ =>
        guard (!filtered || (readers == 2 && rows i > 0 && rows j ≤ (readers+1) * rows i))
        return [n]
      | .project es c =>
        guard (es.all isPureColExpr)
        return .project es 0 :: (← walk fuel (j+1+c) filtered)
      | .filter p c | .calc p _ c =>
        guard (!filtered)
        if let .calc _ es _ := n then guard (es.all isPureColExpr)
        match p with
        | .gt (.col _) (.col _) | .eq (.col _) (.col _) =>
          return n.mapRefs (fun _ => 0) :: (← walk fuel (j+1+c) true)
        | _ => none
      | _ => none
  walk (g.length-i) i false

/-- Lower inline sharing before demand propagation. Give each independent
    reader a distinct scan offset, even when both use the same bound scan ID.
    Hash decisions follow their original node through the final compaction. -/
def specializeScanConsumers (g : DAG.Graph) (policy : Policy) (rows : Nat → Nat)
    (canProject : String → Bool) : DAG.Graph × Policy := Id.run do
  let mut clones : List (Nat × DAG.Graph) := []
  for i in List.range g.length do
    let readers := DAG.refCount g [0] i
    if readers ≤ 1 then continue
    let some chain := inlineScan g rows i readers | continue
    let some (.scan name) := chain.getLast? | continue
    if canProject name then clones := (i, chain) :: clones
  if clones.isEmpty then return (g,policy)
  let mut b : DAG.Rebuild := ⟨[],id⟩
  for (n,i) in g.zipIdx.reverse do
    let copy := fun j => (clones.lookup (i+1+j)).getD []
    let replacement := match n.refs with
      | [l,r] =>
        let a := copy l
        let c := copy r
        let shift := a.length + c.length
        let left := if a.isEmpty then b.translate l + shift else 0
        let right := if c.isEmpty then b.translate r + shift else a.length
        let node := match n with
          | .join k p _ _ => DAG.Node.join k p left right
          | .union all _ _ => .union all left right
          | .intersect all _ _ => .intersect all left right
          | .minus all _ _ => .minus all left right
          | _ => n.mapRefs (fun j => if j == l then left else right)
        node :: (a ++ c)
      | [j] =>
        let chain := copy j
        if chain.isEmpty then [n.mapRefs b.translate] else n.mapRefs (fun _ => 0) :: chain
      | _ => [n.mapRefs b.translate]
    b := b.prepend ⟨replacement,0⟩
  let some compact := (DAG.MultiRoot.single b.graph).compactChecked | return (g,policy)
  let decisions := policy.decisions.filterMap fun (i,d) =>
    (compact.mapOffset (b.translate i)).map (·,d)
  if decisions.length != policy.decisions.length then return (g,policy)
  return (compact.plan.graph, {policy with decisions})

/-- Charge each reachable producer once plus materialization or rescans. In graph
    order every consumer contributes before its inputs. Inline projections
    pass their full demand to the leaf, whereas a CTE executes its inputs once.
    No references originating in a dead branch contribute to demand. -/
def scheduledResources (w : Weights) (sz : Cost.RowSizing) (m : DAG.MultiRoot)
    (entries : Array Cost.ResourceEstimate) (charge : Cost.Charge) : Cost.ResourceVector := Id.run do
  let mut demand := Array.replicate m.graph.length 0
  for root in m.roots do
    demand := demand.modify root (· + 1)
  let mut total := Cost.ResourceVector.zero
  for (node, i) in m.graph.zipIdx do
    let readers := demand[i]!
    if readers == 0 then continue
    let e := entries[i]!
    let localCost := charge i node (fun j => entries[i + 1 + j]?.getD default) e
    total := total.serial localCost
    let inlineNode := readers > 1 && (isCheapCteCandidate m.graph i node ||
      (inlineScan m.graph (fun j => entries[j]!.rows) i readers).isSome)
    if readers > 1 then
      let extra := if inlineNode then localCost.repeatSerial (readers - 1)
        else
          let spool := Cost.spoolResources w (sz.forStats e.stats) e.rows readers
          match node with
          | .tableSpool _ =>
            -- Explicit spools already pay for their materialized output.
            let work := readers * (e.rows * w.scan)
            { work, latency := work, bytes := readers * spool.materialization }
          | _ => spool
      total := total.serial extra
    let copies := if inlineNode then readers else 1
    for j in node.refs do
      demand := demand.modify (i + 1 + j) (· + copies)
  return total

theorem isCteProducer_lt_length (g : DAG.Graph) {i : Nat}
    (h : isCteProducer g i = true) : i < g.length := by
  unfold isCteProducer at h
  cases hget : g[i]? with
  | none => simp [hget] at h
  | some n => exact (List.getElem?_eq_some_iff.mp hget).1

theorem isCteProducer_pos (g : DAG.Graph) {i : Nat}
    (h : isCteProducer g i = true) : 0 < i := by
  unfold isCteProducer at h
  cases hget : g[i]? with
  | none => simp [hget] at h
  | some n =>
    simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1

theorem isCteProducer_refCount_gt_one (g : DAG.Graph) {i : Nat}
    (h : isCteProducer g i = true) : DAG.refCount g [0] i > 1 := by
  unfold isCteProducer at h
  cases hget : g[i]? with
  | none => simp [hget] at h
  | some n =>
    simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

theorem isCteProducer_not_cheapCteCandidate (g : DAG.Graph) {i : Nat} {n : DAG.Node}
    (hget : g[i]? = some n) (h : isCteProducer g i = true) :
    isCheapCteCandidate g i n = false := by
  unfold isCteProducer at h
  simp only [hget, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

theorem isCteProducer_not_cheapLeaf (g : DAG.Graph) {i : Nat} {n : DAG.Node}
    (hget : g[i]? = some n) (h : isCteProducer g i = true) : isCheapLeaf n = false := by
  have hc := isCteProducer_not_cheapCteCandidate g hget h
  unfold isCheapCteCandidate at hc
  exact (Bool.or_eq_false_iff.mp hc).1

theorem isCteProducer_not_scan (g : DAG.Graph) {i : Nat} {name : String}
    (hget : g[i]? = some (.scan name)) : isCteProducer g i = false := by
  unfold isCteProducer
  simp [hget, isCheapCteCandidate, isCheapLeaf]

theorem isCteProducer_not_simple_project_scan (g : DAG.Graph) {i : Nat} {es : List Expr}
    {child : Nat} {name : String}
    (hget : g[i]? = some (.project es child))
    (hpure : es.all isPureColExpr = true)
    (hchild : g[i + 1 + child]? = some (.scan name)) :
    isCteProducer g i = false := by
  unfold isCteProducer
  simp [hget, isCheapCteCandidate, isCheapLeaf, hpure, hchild]

theorem mem_cteProducers_iff (g : DAG.Graph) (i : Nat) :
    i ∈ cteProducers g ↔ isCteProducer g i = true := by
  unfold cteProducers
  simp only [List.mem_filter, List.mem_reverse, List.mem_range]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨isCteProducer_lt_length g h, h⟩

private theorem range_pairwise_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    subst hb
    exact ha

/-- `cteProducers g` is strictly descending in graph offset (largest offset / deepest node first). -/
theorem cteProducers_pairwise_gt (g : DAG.Graph) :
    (cteProducers g).Pairwise (· > ·) := by
  unfold cteProducers
  apply List.Pairwise.filter
  rw [List.pairwise_reverse]
  exact (range_pairwise_lt g.length).imp (fun h => h)

/-- Every CTE producer offset appears at most once in `cteProducers g`. -/
theorem cteProducers_nodup (g : DAG.Graph) : (cteProducers g).Nodup :=
  (cteProducers_pairwise_gt g).imp (fun h => Nat.ne_of_gt h)

/-- Every offset in `cteProducers g` has structural reference count `> 1` and is strictly `< g.length`. -/
theorem cteProducers_refCount_gt_one (g : DAG.Graph) {i : Nat}
    (hi : i ∈ cteProducers g) : DAG.refCount g [0] i > 1 ∧ i < g.length := by
  have hprod := (mem_cteProducers_iff g i).mp hi
  exact ⟨isCteProducer_refCount_gt_one g hprod, isCteProducer_lt_length g hprod⟩

/-- Every offset in `cteProducers g` is strictly positive (never the root `0`). -/
theorem cteProducers_pos (g : DAG.Graph) {i : Nat}
    (hi : i ∈ cteProducers g) : 0 < i :=
  isCteProducer_pos g ((mem_cteProducers_iff g i).mp hi)

/-- Bottom-up topological property: no CTE producer in `cteProducers g` can transitively
depend on any later CTE producer in the list. -/
theorem cteProducers_topological (g : DAG.Graph) :
    (cteProducers g).Pairwise (fun a b => ¬ DAG.Reach g a b) :=
  (cteProducers_pairwise_gt g).imp fun hgt hreach => by
    have hle := DAG.reach_le hreach
    omega

/-- No CTE producer in `cteProducers g` has a direct input edge to any later CTE producer. -/
theorem cteProducers_no_forward_edge (g : DAG.Graph) :
    (cteProducers g).Pairwise (fun a b => ¬ DAG.DirectEdge g a b) :=
  (cteProducers_pairwise_gt g).imp fun hgt hedge => by
    have hlt := DAG.directEdge_lt hedge
    omega

end SummonDB.Physical
