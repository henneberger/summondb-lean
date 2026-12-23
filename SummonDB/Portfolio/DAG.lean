import SummonDB.Optimizer.Workload
import SummonDB.Portfolio.Advisor

/-! Admission for a selected, certified workload. Producer identities here
are offsets scoped to this plan, never durable Iceberg generation keys. -/
namespace SummonDB.Portfolio
open DAG

structure SharedNode where
  offset : Nat
  consumers : List Nat
  bytes : Nat
  deriving Repr, BEq

structure Placement where
  candidates : List SharedNode
  decision : Decision
  deriving Repr

private def price (o : Optimizer) (entries : List Cost.ResourceEstimate) (live : List Nat) :=
  o.prices.price (live.foldl (fun total i =>
    total.serial (read entries i).resources) Cost.ResourceVector.zero)

/-- Materialization is optional. Count distinct root slots rather than
paths through a self join. Exclude base scans and complete query results.
Only charge work that disappears when the reader stops at the cut. -/
def chooseShared {o : Optimizer} {q : OptimizationRequest} (r : OptimizationResult o q)
    (budget : Nat) (repeats : Nat) (fuel := 128) : Except String Placement := do
  let m := r.plan
  let entries := r.selected.estimates.entries
  let roots := m.roots.map fun k => reachableFrom m.graph [k]
  let direct := (roots.map fun live => repeats * price o entries live).toArray
  let counts := Cost.multiRootDirectCounts m
  let mut candidates := #[]
  let mut producers := #[]
  let mut routes := []
  for (n,i) in m.graph.zipIdx do
    if read counts i < 2 || m.roots.contains i then continue
    match n with
    | .scan _ | .values .. | .tableModify .. => continue
    | _ => pure ()
    let consumers := roots.zipIdx.filterMap fun (live,k) =>
      if live.contains i then some k else none
    if consumers.length < 2 then continue
    let e := read entries i
    let width := max 1 (o.sizing.forStats e.stats).rowBytes
    let bytes := max 1 e.rows * width
    let id := toString i
    let input := reachableFrom m.graph [i]
    let build := price o entries input + o.prices.price {materialization := bytes}
    let lookup := o.prices.price (Cost.consumerReadUnit
      {Cost.SharingOverhead.paged with readBytesPerRow := width} e.rows)
    candidates := candidates.push ⟨i,consumers,bytes⟩
    producers := producers.push ⟨id,bytes,build⟩
    -- Cut only the producer's outgoing edges. A descendant still needed
    -- through a sibling edge remains part of the reader's price.
    let cut := m.graph.set i (.values [] [])
    for k in consumers do
      let live := (reachableFrom cut [m.roots[k]!]).erase i
      routes := ⟨id,k,[id],repeats * (lookup + price o entries live)⟩ :: routes
  return ⟨candidates.toList, (← admit direct producers routes budget (fuel := fuel)).1⟩

end SummonDB.Portfolio

namespace SummonDB.Portfolio
open DAG

-- Reference lowering for a single immutable database. Evaluate only the
-- producer's reachable graph, then substitute its table at the same slot.
-- This is execution-local and does not authorize reuse after a pin change.
private def materializeAt (db : DB) (sources : Schemas) (g : Graph) (i : Nat) : Graph :=
  match (tabulate (Node.schema sources) g)[i]?.join with
  | none => g
  | some schema =>
    let producer : MultiRoot := ⟨g,[i]⟩
    let rows := (producer.compact.eval db).headD []
    g.set i (.values schema rows)

private theorem set_materialized (db : DB) (schema : Schema) (g : Graph) (i : Nat) :
    tables db (g.set i (.values schema (DAG.read (tables db g) i))) = tables db g := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.set_cons_succ, tables_cons, read_cons]
      rw [ih]

private theorem materializeAt_sound (db : DB) (sources : Schemas) (g : Graph) (i : Nat) :
    tables db (materializeAt db sources g i) = tables db g := by
  unfold materializeAt
  split
  · rfl
  · simp only [MultiRoot.compact_eval]
    exact set_materialized db _ g i

/-- Build from leaves towards consumers, preserving offsets until all
substitutions are complete. Compaction discards the covered base scans. -/
def Placement.prebuild (p : Placement) (db : DB) (sources : Schemas) (m : MultiRoot) : MultiRoot :=
  let offsets := p.decision.states.filterMap String.toNat?
  let g := (offsets.mergeSort (· ≥ ·)).foldl (materializeAt db sources) m.graph
  (MultiRoot.mk g m.roots).compact

theorem Placement.prebuild_sound (p : Placement) (db : DB) (sources : Schemas) (m : MultiRoot) :
    (p.prebuild db sources m).eval db = m.eval db := by
  have keep (xs : List Nat) (g : Graph) :
      tables db (xs.foldl (materializeAt db sources) g) = tables db g := by
    induction xs generalizing g with
    | nil => rfl
    | cons i xs ih => rw [List.foldl_cons, ih, materializeAt_sound]
  unfold Placement.prebuild
  rw [MultiRoot.compact_eval]
  simp only [MultiRoot.eval, evalRoots, keep]

end SummonDB.Portfolio
