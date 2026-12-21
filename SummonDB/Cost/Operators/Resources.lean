import SummonDB.Cost.Profile
import SummonDB.Cost.Operators.Relational
import SummonDB.Metadata.Derivation

namespace SummonDB.Cost

open DAG

/-- Componentwise order on legacy `Weights` without modifying `SummonDB.Cost.Resources`. -/
def Weights.le (a b : Weights) : Prop :=
  a.scan ≤ b.scan ∧
  a.scalar ≤ b.scalar ∧
  a.emitRow ≤ b.emitRow ∧
  a.pair ≤ b.pair

/-- Physical sizing parameters used to translate row counts into bytes, pages, and working-set memory. -/
structure RowSizing where
  rowBytes : Nat := 64
  pageBytes : Nat := 4096
  hashEntryBytes : Nat := 32
  networkFactorBroadcast : Nat := 4
  networkFactorShuffle : Nat := 1
  deriving Repr, DecidableEq, Inhabited

/-- Resource-rich local estimate pairing cardinality with a compositional `ResourceVector`. -/
structure ResourceEstimate where
  stats : PlanStats := {}
  resources : ResourceVector := .zero
  deriving Repr, DecidableEq, Inhabited

def ResourceEstimate.rows (e : ResourceEstimate) := e.stats.rows

def RowSizing.forStats (sz : RowSizing) (e : PlanStats) :=
  {sz with rowBytes := e.rowBytes.getD sz.rowBytes}

/-- Compare hash footprints in the same units. Fall back to cardinalities
    when only one side has width statistics. -/
def RowSizing.buildSizes (sz : RowSizing) (l r : PlanStats) : Nat × Nat :=
  match l.rowBytes, r.rowBytes with
  | some a, some b => (l.rows * (sz.hashEntryBytes + a), r.rows * (sz.hashEntryBytes + b))
  | _, _ => (l.rows, r.rows)

/-- Distribution multiplier for network bytes moved by an exchange operator. -/
def distributionMultiplier (sz : RowSizing) : Distribution → Nat
  | .single => 1
  | .broadcast => sz.networkFactorBroadcast
  | .hash _ => sz.networkFactorShuffle
  | .roundRobin => sz.networkFactorShuffle

/-- Build-phase work for blocking binary operators (hash/sort build on right input `r`). -/
def buildWork (w : Weights) (buildRows : Nat) : Nat :=
  buildRows * (w.emitRow + w.scalar)

def joinResources (w : Weights) (sz : RowSizing) (l r out work : Nat) : ResourceVector :=
  let st := buildWork w r
  { work := work
    bytes := (l + r + out) * sz.rowBytes
    peakMemory := r * sz.rowBytes
    startup := st
    latency := st + work }

/-- Exact per-operator local resource model for every `DAG.Node`.
    Preserves `(localResources s w sz rows out n).work = n.work s w rows out` definitionally
    and models sequential/random I/O, bytes moved, peak working-set memory, blocking startup,
    local latency, materialization, and DML maintenance. -/
def Node.localResources (s : Stats) (w : Weights) (sz : RowSizing := {})
    (rows : Nat → Nat) (out : Nat) (n : Node) : ResourceVector :=
  let work := n.work s w rows out
  match n with
  | .scan _ =>
    let b := out * sz.rowBytes
    let io := ceilDiv b (max 1 sz.pageBytes)
    { work := work
      seqIO := io
      bytes := b
      peakMemory := if out = 0 then 0 else sz.pageBytes
      latency := work + io }
  | .values _ _ =>
    let b := out * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := b
      latency := work }
  | .tableFunctionScan _ =>
    let b := out * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if out = 0 then 0 else sz.rowBytes
      latency := work }
  | .filter _ i | .snapshot _ _ _ i | .matchRows _ i =>
    let b := (rows i + out) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if rows i = 0 then 0 else sz.rowBytes
      latency := work }
  | .project _ i | .calc _ _ i | .uncollect _ _ i =>
    let b := (rows i + out) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if rows i = 0 && out = 0 then 0 else sz.rowBytes
      latency := work }
  | .join _ _ i j => joinResources w sz (rows i) (rows j) out work
  | .correlate _ _ _ i j | .intersect _ i j | .minus _ i j =>
    let b := (rows i + rows j + out) * sz.rowBytes
    let mem := rows j * (sz.rowBytes + sz.hashEntryBytes)
    let st := buildWork w (rows j)
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .asofJoin _ i j =>
    let b := (rows i + rows j + out) * sz.rowBytes
    let mem := rows j * (sz.rowBytes + sz.hashEntryBytes)
    let st := sortWork (rows j) 1 * w.scalar
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .aggregate _ i =>
    let b := (rows i + out) * sz.rowBytes
    let mem := out * (sz.rowBytes + sz.hashEntryBytes)
    let st := rows i * w.scalar
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .sort keys _ _ i =>
    let b := (rows i + out) * sz.rowBytes
    let mem := rows i * sz.rowBytes
    let st := sortWork (rows i) keys.length * w.scalar
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .window spec i =>
    let b := (rows i + out) * sz.rowBytes
    let mem := rows i * sz.rowBytes
    let st := sortWork (rows i) spec.order.length * w.scalar
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .union all i j =>
    let b := (rows i + rows j + out) * sz.rowBytes
    let mem := if all then (if out = 0 then 0 else sz.rowBytes)
               else (rows i + rows j) * (sz.rowBytes + sz.hashEntryBytes)
    let st := if all then 0 else (rows i + rows j) * w.scalar
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .exchange dist _ =>
    let mult := distributionMultiplier sz dist
    let b := out * sz.rowBytes * mult
    let st := mult * w.emitRow
    { work := work
      bytes := b
      peakMemory := if out = 0 then 0 else sz.pageBytes
      startup := st
      latency := st + work }
  | .sortExchange dist keys i =>
    let mult := distributionMultiplier sz dist
    let b := (rows i + out * mult) * sz.rowBytes
    let mem := rows i * sz.rowBytes
    let st := sortWork (rows i) keys.length * w.scalar + mult * w.emitRow
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .tableSpool i =>
    let b := rows i * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := b
      materialization := b
      latency := work }
  | .repeatUnion _ i j =>
    let b := (rows i + rows j + out) * sz.rowBytes
    let mem := (rows i + rows j) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := mem
      materialization := mem
      latency := work }
  | .tableModify name _ i =>
    let scanB := s.rows name * sz.rowBytes
    let modB := rows i * sz.rowBytes
    let seq := ceilDiv scanB (max 1 sz.pageBytes)
    let rnd := ceilDiv modB (max 1 sz.pageBytes)
    let maint := rows i * w.emitRow
    { work := work
      seqIO := seq
      randIO := rnd
      bytes := scanB + modB
      peakMemory := if rows i = 0 then 0 else sz.pageBytes
      latency := work + seq + rnd
      maintenance := maint }

theorem Node.localResources_work_eq (s : Stats) (w : Weights) (sz : RowSizing)
    (rows : Nat → Nat) (out : Nat) (n : Node) :
    (Node.localResources s w sz rows out n).work = n.work s w rows out := by
  cases n <;> rfl

theorem Node.localResources_empty_values (s : Stats) (w : Weights) (sz : RowSizing)
    (rows : Nat → Nat) :
    Node.localResources s w sz rows 0 (.values [] []) = ResourceVector.zero := by
  simp [Node.localResources, Node.work, ResourceVector.zero]

theorem Node.localResources_scan_bytes (s : Stats) (w : Weights) (sz : RowSizing)
    (rows : Nat → Nat) (out : Nat) (name : String) :
    (Node.localResources s w sz rows out (.scan name)).bytes = out * sz.rowBytes := rfl

theorem Node.localResources_join_peakMemory (s : Stats) (w : Weights) (sz : RowSizing)
    (rows : Nat → Nat) (out : Nat) (k : JoinKind) (p : Pred) (i j : Nat) :
    (Node.localResources s w sz rows out (.join k p i j)).peakMemory =
      rows j * sz.rowBytes := rfl

theorem Node.work_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (rows : Nat → Nat) (out : Nat) (n : Node) :
    n.work s w₁ rows out ≤ n.work s w₂ rows out := by
  rcases hw with ⟨hscan, hscal, hemit, hpair⟩
  match n with
  | .scan _ =>
    exact Nat.mul_le_mul_left out hscan
  | .tableFunctionScan (.search q t) =>
    exact Nat.add_le_add (Nat.mul_le_mul_left out hemit) (Nat.mul_le_mul_left _ hscal)
  | .values _ _ | .tableFunctionScan (.series ..) | .exchange _ _ | .tableSpool _ =>
    exact Nat.mul_le_mul_left out hemit
  | .filter _ _ | .window _ _ | .matchRows _ _ | .snapshot _ _ _ _ =>
    exact Nat.mul_le_mul_left _ hscal
  | .project es _ =>
    simp only [Node.work]
    exact Nat.mul_le_mul_left out (Nat.add_le_add hemit (Nat.mul_le_mul_left _ hscal))
  | .calc p es i =>
    simp only [Node.work]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hscal)
      (Nat.mul_le_mul_left out (Nat.add_le_add hemit (Nat.mul_le_mul_left _ hscal)))
  | .union all i j =>
    simp only [Node.work]
    apply Nat.add_le_add (Nat.mul_le_mul_left out hemit)
    cases all
    · exact Nat.mul_le_mul_left _ hscal
    · exact Nat.le_refl 0
  | .intersect _ i j | .minus _ i j | .sort _ _ _ i | .sortExchange _ _ i | .uncollect _ _ i =>
    simp only [Node.work]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hscal) (Nat.mul_le_mul_left out hemit)
  | .join _ p i j | .correlate _ p _ i j =>
    simp only [Node.work]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hpair (Nat.mul_le_mul_left _ hscal))
  | .aggregate spec i =>
    simp only [Node.work]
    have hht :
        (if spec.keys.isEmpty then 0
         else spec.sets.elim 1 List.length * rows i * w₁.scalar + out * w₁.emitRow) ≤
        (if spec.keys.isEmpty then 0
         else spec.sets.elim 1 List.length * rows i * w₂.scalar + out * w₂.emitRow) := by
      split
      · exact Nat.le_refl 0
      · exact Nat.add_le_add (Nat.mul_le_mul_left _ hscal) (Nat.mul_le_mul_left out hemit)
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ hscal) hht)
      (Nat.mul_le_mul_left out hemit)
  | .asofJoin spec i j =>
    simp only [Node.work]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hscal)
      (Nat.mul_le_mul_left _ (Nat.add_le_add hpair (Nat.mul_le_mul_left _ hscal)))
  | .repeatUnion spec i j =>
    simp only [Node.work]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hpair (Nat.mul_le_mul_left _ hscal))
  | .tableModify name _ i =>
    simp only [Node.work]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hscan) (Nat.mul_le_mul_left _ hemit)

theorem Node.localResources_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (rows : Nat → Nat) (out : Nat) (n : Node) :
    Node.localResources s w₁ sz rows out n ≤ Node.localResources s w₂ sz rows out n := by
  have hwork := Node.work_mono_weights s hw rows out n
  rcases hw with ⟨hscan, hscal, hemit, hpair⟩
  have hbuild : ∀ r, buildWork w₁ r ≤ buildWork w₂ r := fun r =>
    Nat.mul_le_mul_left r (Nat.add_le_add hemit hscal)
  match n with
  | .scan _ =>
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, Nat.le_refl _, Nat.add_le_add_right hwork _, Nat.le_refl _, Nat.le_refl _⟩
  | .values _ _ | .tableFunctionScan _ | .filter _ _ | .project _ _ | .calc _ _ _
  | .tableSpool _ | .uncollect _ _ _ | .snapshot _ _ _ _ | .matchRows _ _ | .repeatUnion _ _ _ =>
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, Nat.le_refl _, hwork, Nat.le_refl _, Nat.le_refl _⟩
  | .join _ _ _ j | .correlate _ _ _ _ j | .intersect _ _ j | .minus _ _ j =>
    have hb := hbuild (rows j)
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, hb, Nat.add_le_add hb hwork, Nat.le_refl _, Nat.le_refl _⟩
  | .asofJoin _ _ _ | .aggregate _ _ | .sort _ _ _ _ | .window _ _ =>
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, Nat.mul_le_mul_left _ hscal,
           Nat.add_le_add (Nat.mul_le_mul_left _ hscal) hwork, Nat.le_refl _, Nat.le_refl _⟩
  | .union all i j =>
    cases all
    · have hs : (rows i + rows j) * w₁.scalar ≤ (rows i + rows j) * w₂.scalar :=
        Nat.mul_le_mul_left _ hscal
      exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
             Nat.le_refl _, hs, Nat.add_le_add hs hwork, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
             Nat.le_refl _, Nat.le_refl _, Nat.add_le_add (Nat.le_refl _) hwork,
             Nat.le_refl _, Nat.le_refl _⟩
  | .exchange dist _ =>
    have hs : distributionMultiplier sz dist * w₁.emitRow ≤
        distributionMultiplier sz dist * w₂.emitRow := Nat.mul_le_mul_left _ hemit
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, hs, Nat.add_le_add hs hwork, Nat.le_refl _, Nat.le_refl _⟩
  | .sortExchange dist keys i =>
    have hs : sortWork (rows i) keys.length * w₁.scalar +
        distributionMultiplier sz dist * w₁.emitRow ≤
        sortWork (rows i) keys.length * w₂.scalar +
        distributionMultiplier sz dist * w₂.emitRow :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hscal) (Nat.mul_le_mul_left _ hemit)
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, hs, Nat.add_le_add hs hwork, Nat.le_refl _, Nat.le_refl _⟩
  | .tableModify _ _ i =>
    have hm : rows i * w₁.emitRow ≤ rows i * w₂.emitRow := Nat.mul_le_mul_left _ hemit
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, Nat.le_refl _, Nat.add_le_add_right (Nat.add_le_add_right hwork _) _,
           Nat.le_refl _, hm⟩

/-- A join buffers the build input, whose rows may be narrower than the result. -/
def RowSizing.operatorSize (sz : RowSizing) (get : Nat → PlanStats) (out : PlanStats) :
    Node → RowSizing
  | .join _ _ _ j | .correlate _ _ _ _ j | .asofJoin _ _ j => sz.forStats (get j)
  | _ => sz.forStats out

private def inputOutputBytes (sz : RowSizing) (get : Nat → PlanStats) (out : PlanStats)
    (n : Node) : Option Nat :=
  let bytes := fun e : PlanStats => e.rows * (sz.forStats e).rowBytes
  match n with
  | .join _ _ i j | .correlate _ _ _ i j | .asofJoin _ i j | .intersect _ i j
  | .minus _ i j | .union _ i j => some (bytes (get i) + bytes (get j) + bytes out)
  | .project _ i | .calc _ _ i | .aggregate _ i | .window _ i | .uncollect _ _ i =>
    some (bytes (get i) + bytes out)
  | _ => none

def accountWidths (sz : RowSizing) (get : Nat → PlanStats) (out : PlanStats)
    (n : Node) (v : ResourceVector) : ResourceVector :=
  {v with bytes := (inputOutputBytes sz get out n).getD v.bytes}

theorem accountWidths_mono (sz : RowSizing) (get : Nat → PlanStats) (out : PlanStats)
    (n : Node) {a b : ResourceVector} (h : a ≤ b) :
    accountWidths sz get out n a ≤ accountWidths sz get out n b := by
  rcases h with ⟨w, seq, rand, bytes, rest⟩
  refine ⟨w, seq, rand, ?_, rest⟩
  simp only [accountWidths]
  cases inputOutputBytes sz get out n
  · exact bytes
  · exact Nat.le_refl _

/-- Local transfer function for `DAG.tabulate` producing row cardinality and local resources. -/
def Node.resourceEstimate (s : Stats) (w : Weights) (sz : RowSizing := {})
    (get : Nat → ResourceEstimate) (n : Node) : ResourceEstimate :=
  let inputs := ResourceEstimate.stats ∘ get
  let out := n.planStats s inputs
  let v := Node.localResources s w (sz.operatorSize inputs out n) (PlanStats.rows ∘ inputs) out.rows n
  ⟨out, accountWidths sz inputs out n v⟩

theorem resourceEstimate_stats (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) (i : Nat) :
    (read (tabulate (Node.resourceEstimate s w sz) g) i).stats =
      read (tabulate (Node.planStats s) g) i :=
  tabulate_proj_eq_stats s ResourceEstimate.stats (Node.resourceEstimate s w sz)
    rfl (fun _ _ => rfl) g i

theorem resourceEstimate_rows (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) (i : Nat)
    (h : s.refine = none := by rfl) :
    (read (tabulate (Node.resourceEstimate s w sz) g) i).rows =
      read (tabulate (Node.cardinality s) g) i := by
  rw [ResourceEstimate.rows, resourceEstimate_stats, planStats_fallback s h]

theorem resourceEstimate_work_eq_localCost (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) (i : Nat) :
    (read (tabulate (Node.resourceEstimate s w sz) g) i).resources.work =
      (read (tabulate (Node.localCost s w) g) i).cost := by
  have hrel :
      (read (tabulate (Node.resourceEstimate s w sz) g) i).stats =
        (read (tabulate (Node.localCost s w) g) i).stats ∧
      (read (tabulate (Node.resourceEstimate s w sz) g) i).resources.work =
        (read (tabulate (Node.localCost s w) g) i).cost := by
    apply derive_related (Node.resourceEstimate s w sz) (Node.localCost s w)
      (fun re e => re.stats = e.stats ∧ re.resources.work = e.cost)
    · exact ⟨rfl, rfl⟩
    · intro a b h n
      have he : ResourceEstimate.stats ∘ a = Estimate.stats ∘ b := funext fun k => (h k).1
      simp only [Node.resourceEstimate, Node.localCost, he, accountWidths, Node.localResources_work_eq, and_self]
  exact hrel.2

end SummonDB.Cost
