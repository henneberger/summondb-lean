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
  rows : Nat := 0
  resources : ResourceVector := .zero
  deriving Repr, DecidableEq, Inhabited

/-- Distribution multiplier for network bytes moved by an exchange operator. -/
def distributionMultiplier (sz : RowSizing) : Distribution → Nat
  | .single => 1
  | .broadcast => sz.networkFactorBroadcast
  | .hash _ => sz.networkFactorShuffle
  | .roundRobin => sz.networkFactorShuffle

/-- Build-phase work for blocking binary operators (hash/sort build on right input `r`). -/
def buildWork (w : Weights) (buildRows : Nat) : Nat :=
  buildRows * (w.emitRow + w.scalar)

/-- Probe-phase work for binary join/correlate operators (probing `l` rows against `r` rows). -/
def probeWork (w : Weights) (p : Pred) (l r : Nat) : Nat :=
  l * r * (w.pair + p.work * w.scalar)

private def sortWork (n keys : Nat) : Nat :=
  n * (Nat.log2 n + 1) * keys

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
  | .filter _ i =>
    let b := (rows i + out) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if rows i = 0 then 0 else sz.rowBytes
      latency := work }
  | .project _ i =>
    let b := (rows i + out) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if rows i = 0 && out = 0 then 0 else sz.rowBytes
      latency := work }
  | .calc _ _ i =>
    let b := (rows i + out) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if rows i = 0 && out = 0 then 0 else sz.rowBytes
      latency := work }
  | .join _ _ i j =>
    let b := (rows i + rows j + out) * sz.rowBytes
    let mem := rows j * (sz.rowBytes + sz.hashEntryBytes)
    let st := buildWork w (rows j)
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .correlate _ _ _ i j =>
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
  | .intersect _ i j =>
    let b := (rows i + rows j + out) * sz.rowBytes
    let mem := rows j * (sz.rowBytes + sz.hashEntryBytes)
    let st := buildWork w (rows j)
    { work := work
      bytes := b
      peakMemory := mem
      startup := st
      latency := st + work }
  | .minus _ i j =>
    let b := (rows i + rows j + out) * sz.rowBytes
    let mem := rows j * (sz.rowBytes + sz.hashEntryBytes)
    let st := buildWork w (rows j)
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
  | .uncollect _ _ i =>
    let b := (rows i + out) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if rows i = 0 && out = 0 then 0 else sz.rowBytes
      latency := work }
  | .snapshot _ _ _ i =>
    let b := (rows i + out) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if rows i = 0 then 0 else sz.rowBytes
      latency := work }
  | .matchRows _ i =>
    let b := (rows i + out) * sz.rowBytes
    { work := work
      bytes := b
      peakMemory := if rows i = 0 then 0 else sz.rowBytes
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
      rows j * (sz.rowBytes + sz.hashEntryBytes) := rfl

theorem Node.work_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (rows : Nat → Nat) (out : Nat) (n : Node) :
    n.work s w₁ rows out ≤ n.work s w₂ rows out := by
  rcases hw with ⟨hscan, hscal, hemit, hpair⟩
  match n with
  | .scan _ =>
    exact Nat.mul_le_mul_left out hscan
  | .values _ _ | .tableFunctionScan _ | .exchange _ _ | .tableSpool _ =>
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
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hscal) (Nat.mul_le_mul_left out hemit)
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
  | .asofJoin _ _ j =>
    have hs : sortWork (rows j) 1 * w₁.scalar ≤ sortWork (rows j) 1 * w₂.scalar :=
      Nat.mul_le_mul_left _ hscal
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, hs, Nat.add_le_add hs hwork, Nat.le_refl _, Nat.le_refl _⟩
  | .aggregate _ i =>
    have hs : rows i * w₁.scalar ≤ rows i * w₂.scalar := Nat.mul_le_mul_left _ hscal
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, hs, Nat.add_le_add hs hwork, Nat.le_refl _, Nat.le_refl _⟩
  | .sort keys _ _ i =>
    have hs : sortWork (rows i) keys.length * w₁.scalar ≤
        sortWork (rows i) keys.length * w₂.scalar := Nat.mul_le_mul_left _ hscal
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, hs, Nat.add_le_add hs hwork, Nat.le_refl _, Nat.le_refl _⟩
  | .window spec i =>
    have hs : sortWork (rows i) spec.order.length * w₁.scalar ≤
        sortWork (rows i) spec.order.length * w₂.scalar := Nat.mul_le_mul_left _ hscal
    exact ⟨hwork, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           Nat.le_refl _, hs, Nat.add_le_add hs hwork, Nat.le_refl _, Nat.le_refl _⟩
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

/-- Local transfer function for `DAG.tabulate` producing row cardinality and local resources. -/
def Node.resourceEstimate (s : Stats) (w : Weights) (sz : RowSizing := {})
    (get : Nat → ResourceEstimate) (n : Node) : ResourceEstimate :=
  let rows := ResourceEstimate.rows ∘ get
  let out := n.cardinality s rows
  ⟨out, Node.localResources s w sz rows out n⟩

theorem resourceEstimate_rows (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) (i : Nat) :
    (read (tabulate (Node.resourceEstimate s w sz) g) i).rows =
      read (tabulate (Node.cardinality s) g) i := by
  apply derive_related (Node.resourceEstimate s w sz) (Node.cardinality s) (fun e n => e.rows = n)
  · rfl
  · intro a b h n
    change n.cardinality s (ResourceEstimate.rows ∘ a) = n.cardinality s b
    rw [show ResourceEstimate.rows ∘ a = b from funext h]

theorem resourceEstimate_work_eq_localCost (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) (i : Nat) :
    (read (tabulate (Node.resourceEstimate s w sz) g) i).resources.work =
      (read (tabulate (Node.localCost s w) g) i).cost := by
  have hrel :
      (read (tabulate (Node.resourceEstimate s w sz) g) i).rows =
        (read (tabulate (Node.localCost s w) g) i).rows ∧
      (read (tabulate (Node.resourceEstimate s w sz) g) i).resources.work =
        (read (tabulate (Node.localCost s w) g) i).cost := by
    apply derive_related (Node.resourceEstimate s w sz) (Node.localCost s w)
      (fun re e => re.rows = e.rows ∧ re.resources.work = e.cost)
    · exact ⟨rfl, rfl⟩
    · intro a b h n
      have hrows : ResourceEstimate.rows ∘ a = Estimate.rows ∘ b :=
        funext fun k => (h k).1
      constructor
      · change n.cardinality s (ResourceEstimate.rows ∘ a) = n.cardinality s (Estimate.rows ∘ b)
        rw [hrows]
      · change (Node.localResources s w sz (ResourceEstimate.rows ∘ a)
          (n.cardinality s (ResourceEstimate.rows ∘ a)) n).work =
          n.work s w (Estimate.rows ∘ b) (n.cardinality s (Estimate.rows ∘ b))
        rw [Node.localResources_work_eq, hrows]
  exact hrel.2

end SummonDB.Cost
