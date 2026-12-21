import SummonDB.Cost.Operators.Resources

namespace SummonDB.Cost

/-!
## Physical Operator Resource Constructors (Interface for Owner 12)

Provides reusable, certified `ResourceVector` constructors for physical execution operators
(nested-loop, hash, index-lookup, and merge joins; sequential, index, and covering scans;
hash and streaming aggregation; spools) together with dominance, monotonicity, and
memory-price reversal laws.
-/

/-- Nested-loop join resources (matches `Node.localResources` for `.join` identically). -/
def nestedLoopJoinResources (w : Weights) (sz : RowSizing) (l r out : Nat) (p : Pred) :
    ResourceVector :=
  joinResources w sz l r out (probeWork w p l r)

/-- Hash join resources: builds a hash table on `r` right-side rows over `keyCount` equi-keys,
    probes with `l` left-side rows, and evaluates optional residual predicate work. -/
def hashJoinResourcesForHits (w : Weights) (sz : RowSizing)
    (l r out keyCount residualWork hits : Nat) :
    ResourceVector :=
  let build := r * (w.scan + keyCount * w.scalar)
  let probe := l * (w.pair + keyCount * w.scalar) + hits * (residualWork * w.scalar)
  let base := joinResources w sz l r out (build + buildWork w r + probe + out * w.emitRow)
  { base with peakMemory := base.peakMemory + r * sz.hashEntryBytes }

/-- Without key statistics use the larger input as a fanout estimate. -/
def hashJoinResources (w : Weights) (sz : RowSizing) (l r out keyCount residualWork : Nat) :
    ResourceVector :=
  hashJoinResourcesForHits w sz l r out keyCount residualWork (max l r)

/-- Index-lookup join resources: probes a prebuilt right-side index `l` times (`randIO := l`)
    without building an in-memory hash table (`peakMemory := 0`). -/
def indexLookupJoinResources (w : Weights) (sz : RowSizing) (l out keyCount residualWork : Nat) :
    ResourceVector :=
  let probe := l * (w.pair + keyCount * w.scalar + residualWork * w.scalar)
  { work := probe
    randIO := l
    bytes := (l + out) * sz.rowBytes
    latency := l + probe }

/-- Sort-merge join resources: optionally sorts left/right inputs (`sortLeft`, `sortRight`),
    then merges in linear scan work. -/
def mergeJoinResources (w : Weights) (sz : RowSizing) (l r out keyCount : Nat)
    (sortLeft sortRight : Bool := false) : ResourceVector :=
  let sLeft := if sortLeft then sortWork l keyCount * w.scalar else 0
  let sRight := if sortRight then sortWork r keyCount * w.scalar else 0
  let mWork := (l + r) * (w.pair + keyCount * w.scalar) + out * w.emitRow
  let memLeft := if sortLeft then l * sz.rowBytes else 0
  let memRight := if sortRight then r * sz.rowBytes else 0
  let st := sLeft + sRight
  { work := st + mWork
    bytes := (l + r + out) * sz.rowBytes
    peakMemory := max memLeft memRight
    startup := st
    latency := st + mWork }

/-- Sequential table scan resources over `rows` rows. -/
def seqScanResources (w : Weights) (sz : RowSizing) (rows : Nat) : ResourceVector :=
  let work := rows * w.scan
  let b := rows * sz.rowBytes
  let io := ceilDiv b (max 1 sz.pageBytes)
  { work := work
    seqIO := io
    bytes := b
    peakMemory := if rows = 0 then 0 else sz.pageBytes
    latency := work + io }

/-- Non-covering index scan resources: seeks `matchedRows` index entries (`indexBytesPerRow`)
    followed by random heap fetches (`randIO := matchedRows`). -/
def indexScanResources (w : Weights) (sz : RowSizing) (matchedRows : Nat)
    (indexBytesPerRow : Nat := sz.hashEntryBytes) : ResourceVector :=
  let work := matchedRows * (w.scan + w.scalar)
  let idxBytes := matchedRows * indexBytesPerRow
  let heapBytes := matchedRows * sz.rowBytes
  let seq := ceilDiv idxBytes (max 1 sz.pageBytes)
  { work := work
    seqIO := seq
    randIO := matchedRows
    bytes := idxBytes + heapBytes
    peakMemory := if matchedRows = 0 then 0 else sz.pageBytes
    latency := work + seq + matchedRows }

/-- Covering (index-only) scan resources: reads only index entries with zero heap random I/O. -/
def coveringIndexScanResources (w : Weights) (sz : RowSizing) (matchedRows : Nat)
    (indexBytesPerRow : Nat := sz.hashEntryBytes) : ResourceVector :=
  let work := matchedRows * w.scan
  let idxBytes := matchedRows * indexBytesPerRow
  let seq := ceilDiv idxBytes (max 1 sz.pageBytes)
  { work := work
    seqIO := seq
    bytes := idxBytes
    peakMemory := if matchedRows = 0 then 0 else sz.pageBytes
    latency := work + seq }

/-- Hash aggregation resources: builds an in-memory hash table sized to `groups` output rows. -/
def hashAggResources (w : Weights) (sz : RowSizing) (inRows groups aggWorkTotal : Nat) :
    ResourceVector :=
  let st := inRows * w.scalar
  let work := aggWorkTotal + groups * w.emitRow
  { work := work
    bytes := (inRows + groups) * sz.rowBytes
    peakMemory := groups * (sz.rowBytes + sz.hashEntryBytes)
    startup := st
    latency := st + work }

/-- Streaming (ordered) aggregation resources: constant single-group memory and zero blocking startup. -/
def streamAggResources (w : Weights) (sz : RowSizing) (inRows groups aggWorkTotal : Nat) :
    ResourceVector :=
  let work := aggWorkTotal + groups * w.emitRow
  { work := work
    bytes := (inRows + groups) * sz.rowBytes
    peakMemory := if inRows = 0 && groups = 0 then 0 else sz.rowBytes
    startup := 0
    latency := work }

/-- Materialized spool resources for caching `rows` rows across `consumers` readers,
    optionally backed by paged sequential storage. -/
def spoolResources (w : Weights) (sz : RowSizing) (rows consumers : Nat)
    (pagedIO : Bool := false) : ResourceVector :=
  let matBytes := rows * sz.rowBytes
  let pages := if pagedIO then ceilDiv matBytes (max 1 sz.pageBytes) else 0
  let matWork := rows * w.emitRow
  let rdWork := consumers * (rows * w.scan)
  { work := matWork + rdWork
    seqIO := pages + consumers * pages
    bytes := matBytes + consumers * matBytes
    peakMemory := if pagedIO then (if rows = 0 then 0 else sz.pageBytes) else matBytes
    materialization := matBytes
    latency := matWork + rdWork + pages + consumers * pages }

/-! ### Structural and dominance theorems for physical constructors -/

theorem nestedLoopJoinResources_eq_localResources (s : Stats) (w : Weights) (sz : RowSizing)
    (rows : Nat → Nat) (out : Nat) (k : JoinKind) (p : Pred) (i j : Nat) :
    nestedLoopJoinResources w sz (rows i) (rows j) out p =
      Node.localResources s w sz rows out (.join k p i j) := rfl

theorem seqScanResources_eq_localResources (s : Stats) (w : Weights) (sz : RowSizing)
    (rows : Nat → Nat) (out : Nat) (name : String) :
    seqScanResources w sz out = Node.localResources s w sz rows out (.scan name) := rfl

/-- Covering index scan strictly dominates (componentwise `≤`) non-covering index scan
    for the same matched rows and index entry width. -/
theorem coveringIndexScan_le_indexScan (w : Weights) (sz : RowSizing)
    (matchedRows indexBytesPerRow : Nat) :
    coveringIndexScanResources w sz matchedRows indexBytesPerRow ≤
      indexScanResources w sz matchedRows indexBytesPerRow := by
  unfold coveringIndexScanResources indexScanResources
  refine ⟨?_, Nat.le_refl _, Nat.zero_le _, Nat.le_add_right _ _, Nat.le_refl _,
          Nat.le_refl _, Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _⟩
  · exact Nat.mul_le_mul_left matchedRows (Nat.le_add_right _ _)
  · dsimp only
    have hw : matchedRows * w.scan ≤ matchedRows * (w.scan + w.scalar) :=
      Nat.mul_le_mul_left matchedRows (Nat.le_add_right _ _)
    omega

/-- Streaming aggregation is componentwise `≤` hash aggregation whenever at least 1 group is emitted
    (or inputs are empty). -/
theorem streamAgg_le_hashAgg (w : Weights) (sz : RowSizing) (inRows groups aggWorkTotal : Nat)
    (h : inRows = 0 ∨ 1 ≤ groups) :
    streamAggResources w sz inRows groups aggWorkTotal ≤
      hashAggResources w sz inRows groups aggWorkTotal := by
  unfold streamAggResources hashAggResources
  refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_,
          Nat.le_refl _, Nat.zero_le _, Nat.le_add_left _ _, Nat.le_refl _, Nat.le_refl _⟩
  dsimp only
  rcases h with rfl | hg
  · cases groups with
    | zero => simp
    | succ g =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_eq, false_and]
      have h1 : 1 * sz.rowBytes ≤ (g + 1) * (sz.rowBytes + sz.hashEntryBytes) :=
        Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le g)) (Nat.le_add_right _ _)
      simpa using h1
  · split
    · exact Nat.zero_le _
    · have h1 : 1 * sz.rowBytes ≤ groups * (sz.rowBytes + sz.hashEntryBytes) :=
        Nat.mul_le_mul hg (Nat.le_add_right _ _)
      simpa using h1

/-- Hash join always requires at least as much peak memory as nested-loop join
    (strictly more whenever `r > 0` and `sz.hashEntryBytes > 0`). -/
theorem nestedLoop_peakMemory_le_hashJoin (w : Weights) (sz : RowSizing)
    (l r out keyCount residualWork : Nat) (p : Pred) :
    (nestedLoopJoinResources w sz l r out p).peakMemory ≤
      (hashJoinResources w sz l r out keyCount residualWork).peakMemory := by
  simp only [nestedLoopJoinResources, hashJoinResources, hashJoinResourcesForHits, joinResources]
  exact Nat.le_add_right _ _

theorem nestedLoop_peakMemory_lt_hashJoin (w : Weights) (sz : RowSizing)
    (l r out keyCount residualWork : Nat) (p : Pred)
    (hr : 0 < r) (hh : 0 < sz.hashEntryBytes) :
    (nestedLoopJoinResources w sz l r out p).peakMemory <
      (hashJoinResources w sz l r out keyCount residualWork).peakMemory := by
  simp only [nestedLoopJoinResources, hashJoinResources, hashJoinResourcesForHits, joinResources]
  have hpos : 0 < r * sz.hashEntryBytes := Nat.mul_pos hr hh
  omega

/-- Memory-price reversal law: under pure memory pricing (`peakMemory > 0`, all other weights `0`),
    nested-loop join is strictly cheaper than hash join whenever `r > 0` and `sz.hashEntryBytes > 0`. -/
theorem memory_price_reversal_nestedLoop_lt_hashJoin (w : Weights) (sz : RowSizing)
    (l r out keyCount residualWork : Nat) (p : Pred) (memPrice : Nat)
    (hm : 0 < memPrice) (hr : 0 < r) (hh : 0 < sz.hashEntryBytes) :
    let rw : ResourceWeights := { work := 0, peakMemory := memPrice }
    rw.price (nestedLoopJoinResources w sz l r out p) <
      rw.price (hashJoinResources w sz l r out keyCount residualWork) := by
  dsimp only [ResourceWeights.price]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  exact Nat.mul_lt_mul_of_pos_left
    (nestedLoop_peakMemory_lt_hashJoin w sz l r out keyCount residualWork p hr hh) hm

/-- Monotonicity of `hashJoinResources` in `Weights`. -/
theorem hashJoinResources_mono_weights {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (l r out keyCount residualWork : Nat) :
    hashJoinResources w₁ sz l r out keyCount residualWork ≤
      hashJoinResources w₂ sz l r out keyCount residualWork := by
  rcases hw with ⟨hscan, hscal, hemit, hpair⟩
  unfold hashJoinResources hashJoinResourcesForHits joinResources buildWork
  have hbuild : r * (w₁.scan + keyCount * w₁.scalar) ≤ r * (w₂.scan + keyCount * w₂.scalar) :=
    Nat.mul_le_mul_left r (Nat.add_le_add hscan (Nat.mul_le_mul_left keyCount hscal))
  have hprobe : l * (w₁.pair + keyCount * w₁.scalar) + max l r * (residualWork * w₁.scalar) ≤
      l * (w₂.pair + keyCount * w₂.scalar) + max l r * (residualWork * w₂.scalar) :=
    Nat.add_le_add
      (Nat.mul_le_mul_left l (Nat.add_le_add hpair (Nat.mul_le_mul_left keyCount hscal)))
      (Nat.mul_le_mul_left (max l r) (Nat.mul_le_mul_left residualWork hscal))
  have hst : r * (w₁.emitRow + w₁.scalar) ≤ r * (w₂.emitRow + w₂.scalar) :=
    Nat.mul_le_mul_left r (Nat.add_le_add hemit hscal)
  have work := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbuild hst) hprobe)
    (Nat.mul_le_mul_left out hemit)
  exact ⟨work, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         hst, Nat.add_le_add hst work, Nat.le_refl _, Nat.le_refl _⟩

/-- Monotonicity of `indexLookupJoinResources` in `Weights`. -/
theorem indexLookupJoinResources_mono_weights {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (l out keyCount residualWork : Nat) :
    indexLookupJoinResources w₁ sz l out keyCount residualWork ≤
      indexLookupJoinResources w₂ sz l out keyCount residualWork := by
  rcases hw with ⟨_, hscal, _, hpair⟩
  unfold indexLookupJoinResources
  have hprobe : l * (w₁.pair + keyCount * w₁.scalar + residualWork * w₁.scalar) ≤
      l * (w₂.pair + keyCount * w₂.scalar + residualWork * w₂.scalar) :=
    Nat.mul_le_mul_left l (Nat.add_le_add
      (Nat.add_le_add hpair (Nat.mul_le_mul_left keyCount hscal))
      (Nat.mul_le_mul_left residualWork hscal))
  exact ⟨hprobe, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         Nat.le_refl _, Nat.le_refl _, Nat.add_le_add_left hprobe l, Nat.le_refl _, Nat.le_refl _⟩

/-!
## Storage Access & Columnar Cost Constructors (Interface for Owner 13)

Pure `Cost`-layer resource constructors for storage pruning, dictionary-encoded scans,
metadata-only aggregation, and late-materialization fetches. Imports no execution or
storage modules.
-/

/-- Pruned segment/block scan resources: checks zone-map/bloom metadata across `totalSegments`
    and sequentially scans only `liveRows` surviving rows (skipping pruned segments). -/
def prunedSegmentScanResources (w : Weights) (sz : RowSizing)
    (totalSegments liveRows : Nat) (metaWorkPerSegment : Nat := 1) : ResourceVector :=
  let metaWork := totalSegments * metaWorkPerSegment * w.scalar
  let scanWork := liveRows * w.scan
  let b := liveRows * sz.rowBytes
  let io := ceilDiv b (max 1 sz.pageBytes)
  { work := metaWork + scanWork
    seqIO := io
    bytes := b
    peakMemory := if liveRows = 0 then 0 else sz.pageBytes
    latency := metaWork + scanWork + io }

/-- Dictionary-encoded columnar scan resources: scans `rows` integer dictionary codes of width
    `codeBytes` (default 4 bytes) instead of full `sz.rowBytes`. -/
def dictEncodedScanResources (w : Weights) (sz : RowSizing)
    (rows : Nat) (codeBytes : Nat := 4) : ResourceVector :=
  let work := rows * w.scan
  let b := rows * codeBytes
  let io := ceilDiv b (max 1 sz.pageBytes)
  { work := work
    seqIO := io
    bytes := b
    peakMemory := if rows = 0 then 0 else sz.pageBytes
    latency := work + io }

/-- Metadata-only aggregation resources (`COUNT(*)`, `MIN`, `MAX` answered from `segments`
    zone-map headers with zero data-page I/O). -/
def metadataOnlyAggResources (w : Weights) (sz : RowSizing) (segments : Nat) : ResourceVector :=
  let work := segments * w.scalar
  let b := segments * sz.hashEntryBytes
  { work := work
    bytes := b
    peakMemory := if segments = 0 then 0 else sz.hashEntryBytes
    latency := work }

/-- Late-materialization columnar fetch: scans narrow filter column (`filterColBytes`) over
    `inputRows` and fetches wide payload (`payloadBytes`) only for `matchedRows`. -/
def lateMatFetchResources (w : Weights) (sz : RowSizing)
    (inputRows matchedRows filterColBytes payloadBytes : Nat) : ResourceVector :=
  let filterBytes := inputRows * filterColBytes
  let filterIO := ceilDiv filterBytes (max 1 sz.pageBytes)
  let fetchBytes := matchedRows * payloadBytes
  let work := inputRows * w.scalar + matchedRows * w.scan
  { work := work
    seqIO := filterIO
    randIO := matchedRows
    bytes := filterBytes + fetchBytes
    peakMemory := if inputRows = 0 && matchedRows = 0 then 0 else sz.pageBytes
    latency := work + filterIO + matchedRows }

/-- Monotonicity of `prunedSegmentScanResources` in `liveRows` (fewer surviving rows never cost more). -/
theorem prunedSegmentScan_mono_liveRows (w : Weights) (sz : RowSizing)
    (totalSegments metaWorkPerSegment : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    prunedSegmentScanResources w sz totalSegments r₁ metaWorkPerSegment ≤
      prunedSegmentScanResources w sz totalSegments r₂ metaWorkPerSegment := by
  unfold prunedSegmentScanResources
  have hwork : r₁ * w.scan ≤ r₂ * w.scan := Nat.mul_le_mul_right _ h
  have hb : r₁ * sz.rowBytes ≤ r₂ * sz.rowBytes := Nat.mul_le_mul_right _ h
  have hio : ceilDiv (r₁ * sz.rowBytes) (max 1 sz.pageBytes) ≤
      ceilDiv (r₂ * sz.rowBytes) (max 1 sz.pageBytes) := ceilDiv_mono_left hb
  refine ⟨Nat.add_le_add_left hwork _, hio, Nat.le_refl _, hb, ?_,
          Nat.le_refl _, Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _⟩
  · dsimp only
    by_cases hr1 : r₁ = 0
    · simp [hr1]
    · have hr2 : r₂ ≠ 0 := by omega
      simp [hr1, hr2]
  · dsimp only; omega

/-- Monotonicity of `prunedSegmentScanResources` in `Weights`. -/
theorem prunedSegmentScan_mono_weights {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (totalSegments liveRows metaWorkPerSegment : Nat) :
    prunedSegmentScanResources w₁ sz totalSegments liveRows metaWorkPerSegment ≤
      prunedSegmentScanResources w₂ sz totalSegments liveRows metaWorkPerSegment := by
  rcases hw with ⟨hscan, hscal, _, _⟩
  unfold prunedSegmentScanResources
  have hm := Nat.mul_le_mul_left (totalSegments * metaWorkPerSegment) hscal
  have hs := Nat.mul_le_mul_left liveRows hscan
  exact ⟨Nat.add_le_add hm hs, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         Nat.le_refl _, Nat.le_refl _,
         Nat.add_le_add_right (Nat.add_le_add hm hs) _, Nat.le_refl _, Nat.le_refl _⟩

/-- Dictionary-encoded scan componentwise dominates full-width sequential scan whenever
    `codeBytes ≤ sz.rowBytes`. -/
theorem dictEncodedScan_le_seqScan (w : Weights) (sz : RowSizing) (rows codeBytes : Nat)
    (hc : codeBytes ≤ sz.rowBytes) :
    dictEncodedScanResources w sz rows codeBytes ≤ seqScanResources w sz rows := by
  unfold dictEncodedScanResources seqScanResources
  have hb : rows * codeBytes ≤ rows * sz.rowBytes := Nat.mul_le_mul_left rows hc
  have hio : ceilDiv (rows * codeBytes) (max 1 sz.pageBytes) ≤
      ceilDiv (rows * sz.rowBytes) (max 1 sz.pageBytes) := ceilDiv_mono_left hb
  exact ⟨Nat.le_refl _, hio, Nat.le_refl _, hb, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         Nat.add_le_add_left hio _, Nat.le_refl _, Nat.le_refl _⟩

end SummonDB.Cost
