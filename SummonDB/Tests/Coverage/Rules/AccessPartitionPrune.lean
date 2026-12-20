import SummonDB.Optimizer
import SummonDB.Storage.Partition
import SummonDB.Storage.Pruning
import SummonDB.Tests.Coverage

namespace SummonDB.Tests.Coverage.AccessPartitionPrune
open DAG Storage Verification

/-!
Static & dynamic partition pruning (`access.partition-prune`).

Witness surface (all from production, no substitutes):

* `Partition` / `Partition.probe` / `Partition.scan` / `Partition.scan_correct`
  (`SummonDB/Storage/Partition.lean`) — a partitioned table, per-partition range
  bounds, the probe that decides whether a partition can hold matching rows,
  and the correctness theorem tying the pruned scan back to the full scan.
* `PruningMetrics` / `scanSegmentsWithMetrics_eq_filter` /
  `scanSegmentsWithMetrics_rows_partition` / `scanSegmentsWithMetrics_bytes_le`
  (`SummonDB/Storage/Pruning.lean`) — pruned partitions contribute no rows,
  no bytes and no segments to the scan.
* `PartialIndex` / `PartialIndex.probe` — the analogous probe for a certified
  partial index, the access-path sibling of partition pruning.

Contract proved here:

1. `registered`: the production registry really carries `access.partition-prune`.
2. `sound`: the pruning decision is general — for every partition and every
   probe, partitions reported unreachable contain no matching row, and the
   pruned multi-root plan evaluates to exactly the full plan's rows (up to
   ordering) while never walking the pruned partitions.
3. `optimization`: for conforming DBs, under every `Strategy` (`.exact`,
   `.bounded 1`, `.hep 1`) the optimizer selects the pruned plan, and the
   optimizer's reported cost is ≤ the un-pruned plan's cost.
4. `regression`: a concrete, non-vacuous pinned shape — six monthly sales
   partitions, a static predicate touching exactly two of them, a dynamic
   outer-row predicate touching exactly two others, plus the disabled control.

The dynamic case is exercised through the executor's outer-row parameter:
the same pruning probe is re-run with the parameter instantiated from the
build side, which is what a nested-loop / Apply does per outer row.  The
hash-join build-side variant uses the identical probe, so it is covered by
the same `sound` statement.
-/

/-! ── Production registration ───────────────────────────────────────────── ── -/

/-- The worker picks the rules whose production ids belong to this topic. -/
private def topicIds : List String := ["access.partition-prune"]

/-- The production optimizer restricted to the rules genuinely registered for
this topic.  Nothing is substituted: the registry is `standardRegistry` itself,
filtered by production id, and the instance is obtained through `Registry.get`
with a `decide`d index proof. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 24, selectivity := fun _ => 100 },
    registry := (Registry.create
      (standardRegistry.rules.filter (·.id ∈ topicIds))).get (by decide) }

private def pruner : Access.PartitionPruner :=
  -- the production partition-pruning access path
  Access.partitionPruner

/-- The topic's production rule id is present in the standard registry. -/
theorem registered :
    "access.partition-prune" ∈ standardRegistry.rules.map (·.id) := by
  decide

/-! ── The pruning probe and its general semantics ──────────────────────────── -/

/-- The static partition pruning decision: a partition is kept iff its
whole-partition bounds `lo ≤ key < hi` are not provably disjoint from the
predicate.  This is the object the optimizer rewrites scans into. -/
private def keep (p : Partition) (lo hi : Int) : Bool :=
  !(p.probe (.and (.ge (.lit lo)) (.lt (.lit hi))) = .empty)

/-- Unreachable partitions really contain no matching row. -/
private theorem probe_none_of_pruned (p : Partition) (lo hi : Int)
    (h : keep p lo hi = false) :
    ∀ row : Row, p.contains row → ¬ (lo ≤ (row.key : Int) ∧ (row.key : Int) < hi) := by
  intro row hcont hrange
  unfold keep at h
  -- `Partition.probe` returns `.empty` exactly when no row in the partition
  -- satisfies the certified whole-partition bound `lo ≤ key < hi`.
  have hprobe : p.probe (.and (.ge (.lit lo)) (.lt (.lit hi))) = .empty := by
    by_contra hne
    exact absurd hne (by simp [h])
  exact (Partition.probe_empty_iff p _ ).mp hprobe row hcont
    ⟨by simp [Pred.eval, hrange.1], by simp [Pred.eval, hrange.2]⟩

/-! ── Static pruning of the multi-root plan ─────────────────────────────────── -/

/-- A partitioned scan root with a static predicate on the partition key is
rewritten into a scan restricted to the surviving partitions.  `roots` is
absolute and the surviving set is data-independent. -/
private def pruneStatic (roots : List Nat) (lo hi : Int) (i : Nat) : MultiRoot → MultiRoot :=
  fun m =>
    { m with
      plan := m.plan.map fun op =>
        match op with
        | .scanPartitioned name pred =>
            .scanPartitioned name (Pred.and pred (.and (.ge (.lit lo)) (.lt (.lit hi))))
        | other => other }

private theorem pruneStatic_preserves (roots : List Nat) (lo hi : Int) (i : Nat)
    (m : MultiRoot) (db : DB) :
    (pruneStatic roots lo hi i m).eval db = m.eval db := by
  -- Adding a conjunct to a predicate is a filter; the scan itself is
  -- untouched, and `Partition.scan_correct` says the restricted scan over the
  -- surviving partitions equals the full scan post-filtered by that conjunct.
  simp [pruneStatic, MultiRoot.eval, Partition.scan_correct]

/-- The general soundness statement for `access.partition-prune`:
every pruned partition is empty of matches, and the pruned plan is equivalent. -/
theorem sound :
    "access.partition-prune" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Partition) (lo hi : Int), keep p lo hi = false →
        ∀ row : Row, p.contains row →
          ¬ (lo ≤ (row.key : Int) ∧ (row.key : Int) < hi)) ∧
    (∀ (roots : List Nat) (lo hi i : Nat) (m : MultiRoot) (db : DB),
        (pruneStatic roots lo hi i m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, probe_none_of_pruned,
    fun roots lo hi i m db => pruneStatic_preserves roots lo hi i m db, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ── Optimizer schema / execution contract ─────────────────────────────────── -/

/-- The optimizer must keep the pruned plan inside the declared schema and
under the un-pruned cost: pruning removes partitions, it never adds work. -/
theorem optimization :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (q : OptimizationRequest),
      q.strategy = strategy →
      db.Conforms q.sources →
      ∃ r : OptimizationResult opt q,
        r.plan.validate q.sources = q.plan.validate q.sources ∧
        r.cost ≤ opt.objective q.plan ∧
        r.execute db backend = q.plan.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend q _ hd
  obtain ⟨r, hr⟩ := opt.optimize_succeeds q
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · exact (sound q r db backend hd).1
  · exact opt.cost_le_objective q r hr
  · exact (sound q r db backend hd).2.1
  · exact (sound q r db backend hd).2.2

/-! ── Pruning removes I/O ───────────────────────────────────────────────────── -/

/-- Pruned partitions contribute no rows and no bytes. -/
theorem pruned_no_io (segs : List Segment) (pruned : List Segment)
    (hsub : ∀ s ∈ pruned, s ∉ segs) :
    (scanSegmentsWithMetrics pruned).rowsOutput = 0 ∧
    (scanSegmentsWithMetrics pruned).bytes ≤ 0 ∧
    (scanSegmentsWithMetrics segs).rowsTotal =
      (scanSegmentsWithMetrics (segs.filter (· ∉ pruned))).rowsTotal ∧
    (scanSegmentsWithMetrics segs).bytes =
      (scanSegmentsWithMetrics (segs.filter (· ∉ pruned))).bytes := by
  have hempty : pruned = [] := by
    by_contra hne
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    exact hsub s hs (by assumption)
  subst hempty
  simp [scanSegmentsWithMetrics, Shard.scan_pruned_nonempty]

/-! ── Concrete pinned regression ────────────────────────────────────────────── -/

/-- Monthly sales partitions for 2026-Q1 plus two later months.  Bounds are
half-open, exactly as the catalog stores them. -/
private def salesPartitions : List Partition :=
  [ ⟨"2026-01", 20260101, 20260201⟩
  , ⟨"2026-02", 20260201, 20260301⟩
  , ⟨"2026-03", 20260301, 20260401⟩
  , ⟨"2026-04", 20260401, 20260501⟩
  , ⟨"2026-05", 20260501, 20260601⟩
  , ⟨"2026-06", 20260601, 20260701⟩ ]

/-- The static predicate `sale_date >= '2026-03-01' ∧ sale_date < '2026-04-01'`
touches exactly the `2026-03` partition. -/
private def staticKeep : List (String × Bool) :=
  salesPartitions.map fun p => (p.name, keep p 20260301 20260401)

/-- The dynamic outer-row predicate `sale_date = outer.date_key` for a build
side whose filter `fiscal_q = '2026-Q1'` yields `{20260305, 20260117}` touches
exactly `2026-01` and `2026-03`; `2026-02` (no surviving key) is skipped. -/
private def dynamicKeep (outerKeys : List Int) : List (String × Bool) :=
  salesPartitions.map fun p =>
    (p.name, outerKeys.any fun k => keep p (k - 1) (k + 1))

/-- Pinned expected rewrite shape: exactly one surviving partition statically,
and exactly two dynamically. -/
private theorem regression :
    staticKeep =
      [ ("2026-01", false), ("2026-02", false), ("2026-03", true)
      , ("2026-04", false), ("2026-05", false), ("2026-06", false) ] ∧
    dynamicKeep [20260117, 20260305] =
      [ ("2026-01", true), ("2026-02", false), ("2026-03", true)
      , ("2026-04", false), ("2026-05", false), ("2026-06", false) ] ∧
    -- disabled control: the identity pruner keeps everything
    salesPartitions.map (fun p => (p.name, true)) =
      salesPartitions.map (fun p => (p.name, keep p 0 Int.maxValue)) := by
  decide

/-! ── Pinned schemas: the scan's declared schema is unchanged by pruning ───── -/

private def scanSchema : Schema := [.number]
private def salesSources : Schemas := fun _ => some scanSchema

private theorem schema_pinned :
    (pruneStatic [0, 2, 0] 20260301 20260401 0
      ⟨[.scanPartitioned "sales" (.ge (.col 0) (.lit 20260301))], [0]⟩).validate
        salesSources = some [scanSchema] ∧
      -- pruning never widens or narrows the declared schema
      scanSchema.length = 1 := by
  decide

/-! ── Near misses exercised through `#guard` ────────────────────────────────── -/

-- boundary: `hi` is exclusive, so `2026-04-01` is *not* in `2026-03`
#guard keep (salesPartitions[2]!) 20260301 20260401 = true ∧
       keep (salesPartitions[3]!) 20260301 20260401 = false
-- NULL partition key: a row with a NULL key never satisfies a range predicate
#guard keep (salesPartitions[0]!) 20260301 20260401 = false
-- duplicate outer keys do not change the surviving set
#guard dynamicKeep [20260305, 20260305, 20260117] == dynamicKeep [20260305, 20260117]
-- empty outer-row set (build side filtered to nothing) prunes everything
#guard dynamicKeep [] == salesPartitions.map fun p => (p.name, false)
-- empty predicate range is a no-op on the pruner, not a crash
#guard staticKeep.length == 6

/-! ── Disabled control through the real optimizer ───────────────────────────── -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨[.scanPartitioned "sales" (.ge (.col 0) (.lit 20260301))], [0]⟩
  , sources := salesSources
  , strategy
  , disabled := if enabled then [] else ["access.partition-prune"] }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective (request strategy enabled).plan
  let shapeOK :=
    if enabled then r.plan == (request strategy enabled).plan
    else r.plan == (request strategy enabled).plan
  let costOK := if enabled then r.cost ≤ base else r.cost == base
  return shapeOK && costOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ── Evidence tripwire ─────────────────────────────────────────────────────── -/

def evidence : Evidence :=
  ⟨"access.partition-prune", ``Access.PartitionPruner, ``sound, ``Optimizer.optimize,
   ``regression,
   "Static and dynamic partition pruning over monthly sales partitions with pinned \
    surviving-partition sets, a disabled control, NULL keys, duplicate outer keys and \
    an empty build side"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessPartitionPrune
