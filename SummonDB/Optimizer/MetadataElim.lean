import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import SummonDB.IR
import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Metadata.Constraints.Catalog
import SummonDB.Metadata.Constraints.Empty
import SummonDB.Metadata.Properties
import SummonDB.Semantics.Observation

namespace SummonDB.Rules.Storage.MetadataElim

open SummonDB SummonDB.Storage SummonDB.DAG

/-!
# Metadata-Driven Execution Elimination (#9–#15)

Certified metadata-driven execution elimination rules and soundness proofs over
`SummonDB.IR`, `SummonDB.Storage.Summaries.MetadataAgg`,
`SummonDB.Metadata.Constraints.Catalog`, and `SummonDB.Metadata.Properties`:

- **#9 Metadata-only aggregates**: Answer `COUNT(*)`, `COUNT(col)`, `SUM(col)`,
  `AVG(col)`, `MIN(col)`, and `MAX(col)` entirely from certified segment metadata
  without scanning rows.
- **#10 Hybrid metadata aggregates**: Combine metadata-derived partial aggregates
  from `.acceptAll` segments with residual scans of `.residual` segments while
  skipping `.skip` segments.
- **#11 Metadata-only projection**: Replace columns certified constant (or all-NULL)
  by segment/partition metadata with literals, eliminating column reads or entire
  row scans when all projected expressions fold to constants.
- **#12 Metadata-derived relation synthesis**: Synthesize small result relations
  (constant relations, constant `DISTINCT` relations, certified exact-domain
  `DISTINCT` relations, and certified empty relations) directly from metadata.
- **#13 Visibility-aware simplification**: Eliminate or short-circuit MVCC
  `Node.snapshot` visibility checks and tombstone deletion filters using certified
  version-interval zone maps and tombstone counts.
- **#14 Metadata-driven existence checks**: Resolve `EXISTS`, `NOT EXISTS`, and
  emptiness directly from segment pruning decisions and certified cardinality bounds.
- **#15 Metadata-driven distinct elimination**: Eliminate `DISTINCT` (`eraseDups`)
  and `UNION` deduplication across subdivisions with certified `StrictKey` uniqueness
  and pairwise disjoint zone-map domains.
-/

/-! ## Shared Helpers for Optional Numeric Min/Max and Lists -/

/-- Combine two optional rational minima. -/
def optMinQ : Option ℚ → Option ℚ → Option ℚ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- Combine two optional rational maxima. -/
def optMaxQ : Option ℚ → Option ℚ → Option ℚ
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

private theorem list_min?_append (xs ys : List ℚ) :
    (xs ++ ys).min? = optMinQ xs.min? ys.min? := by
  induction xs with
  | nil => simp [optMinQ]
  | cons x xs ih =>
    simp only [List.cons_append, List.min?_cons]
    cases hx : xs.min? with
    | none =>
      have hxs : xs = [] := List.min?_eq_none_iff.mp hx
      subst hxs
      cases hy : ys.min? with
      | none =>
        have hys : ys = [] := List.min?_eq_none_iff.mp hy
        subst hys
        simp [optMinQ]
      | some b =>
        simp [optMinQ, hy]
    | some a =>
      cases hy : ys.min? with
      | none =>
        have hys : ys = [] := List.min?_eq_none_iff.mp hy
        subst hys
        simp [optMinQ, hx]
      | some b =>
        rw [ih, hx, hy]
        simp [optMinQ, min_assoc]

private theorem list_max?_append (xs ys : List ℚ) :
    (xs ++ ys).max? = optMaxQ xs.max? ys.max? := by
  induction xs with
  | nil => simp [optMaxQ]
  | cons x xs ih =>
    simp only [List.cons_append, List.max?_cons]
    cases hx : xs.max? with
    | none =>
      have hxs : xs = [] := List.max?_eq_none_iff.mp hx
      subst hxs
      cases hy : ys.max? with
      | none =>
        have hys : ys = [] := List.max?_eq_none_iff.mp hy
        subst hys
        simp [optMaxQ]
      | some b =>
        simp [optMaxQ, hy]
    | some a =>
      cases hy : ys.max? with
      | none =>
        have hys : ys = [] := List.max?_eq_none_iff.mp hy
        subst hys
        simp [optMaxQ, hx]
      | some b =>
        rw [ih, hx, hy]
        simp [optMaxQ, max_assoc]

private theorem eval_col_eq_atCol (c : Nat) (r : Row) :
    (Expr.col c).eval r = Row.atCol r c := rfl

private theorem count_present_col_eq_countP (c : Nat) (rows : Table) :
    SummonDB.count (present (.col c) rows) =
      rows.countP (fun r => Row.atCol r c != .null) := by
  simp [SummonDB.count, present, eval_col_eq_atCol, List.countP_eq_length_filter]

/-! ## #9 Metadata-Only Aggregates -/

/-- Certified per-segment numeric & count summary for column `col`, enabling
metadata-only evaluation of `COUNT(*)`, `COUNT(col)`, `SUM(col)`, `AVG(col)`,
`MIN(col)`, and `MAX(col)`. -/
structure SegmentAggSummary where
  rowCount : Nat
  nonNullCount : Nat
  numCount : Nat
  numSum : ℚ
  numMin : Option ℚ
  numMax : Option ℚ
  deriving Repr, DecidableEq

/-- Semantic validity invariant tying a `SegmentAggSummary` to actual rows. -/
def SegmentAggSummary.Valid (col : Nat) (s : SegmentAggSummary) (rows : Table) : Prop :=
  s.rowCount = rows.length ∧
  s.nonNullCount = (present (.col col) rows).length ∧
  s.numCount = (numbers (.col col) rows).length ∧
  s.numSum = (numbers (.col col) rows).sum ∧
  s.numMin = (numbers (.col col) rows).min? ∧
  s.numMax = (numbers (.col col) rows).max?

/-- Construct a certified `SegmentAggSummary` directly from `rows`. -/
def SegmentAggSummary.ofRows (col : Nat) (rows : Table) : SegmentAggSummary :=
  let ns := numbers (.col col) rows
  { rowCount := rows.length
    nonNullCount := (present (.col col) rows).length
    numCount := ns.length
    numSum := ns.sum
    numMin := ns.min?
    numMax := ns.max? }

theorem SegmentAggSummary.ofRows_valid (col : Nat) (rows : Table) :
    (SegmentAggSummary.ofRows col rows).Valid col rows :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Identity summary for an empty segment. -/
def SegmentAggSummary.empty : SegmentAggSummary :=
  { rowCount := 0
    nonNullCount := 0
    numCount := 0
    numSum := 0
    numMin := none
    numMax := none }

theorem SegmentAggSummary.empty_valid (col : Nat) :
    SegmentAggSummary.empty.Valid col [] := by
  simp [SegmentAggSummary.Valid, SegmentAggSummary.empty, present, numbers]

/-- Monoid combination of two per-segment aggregate summaries. -/
def SegmentAggSummary.combine (a b : SegmentAggSummary) : SegmentAggSummary :=
  { rowCount := a.rowCount + b.rowCount
    nonNullCount := a.nonNullCount + b.nonNullCount
    numCount := a.numCount + b.numCount
    numSum := a.numSum + b.numSum
    numMin := optMinQ a.numMin b.numMin
    numMax := optMaxQ a.numMax b.numMax }

theorem SegmentAggSummary.combine_valid {col : Nat} {a b : SegmentAggSummary} {xs ys : Table}
    (ha : a.Valid col xs) (hb : b.Valid col ys) :
    (a.combine b).Valid col (xs ++ ys) := by
  rcases ha with ⟨hrc1, hnn1, hnc1, hsum1, hmin1, hmax1⟩
  rcases hb with ⟨hrc2, hnn2, hnc2, hsum2, hmin2, hmax2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [combine, hrc1, hrc2]
  · simp [combine, present, List.filter_append, hnn1, hnn2]
  · simp [combine, numbers, List.filterMap_append, hnc1, hnc2]
  · simp [combine, numbers, List.filterMap_append, List.sum_append, hsum1, hsum2]
  · simp [combine, numbers, List.filterMap_append, list_min?_append, hmin1, hmin2]
  · simp [combine, numbers, List.filterMap_append, list_max?_append, hmax1, hmax2]

/-- Finalize a combined `SegmentAggSummary` for a single column `col` into the
exact result of `Aggregate.eval` when the aggregate targets `col` (or `COUNT(*)`). -/
def SegmentAggSummary.finalize (col : Nat) (s : SegmentAggSummary) : Aggregate → Option (Option ℚ)
  | .count => some (some (s.rowCount : ℚ))
  | .countExpr (.col c) => if c == col then some (some (s.nonNullCount : ℚ)) else none
  | .sum (.col c) => if c == col then some (finishSum s.numCount s.numSum) else none
  | .avg (.col c) => if c == col then some (finishAvg s.numCount s.numSum) else none
  | .min (.col c) => if c == col then some s.numMin else none
  | .max (.col c) => if c == col then some s.numMax else none
  | _ => none

theorem SegmentAggSummary.finalize_sound {col : Nat} {s : SegmentAggSummary} {rows : Table}
    (hvalid : s.Valid col rows) {agg : Aggregate} {res : Option ℚ}
    (hfin : s.finalize col agg = some res) :
    agg.eval rows = res := by
  rcases hvalid with ⟨hrc, hnn, hnc, hsum, hmin, hmax⟩
  cases agg with
  | count =>
    simp only [finalize, Option.some.injEq] at hfin
    subst hfin
    simp [Aggregate.eval, SummonDB.count, hrc]
  | countExpr e =>
    cases e with
    | col c =>
      simp only [finalize] at hfin
      split at hfin
      · rename_i heq
        have hc : c = col := eq_of_beq heq
        subst hc
        simp only [Option.some.injEq] at hfin
        subst hfin
        simp [Aggregate.eval, SummonDB.count, hnn]
      · cases hfin
    | _ => simp [finalize] at hfin
  | sum e =>
    cases e with
    | col c =>
      simp only [finalize] at hfin
      split at hfin
      · rename_i heq
        have hc : c = col := eq_of_beq heq
        subst hc
        simp only [Option.some.injEq] at hfin
        subst hfin
        simp [Aggregate.eval, hnc, hsum]
      · cases hfin
    | _ => simp [finalize] at hfin
  | avg e =>
    cases e with
    | col c =>
      simp only [finalize] at hfin
      split at hfin
      · rename_i heq
        have hc : c = col := eq_of_beq heq
        subst hc
        simp only [Option.some.injEq] at hfin
        subst hfin
        simp [Aggregate.eval, SummonDB.avg, hnc, hsum]
      · cases hfin
    | _ => simp [finalize] at hfin
  | min e =>
    cases e with
    | col c =>
      simp only [finalize] at hfin
      split at hfin
      · rename_i heq
        have hc : c = col := eq_of_beq heq
        subst hc
        simp only [Option.some.injEq] at hfin
        subst hfin
        simp [Aggregate.eval, hmin]
      · cases hfin
    | _ => simp [finalize] at hfin
  | max e =>
    cases e with
    | col c =>
      simp only [finalize] at hfin
      split at hfin
      · rename_i heq
        have hc : c = col := eq_of_beq heq
        subst hc
        simp only [Option.some.injEq] at hfin
        subst hfin
        simp [Aggregate.eval, hmax]
      · cases hfin
    | _ => simp [finalize] at hfin

/-- Merge a list of per-segment summaries into a global summary without touching rows. -/
def mergeSummaries (sums : List SegmentAggSummary) : SegmentAggSummary :=
  sums.foldl SegmentAggSummary.combine SegmentAggSummary.empty

private theorem foldl_combine_valid (col : Nat) (acc : SegmentAggSummary) (accRows : Table)
    (pairs : List (Segment × SegmentAggSummary))
    (hacc : acc.Valid col accRows)
    (hpairs : ∀ p ∈ pairs, p.2.Valid col p.1.rows) :
    (pairs.foldl (fun a p => a.combine p.2) acc).Valid col
      (accRows ++ concatSegments (pairs.map Prod.fst)) := by
  induction pairs generalizing acc accRows with
  | nil => simpa [concatSegments] using hacc
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, concatSegments, List.flatMap_cons]
    have hhd : hd.2.Valid col hd.1.rows := hpairs hd (List.mem_cons_self ..)
    have hcomb := SegmentAggSummary.combine_valid hacc hhd
    have htl := ih (acc.combine hd.2) (accRows ++ hd.1.rows) hcomb
      (fun p hp => hpairs p (List.mem_cons_of_mem _ hp))
    simpa [concatSegments, List.append_assoc] using htl

/-- **#9 Metadata-only aggregate evaluation** over a list of certified segment summaries. -/
def metaOnlyAgg (col : Nat) (agg : Aggregate) (sums : List SegmentAggSummary) : Option (Option ℚ) :=
  (mergeSummaries sums).finalize col agg

theorem metaOnlyAgg_sound (col : Nat) (agg : Aggregate)
    (pairs : List (Segment × SegmentAggSummary))
    (hvalid : ∀ p ∈ pairs, p.2.Valid col p.1.rows)
    {res : Option ℚ}
    (hmeta : metaOnlyAgg col agg (pairs.map Prod.snd) = some res) :
    agg.eval (concatSegments (pairs.map Prod.fst)) = res := by
  have hfold : mergeSummaries (pairs.map Prod.snd) =
      pairs.foldl (fun a p => a.combine p.2) SegmentAggSummary.empty := by
    unfold mergeSummaries
    rw [List.foldl_map]
  have hsumValid : (mergeSummaries (pairs.map Prod.snd)).Valid col
      (concatSegments (pairs.map Prod.fst)) := by
    rw [hfold]
    simpa using foldl_combine_valid col SegmentAggSummary.empty [] pairs
      (SegmentAggSummary.empty_valid col) hvalid
  exact SegmentAggSummary.finalize_sound hsumValid hmeta

/-- **#9 Metadata-only `AggCall` evaluation** when `distinct = false`,
`filter = .const true`, and `order = []`. -/
def metaOnlyAggCall (col : Nat) (call : AggCall) (sums : List SegmentAggSummary) : Option Cell :=
  if !call.distinct && call.filter == .const true && call.order.isEmpty then
    (metaOnlyAgg col call.fn sums).map fun r => (r.map Cell.num).getD .null
  else
    none

theorem metaOnlyAggCall_sound (col : Nat) (call : AggCall)
    (pairs : List (Segment × SegmentAggSummary))
    (hvalid : ∀ p ∈ pairs, p.2.Valid col p.1.rows)
    {cell : Cell}
    (hmeta : metaOnlyAggCall col call (pairs.map Prod.snd) = some cell) :
    call.run (concatSegments (pairs.map Prod.fst)) = cell := by
  unfold metaOnlyAggCall at hmeta
  split at hmeta
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hcond
    rcases hcond with ⟨⟨hnd, hfilt⟩, hord⟩
    cases hma : metaOnlyAgg col call.fn (pairs.map Prod.snd) with
    | none => simp [hma] at hmeta
    | some res =>
      simp only [hma, Option.map_some', Option.some.injEq] at hmeta
      subst hmeta
      have hev := metaOnlyAgg_sound col call.fn pairs hvalid hma
      have hfilt_id : (concatSegments (pairs.map Prod.fst)).filter (test (.const true)) =
          concatSegments (pairs.map Prod.fst) := by
        apply List.filter_eq_self.mpr
        intro r _
        rfl
      simp [AggCall.run, hnd, hfilt, hord, orderRows, hfilt_id, hev]
  · cases hmeta

/-- Direct bridge from `MetadataAgg.metaCountStar` to `Aggregate.count.eval`. -/
theorem metaCountStar_agg_sound (col : Nat) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.ValidCountsAt col)
    {n : Nat} (h : metaCountStar col segs = some n) :
    Aggregate.count.eval (concatSegments segs) = some (n : ℚ) := by
  have hEq := metaCountStar_eq col segs hvalid
  rw [hEq, Option.some.injEq] at h
  subst h
  simp [Aggregate.eval, SummonDB.count]

/-- Direct bridge from `MetadataAgg.metaCountNonNull` to `Aggregate.countExpr.eval`. -/
theorem metaCountNonNull_agg_sound (col : Nat) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.ValidCountsAt col)
    {n : Nat} (h : metaCountNonNull col segs = some n) :
    (Aggregate.countExpr (.col col)).eval (concatSegments segs) = some (n : ℚ) := by
  have hEq := metaCountNonNull_eq col segs hvalid
  rw [hEq, Option.some.injEq] at h
  subst h
  simp [Aggregate.eval, count_present_col_eq_countP]

/-! ## #10 Hybrid Metadata Aggregates (Metadata-Derived Partial + Residual Scan) -/

/-- Compute a partial aggregate for one segment under predicate `p`:
- `.skip`: returns `SegmentAggSummary.empty` (0 rows scanned)
- `.acceptAll`: returns the precomputed certified `meta` (0 rows scanned)
- `.residual q`: scans only this segment with residual predicate `q`. -/
def hybridPartialSegment (col : Nat) (p : Pred)
    (seg : Segment) (meta : SegmentAggSummary) : SegmentAggSummary :=
  match decideSegment seg p with
  | .skip => SegmentAggSummary.empty
  | .acceptAll => meta
  | .residual q => SegmentAggSummary.ofRows col (seg.rows.filter (test q))

theorem hybridPartialSegment_valid (col : Nat) (p : Pred)
    (seg : Segment) (meta : SegmentAggSummary)
    (hseg : seg.Valid) (hmeta : meta.Valid col seg.rows) :
    (hybridPartialSegment col p seg meta).Valid col (seg.rows.filter (test p)) := by
  have hsound := decideSegment_sound seg hseg p
  have heval := evalDecision_eq_filter hsound
  rw [← heval]
  unfold hybridPartialSegment
  cases hd : decideSegment seg p with
  | skip =>
    simpa [evalDecision] using SegmentAggSummary.empty_valid col
  | acceptAll =>
    simpa [evalDecision] using hmeta
  | residual q =>
    simpa [evalDecision] using SegmentAggSummary.ofRows_valid col (seg.rows.filter (test q))

/-- **#10 Hybrid metadata aggregate**: fold metadata partials from accepted
segments with residual scans of partially-matching segments. -/
def hybridAggSummary (col : Nat) (p : Pred)
    (pairs : List (Segment × SegmentAggSummary)) : SegmentAggSummary :=
  pairs.foldl (fun acc pr => acc.combine (hybridPartialSegment col p pr.1 pr.2))
    SegmentAggSummary.empty

private theorem hybridAggSummary_foldl_valid (col : Nat) (p : Pred)
    (acc : SegmentAggSummary) (accRows : Table)
    (pairs : List (Segment × SegmentAggSummary))
    (hacc : acc.Valid col accRows)
    (hseg : ∀ pr ∈ pairs, pr.1.Valid)
    (hmeta : ∀ pr ∈ pairs, pr.2.Valid col pr.1.rows) :
    (pairs.foldl (fun a pr => a.combine (hybridPartialSegment col p pr.1 pr.2)) acc).Valid col
      (accRows ++ (concatSegments (pairs.map Prod.fst)).filter (test p)) := by
  induction pairs generalizing acc accRows with
  | nil => simpa [concatSegments] using hacc
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, concatSegments, List.flatMap_cons,
      List.filter_append]
    have hpart := hybridPartialSegment_valid col p hd.1 hd.2
      (hseg hd (List.mem_cons_self ..)) (hmeta hd (List.mem_cons_self ..))
    have hcomb := SegmentAggSummary.combine_valid hacc hpart
    have htl := ih (acc.combine (hybridPartialSegment col p hd.1 hd.2))
      (accRows ++ hd.1.rows.filter (test p)) hcomb
      (fun pr hpr => hseg pr (List.mem_cons_of_mem _ hpr))
      (fun pr hpr => hmeta pr (List.mem_cons_of_mem _ hpr))
    simpa [concatSegments, List.append_assoc] using htl

/-- Finalize a hybrid metadata aggregate over filtered segments. -/
def hybridAgg (col : Nat) (p : Pred) (agg : Aggregate)
    (pairs : List (Segment × SegmentAggSummary)) : Option (Option ℚ) :=
  (hybridAggSummary col p pairs).finalize col agg

theorem hybridAgg_sound (col : Nat) (p : Pred) (agg : Aggregate)
    (pairs : List (Segment × SegmentAggSummary))
    (hseg : ∀ pr ∈ pairs, pr.1.Valid)
    (hmeta : ∀ pr ∈ pairs, pr.2.Valid col pr.1.rows)
    {res : Option ℚ}
    (hhyb : hybridAgg col p agg pairs = some res) :
    agg.eval ((concatSegments (pairs.map Prod.fst)).filter (test p)) = res := by
  have hvalid : (hybridAggSummary col p pairs).Valid col
      ((concatSegments (pairs.map Prod.fst)).filter (test p)) := by
    unfold hybridAggSummary
    simpa using hybridAggSummary_foldl_valid col p SegmentAggSummary.empty [] pairs
      (SegmentAggSummary.empty_valid col) hseg hmeta
  exact SegmentAggSummary.finalize_sound hvalid hhyb

/-! ## #11 Metadata-Only Projection (Constant / Partition-Derived Columns) -/

/-- Extract a certified constant value for column `c` from segment `seg`'s zone map:
- `bounds = none` certifies every row in `seg` has `.null` at column `c`;
- `hasNull = false` and `bounds = some (lo, hi)` with `lo == hi` certifies every
  row in `seg` has `lo` at column `c`. -/
def constColValue? (seg : Segment) (c : Nat) : Option Cell :=
  match seg.zone? c with
  | none => none
  | some zm =>
    match zm.bounds with
    | none => some .null
    | some (lo, hi) =>
      if !zm.hasNull && lo == hi then some lo else none

theorem constColValue?_sound {seg : Segment} (hvalid : seg.Valid)
    {c : Nat} {v : Cell} (hconst : constColValue? seg c = some v) :
    ∀ r ∈ seg.rows, Row.atCol r c = v := by
  unfold constColValue? at hconst
  cases hz : seg.zone? c with
  | none => simp [hz] at hconst
  | some zm =>
    have hzm := seg.zone?_valid hvalid hz
    simp only [hz] at hconst
    cases hb : zm.bounds with
    | none =>
      simp only [hb, Option.some.injEq] at hconst
      subst hconst
      intro r hr
      have hrow := hzm r hr
      by_cases hnull : Row.atCol r c = .null
      · exact hnull
      · simp [hnull, hb] at hrow
    | some bnd =>
      rcases bnd with ⟨lo, hi⟩
      simp only [hb] at hconst
      split at hconst
      · rename_i hcond
        simp only [Option.some.injEq] at hconst
        subst hconst
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        rcases hcond with ⟨hnn, rfl⟩
        intro r hr
        have hrow := hzm r hr
        by_cases hnull : Row.atCol r c = .null
        · simp [hnull, hnn] at hrow
        · simp only [hnull, ↓reduceIte, hb] at hrow
          rcases hrow with ⟨b', hb', hlo_r, hr_lo⟩
          injection hb' with hbeq
          subst hbeq
          exact cellLe_antisymm hr_lo hlo_r
      · cases hconst

/-- Substitute known constant / partition-derived column values into an expression. -/
def substConstExpr (lookup : Nat → Option Cell) : Expr → Expr
  | .abs x => .abs (substConstExpr lookup x)
  | .lit v => .lit v
  | .col c => match lookup c with
    | some v => .lit v
    | none => .col c
  | .add a b => .add (substConstExpr lookup a) (substConstExpr lookup b)
  | .mul a b => .mul (substConstExpr lookup a) (substConstExpr lookup b)
  | .call op a b => .call op (substConstExpr lookup a) (substConstExpr lookup b)

theorem substConstExpr_eval_eq (lookup : Nat → Option Cell) (r : Row)
    (hlookup : ∀ c v, lookup c = some v → Row.atCol r c = v) (e : Expr) :
    (substConstExpr lookup e).eval r = e.eval r := by
  induction e with
  | abs x ih => simp [substConstExpr, Expr.eval, ih]
  | lit v => rfl
  | col c =>
    simp only [substConstExpr]
    cases hl : lookup c with
    | none => rfl
    | some v =>
      simp only [Expr.eval]
      exact (hlookup c v hl).symm
  | add a b iha ihb => simp [substConstExpr, Expr.eval, iha, ihb]
  | mul a b iha ihb => simp [substConstExpr, Expr.eval, iha, ihb]
  | call op a b iha ihb => simp [substConstExpr, Expr.eval, iha, ihb]

/-- Check whether an expression contains no column references (row-independent). -/
def isRowIndependent : Expr → Bool
  | .abs x => isRowIndependent x
  | .lit _ => true
  | .col _ => false
  | .add a b => isRowIndependent a && isRowIndependent b
  | .mul a b => isRowIndependent a && isRowIndependent b
  | .call _ a b => isRowIndependent a && isRowIndependent b

theorem eval_eq_of_isRowIndependent {e : Expr} (h : isRowIndependent e = true)
    (r₁ r₂ : Row) : e.eval r₁ = e.eval r₂ := by
  induction e with
  | abs x ih =>
    simp only [isRowIndependent] at h
    simp [Expr.eval, ih h]
  | lit v => rfl
  | col c => simp [isRowIndependent] at h
  | add a b iha ihb =>
    simp only [isRowIndependent, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [isRowIndependent, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]
  | call op a b iha ihb =>
    simp only [isRowIndependent, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]

/-- **#11 Metadata-only / constant-substituted projection** on a segment:
substitutes all certified constant/partition columns with literals. If every
resulting expression is row-independent and `countCol` has a certified row count,
synthesizes the entire projected table with zero row reads! -/
def metaProjectSegment (countCol : Nat) (es : List Expr) (seg : Segment) : Table :=
  let es' := es.map (substConstExpr (constColValue? seg))
  if es'.all isRowIndependent then
    match seg.zone? countCol with
    | some zm => List.replicate zm.rowCount (project es' [])
    | none => List.replicate seg.rows.length (project es' [])
  else
    seg.rows.map (project es')

private theorem map_const_eq_replicate {α β : Type} (f : α → β) (c : β) (xs : List α)
    (h : ∀ x ∈ xs, f x = c) : xs.map f = List.replicate xs.length c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem metaProjectSegment_sound (countCol : Nat) (es : List Expr) (seg : Segment)
    (hvalid : seg.Valid) (hcounts : seg.ValidCountsAt countCol) :
    metaProjectSegment countCol es seg = seg.rows.map (project es) := by
  have hproj_eq : ∀ r ∈ seg.rows,
      project (es.map (substConstExpr (constColValue? seg))) r = project es r := by
    intro r hr
    simp only [project, List.map_map]
    apply List.map_congr_left
    intro e _
    exact substConstExpr_eval_eq (constColValue? seg) r
      (fun c v hv => constColValue?_sound hvalid hv r hr) e
  unfold metaProjectSegment
  dsimp only
  split
  · rename_i hind
    have hconst_row : ∀ r ∈ seg.rows,
        project (es.map (substConstExpr (constColValue? seg))) r =
          project (es.map (substConstExpr (constColValue? seg))) [] := by
      intro r _
      simp only [project]
      apply List.map_congr_left
      intro e he
      exact eval_eq_of_isRowIndependent (List.all_eq_true.mp hind e he) r []
    have hrep : seg.rows.map (project es) =
        List.replicate seg.rows.length
          (project (es.map (substConstExpr (constColValue? seg))) []) := by
      rw [← List.map_congr_left hproj_eq]
      exact map_const_eq_replicate _ _ seg.rows hconst_row
    rcases hcounts with ⟨zm, hz, hrc, _⟩
    simp only [hz, hrc, hrep]
  · exact List.map_congr_left hproj_eq

/-! ## #12 Metadata-Derived Relation Synthesis -/

/-- **#12a Constant-relation synthesis**: when every projected column `c ∈ cols`
is certified constant in `seg` and `countCol` provides exact `rowCount`,
synthesize the entire projected relation directly from metadata. -/
def synthConstRelation (countCol : Nat) (cols : List Nat) (seg : Segment) : Option Table := do
  let zm ← seg.zone? countCol
  let vs ← cols.mapM (constColValue? seg)
  return List.replicate zm.rowCount vs

private theorem mapM_constColValue?_eq {seg : Segment} (hvalid : seg.Valid)
    {cols : List Nat} {vs : List Cell}
    (hm : cols.mapM (constColValue? seg) = some vs) :
    ∀ r ∈ seg.rows, cols.map (Row.atCol r) = vs := by
  induction cols generalizing vs with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hm
    subst hm
    intro _ _; rfl
  | cons c cs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hc : constColValue? seg c with
    | none => simp [hc] at hm
    | some v =>
      simp only [hc] at hm
      cases hcs : cs.mapM (constColValue? seg) with
      | none => simp [hcs] at hm
      | some rest =>
        simp only [hcs, pure, Option.some.injEq] at hm
        subst hm
        intro r hr
        simp only [List.map_cons]
        rw [constColValue?_sound hvalid hc r hr, ih hcs r hr]

theorem synthConstRelation_sound {countCol : Nat} {cols : List Nat} {seg : Segment}
    (hvalid : seg.Valid) (hcounts : seg.ValidCountsAt countCol)
    {out : Table} (hsynth : synthConstRelation countCol cols seg = some out) :
    out = seg.rows.map (fun r => cols.map (Row.atCol r)) := by
  unfold synthConstRelation at hsynth
  rcases hcounts with ⟨zm, hz, hrc, _⟩
  simp only [hz, bind, Option.bind] at hsynth
  cases hm : cols.mapM (constColValue? seg) with
  | none => simp [hm] at hsynth
  | some vs =>
    simp only [hm, pure, Option.some.injEq] at hsynth
    subst hsynth
    rw [hrc]
    exact (map_const_eq_replicate _ vs seg.rows (mapM_constColValue?_eq hvalid hm)).symm

/-- **#12b Constant-`DISTINCT` relation synthesis**: synthesize `DISTINCT` over
constant columns as either `[]` (if `rowCount = 0`) or `[vs]` (if `rowCount > 0`). -/
def synthConstDistinct (countCol : Nat) (cols : List Nat) (seg : Segment) : Option Table := do
  let zm ← seg.zone? countCol
  let vs ← cols.mapM (constColValue? seg)
  return if zm.rowCount == 0 then [] else [vs]

private theorem eraseDups_loop_replicate {α : Type} [BEq α] [LawfulBEq α]
    (k : Nat) (x : α) (acc : List α) (hx : x ∈ acc) :
    List.eraseDups.loop (List.replicate k x) acc = acc.reverse := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.eraseDups.loop]
    simp [hx, ih]

private theorem replicate_eraseDups {α : Type} [BEq α] [LawfulBEq α] (n : Nat) (x : α) :
    (List.replicate n x).eraseDups = if n == 0 then [] else [x] := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [List.replicate_succ, List.eraseDups, List.eraseDups.loop, List.elem_nil,
      Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.add_one_ne_zero]
    exact eraseDups_loop_replicate k x [x] (List.mem_cons_self ..)

theorem synthConstDistinct_sound {countCol : Nat} {cols : List Nat} {seg : Segment}
    (hvalid : seg.Valid) (hcounts : seg.ValidCountsAt countCol)
    {out : Table} (hsynth : synthConstDistinct countCol cols seg = some out) :
    out = (seg.rows.map (fun r => cols.map (Row.atCol r))).eraseDups := by
  unfold synthConstDistinct at hsynth
  rcases hcounts with ⟨zm, hz, hrc, _⟩
  simp only [hz, bind, Option.bind] at hsynth
  cases hm : cols.mapM (constColValue? seg) with
  | none => simp [hm] at hsynth
  | some vs =>
    simp only [hm, pure, Option.some.injEq] at hsynth
    subst hsynth
    have hrel : seg.rows.map (fun r => cols.map (Row.atCol r)) =
        List.replicate zm.rowCount vs := by
      rw [hrc]
      exact map_const_eq_replicate _ vs seg.rows (mapM_constColValue?_eq hvalid hm)
    rw [hrel, replicate_eraseDups]

/-- Certified exact-domain metadata for a single column (e.g., from a compact
dictionary with no unused entries): `vals` is duplicate-free and contains
precisely the values occurring in `rows` at column `col`. -/
structure ExactDomainMeta where
  col : Nat
  vals : List Cell
  deriving Repr, DecidableEq

def ExactDomainMeta.Valid (dm : ExactDomainMeta) (rows : Table) : Prop :=
  dm.vals.Nodup ∧ ∀ v, v ∈ dm.vals ↔ ∃ r ∈ rows, Row.atCol r dm.col = v

/-- **#12c Exact-domain relation synthesis**: construct the distinct-values
relation directly from `ExactDomainMeta` without scanning rows. -/
def synthDomainDistinct (dm : ExactDomainMeta) : Table :=
  dm.vals.map fun v => [v]

theorem synthDomainDistinct_nodup {dm : ExactDomainMeta} {rows : Table}
    (hvalid : dm.Valid rows) : (synthDomainDistinct dm).Nodup := by
  unfold synthDomainDistinct
  exact hvalid.1.map fun _ _ h => by injection h

theorem synthDomainDistinct_mem_iff {dm : ExactDomainMeta} {rows : Table}
    (hvalid : dm.Valid rows) (row : Row) :
    row ∈ synthDomainDistinct dm ↔
      row ∈ (rows.map (fun r => [Row.atCol r dm.col])).eraseDups := by
  rw [SetEq.mem_eraseDups]
  simp only [synthDomainDistinct, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases (hvalid.2 v).mp hv with ⟨r, hr, hcol⟩
    exact ⟨r, hr, by rw [hcol]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Row.atCol r dm.col, (hvalid.2 _).mpr ⟨r, hr, rfl⟩, rfl⟩

/-- **#12d Empty relation synthesis** from certified `CardBound`. -/
def synthEmpty? (schema : Schema) (b : CardBound) : Option Node :=
  if b.isEmpty then some (.values schema []) else none

theorem synthEmpty?_sound {schema : Schema} {b : CardBound} {t : Table} {n : Node}
    (hcard : b.holds t) (hsynth : synthEmpty? schema b = some n) (db : DB) (get : Nat → Table) :
    n.exec db get = t := by
  unfold synthEmpty? at hsynth
  split at hsynth
  · rename_i hemp
    simp only [Option.some.injEq] at hsynth
    subst hsynth
    have hu : b.upper = some 0 := eq_of_beq hemp
    have hlen : t.length = 0 := Nat.eq_zero_of_le_zero (hcard.2 0 hu)
    simp [Node.exec, List.eq_nil_of_length_eq_zero hlen]
  · cases hsynth

/-! ## #13 Visibility-Aware Simplification (Snapshots & Tombstones) -/

/-- Exact row-level visibility predicate matching `DAG.Node.snapshot startCol stopCol asOf`. -/
def snapshotVisible (startCol stopCol : Nat) (asOf : Cell) (r : Row) : Bool :=
  (Row.atCol r startCol |>.compare? asOf).any (· != .gt) &&
  ((Row.atCol r stopCol == .null) || (Row.atCol r stopCol |>.compare? asOf) == some .gt)

/-- Per-segment MVCC visibility decision. -/
inductive VisibilityDecision where
  | allInvisible
  | allVisible
  | needsCheck
  deriving Repr, DecidableEq, Hashable

/-- Decide segment-level visibility for `Node.snapshot startCol stopCol asOf`
using zone maps on `startCol` and `stopCol`. -/
def decideSnapshotSegment (seg : Segment) (startCol stopCol : Nat) (asOf : Cell) :
    VisibilityDecision :=
  let startInv := match seg.zone? startCol with
    | some zm => match zm.bounds with
      | none => true
      | some (lo, _) => cellGt lo asOf
    | none => false
  let stopInv := match seg.zone? stopCol with
    | some zm => match zm.bounds with
      | none => false
      | some (_, hi) => !zm.hasNull && cellLe hi asOf
    | none => false
  if startInv || stopInv then
    .allInvisible
  else
    let startOk := match seg.zone? startCol with
      | some zm => match zm.bounds with
        | none => false
        | some (_, hi) => !zm.hasNull && cellLe hi asOf
      | none => false
    let stopOk := match seg.zone? stopCol with
      | some zm => match zm.bounds with
        | none => true
        | some (lo, _) => !zm.hasNull && cellGt lo asOf
      | none => false
    if startOk && stopOk then .allVisible else .needsCheck

private theorem null_compare? (x : Cell) : Cell.null.compare? x = none := by
  cases x with
  | scalar a => cases a <;> rfl
  | array _ | record _ | map _ => rfl

private theorem compare?_any_ne_gt_of_cellLe {x y : Cell} (h : cellLe x y = true) :
    (x.compare? y).any (· != .gt) = true := by
  unfold cellLe at h
  cases hc : x.compare? y with
  | none => rw [hc] at h; cases h
  | some o =>
    rw [hc] at h
    cases o <;> simp at h ⊢

private theorem compare?_any_ne_gt_false_of_cellGt {x y : Cell} (h : cellGt x y = true) :
    (x.compare? y).any (· != .gt) = false := by
  unfold cellGt at h
  have hc : x.compare? y = some .gt := eq_of_beq h
  simp [hc]

private theorem compare?_ne_gt_of_cellLe {x y : Cell} (h : cellLe x y = true) :
    (x.compare? y == some .gt) = false := by
  unfold cellLe at h
  cases hc : x.compare? y with
  | none => rw [hc] at h; cases h
  | some o =>
    rw [hc] at h
    cases o <;> simp at h ⊢

/-- Execute a `VisibilityDecision` on a segment: skips invisible segments and
elides the visibility filter on all-visible segments. -/
def evalSnapshotSegment (seg : Segment) (startCol stopCol : Nat) (asOf : Cell) : Table :=
  match decideSnapshotSegment seg startCol stopCol asOf with
  | .allInvisible => []
  | .allVisible => seg.rows
  | .needsCheck => seg.rows.filter (snapshotVisible startCol stopCol asOf)

theorem evalSnapshotSegment_sound (seg : Segment) (hvalid : seg.Valid)
    (startCol stopCol : Nat) (asOf : Cell) :
    evalSnapshotSegment seg startCol stopCol asOf =
      seg.rows.filter (snapshotVisible startCol stopCol asOf) := by
  unfold evalSnapshotSegment decideSnapshotSegment
  dsimp only
  by_cases hinv : ((match seg.zone? startCol with
      | some zm => match zm.bounds with
        | none => true
        | some (lo, _) => cellGt lo asOf
      | none => false) ||
      (match seg.zone? stopCol with
      | some zm => match zm.bounds with
        | none => false
        | some (_, hi) => !zm.hasNull && cellLe hi asOf
      | none => false)) = true
  · simp only [hinv, ↓reduceIte]
    symm
    rw [List.filter_eq_nil_iff]
    intro r hr
    simp only [Bool.or_eq_true] at hinv
    rcases hinv with hstart | hstop
    · cases hz : seg.zone? startCol with
      | none => simp [hz] at hstart
      | some zm =>
        have hzm := seg.zone?_valid hvalid hz
        simp only [hz] at hstart
        cases hb : zm.bounds with
        | none =>
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r startCol = .null
          · simp [snapshotVisible, hnull, null_compare?]
          · simp [hnull, hb] at hrow
        | some bnd =>
          rcases bnd with ⟨lo, hi⟩
          simp only [hb] at hstart
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r startCol = .null
          · simp [snapshotVisible, hnull, null_compare?]
          · simp only [hnull, ↓reduceIte, hb] at hrow
            rcases hrow with ⟨b', hb', hlo_r, _⟩
            injection hb' with hbeq; subst hbeq
            have hgt := cellGt_of_cellLe_of_cellGt hlo_r hstart
            simp [snapshotVisible, compare?_any_ne_gt_false_of_cellGt hgt]
    · cases hz : seg.zone? stopCol with
      | none => simp [hz] at hstop
      | some zm =>
        have hzm := seg.zone?_valid hvalid hz
        simp only [hz] at hstop
        cases hb : zm.bounds with
        | none => simp [hb] at hstop
        | some bnd =>
          rcases bnd with ⟨lo, hi⟩
          simp only [hb, Bool.and_eq_true, Bool.not_eq_true'] at hstop
          rcases hstop with ⟨hnn, hhi_le⟩
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r stopCol = .null
          · simp [hnull, hnn] at hrow
          · simp only [hnull, ↓reduceIte, hb] at hrow
            rcases hrow with ⟨b', hb', _, hr_hi⟩
            injection hb' with hbeq; subst hbeq
            have hr_le := cellLe_trans hr_hi hhi_le
            have hne := compare?_ne_gt_of_cellLe hr_le
            simp [snapshotVisible, hnull, hne]
  · simp only [hinv, ↓reduceIte]
    by_cases hvis : ((match seg.zone? startCol with
        | some zm => match zm.bounds with
          | none => false
          | some (_, hi) => !zm.hasNull && cellLe hi asOf
        | none => false) &&
        (match seg.zone? stopCol with
        | some zm => match zm.bounds with
          | none => true
          | some (lo, _) => !zm.hasNull && cellGt lo asOf
        | none => false)) = true
    · simp [hinv, hvis]
      symm
      apply List.filter_eq_self.mpr
      intro r hr
      simp only [Bool.and_eq_true] at hvis
      rcases hvis with ⟨hstart, hstop⟩
      have h1 : ((Row.atCol r startCol).compare? asOf).any (· != .gt) = true := by
        cases hz : seg.zone? startCol with
        | none => simp [hz] at hstart
        | some zm =>
          have hzm := seg.zone?_valid hvalid hz
          simp only [hz] at hstart
          cases hb : zm.bounds with
          | none => simp [hb] at hstart
          | some bnd =>
            rcases bnd with ⟨lo, hi⟩
            simp only [hb, Bool.and_eq_true, Bool.not_eq_true'] at hstart
            rcases hstart with ⟨hnn, hhi_le⟩
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r startCol = .null
            · simp [hnull, hnn] at hrow
            · simp only [hnull, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', _, hr_hi⟩
              injection hb' with hbeq; subst hbeq
              exact compare?_any_ne_gt_of_cellLe (cellLe_trans hr_hi hhi_le)
      have h2 : ((Row.atCol r stopCol == .null) ||
          ((Row.atCol r stopCol).compare? asOf == some .gt)) = true := by
        cases hz : seg.zone? stopCol with
        | none => simp [hz] at hstop
        | some zm =>
          have hzm := seg.zone?_valid hvalid hz
          simp only [hz] at hstop
          cases hb : zm.bounds with
          | none =>
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r stopCol = .null
            · simp [hnull]
            · simp [hnull, hb] at hrow
          | some bnd =>
            rcases bnd with ⟨lo, hi⟩
            simp only [hb, Bool.and_eq_true, Bool.not_eq_true'] at hstop
            rcases hstop with ⟨hnn, hlo_gt⟩
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r stopCol = .null
            · simp [hnull, hnn] at hrow
            · simp only [hnull, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', hlo_r, _⟩
              injection hb' with hbeq; subst hbeq
              have hgt := cellGt_of_cellLe_of_cellGt hlo_r hlo_gt
              simp [cellGt] at hgt
              simp [hgt]
      simp [snapshotVisible, h1, h2]
    · simp [hinv, hvis]

/-- **#13a Visibility-aware MVCC snapshot execution** across segments. -/
def evalSnapshotSegments (startCol stopCol : Nat) (asOf : Cell) (segs : List Segment) : Table :=
  segs.flatMap fun seg => evalSnapshotSegment seg startCol stopCol asOf

theorem exec_snapshot_concatSegments (db : DB) (get : Nat → Table)
    (startCol stopCol : Nat) (asOf : Cell) (i : Nat) (segs : List Segment)
    (hget : get i = concatSegments segs)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    (DAG.Node.snapshot startCol stopCol asOf i).exec db get =
      evalSnapshotSegments startCol stopCol asOf segs := by
  simp only [DAG.Node.exec, hget, concatSegments, evalSnapshotSegments, List.filter_flatMap]
  exact (List.flatMap_congr fun seg hs =>
    evalSnapshotSegment_sound seg (hvalid seg hs) startCol stopCol asOf).symm

/-- Certified tombstone metadata for a segment where `delCol` holds `.bool true`
for deleted/retracted rows and any other value for live rows. -/
structure TombstoneMeta where
  delCol : Nat
  rowCount : Nat
  tombstoneCount : Nat
  deriving Repr, DecidableEq

def isTombstone (delCol : Nat) (r : Row) : Bool :=
  Row.atCol r delCol == .scalar (.bool true)

def TombstoneMeta.Valid (tm : TombstoneMeta) (rows : Table) : Prop :=
  tm.rowCount = rows.length ∧
  tm.tombstoneCount = rows.countP (isTombstone tm.delCol)

/-- **#13b Tombstone-aware live-row simplification**:
- `tombstoneCount = 0` → all rows are live (no per-row tombstone check);
- `tombstoneCount = rowCount` → all rows are tombstoned (skip entire segment);
- otherwise → filter out tombstones row-by-row. -/
def filterLiveRows (tm : TombstoneMeta) (rows : Table) : Table :=
  if tm.tombstoneCount == 0 then rows
  else if tm.tombstoneCount == tm.rowCount then []
  else rows.filter (fun r => !isTombstone tm.delCol r)

private theorem countP_eq_zero_iff_all_false {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = 0 ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.mem_cons]
    cases hp : p x with
    | true =>
      simp only [↓reduceIte, Nat.add_one_ne_zero, false_iff, not_forall]
      exact ⟨x, Or.inl rfl, by simp [hp]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      exact ⟨fun h y hy => hy.elim (fun hEq => hEq ▸ hp) (h y), fun h y hy => h y (Or.inr hy)⟩

private theorem countP_eq_length_iff_all_true {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = xs.length ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons, List.mem_cons]
    have hle := List.countP_le_length (p := p) (l := xs)
    cases hp : p x with
    | true =>
      simp only [↓reduceIte, Nat.add_right_cancel_iff, ih]
      exact ⟨fun h y hy => hy.elim (fun hEq => hEq ▸ hp) (h y), fun h y hy => h y (Or.inr hy)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      constructor
      · intro h; omega
      · intro h; have := h x (Or.inl rfl); rw [hp] at this; cases this

theorem filterLiveRows_sound {tm : TombstoneMeta} {rows : Table}
    (hvalid : tm.Valid rows) :
    filterLiveRows tm rows = rows.filter (fun r => !isTombstone tm.delCol r) := by
  rcases hvalid with ⟨hrc, htc⟩
  unfold filterLiveRows
  split
  · rename_i hz
    have h0 : rows.countP (isTombstone tm.delCol) = 0 := by rw [← htc]; exact eq_of_beq hz
    have hall := (countP_eq_zero_iff_all_false _ _).mp h0
    symm
    exact List.filter_eq_self.mpr fun r hr => by simp [hall r hr]
  · split
    · rename_i hallEq
      have hlen : rows.countP (isTombstone tm.delCol) = rows.length := by
        rw [← htc, ← hrc]; exact eq_of_beq hallEq
      have hall := (countP_eq_length_iff_all_true _ _).mp hlen
      symm
      rw [List.filter_eq_nil_iff]
      intro r hr
      simp [hall r hr]
    · rfl

/-! ## #14 Metadata-Driven Existence Checks (`EXISTS`, `NOT EXISTS`, Emptiness) -/

/-- Exact SQL `EXISTS` semantics on a materialized relation. -/
def existsRows (rows : Table) : Bool := !rows.isEmpty

/-- Exact SQL `NOT EXISTS` semantics on a materialized relation. -/
def notExistsRows (rows : Table) : Bool := rows.isEmpty

/-- Classify a single segment for `EXISTS` under predicate `p` using only metadata:
- `some true`: certified non-empty `.acceptAll` segment (witnesses `EXISTS = true`)
- `some false`: certified `.skip` segment or zero-row segment (cannot witness)
- `none`: inconclusive (must scan residual). -/
def metaSegmentExists (countCol : Nat) (p : Pred) (seg : Segment) : Option Bool :=
  match decideSegment seg p with
  | .skip => some false
  | .acceptAll =>
    match seg.zone? countCol with
    | some zm => some (zm.rowCount > 0)
    | none => none
  | .residual _ =>
    match seg.zone? countCol with
    | some zm => if zm.rowCount == 0 then some false else none
    | none => none

/-- **#14a Metadata-driven `EXISTS` check** across segments:
- returns `some true` if any segment is certified non-empty and `.acceptAll`;
- returns `some false` if every segment is certified empty or `.skip`;
- returns `none` if residual scanning is needed. -/
def metaExists (countCol : Nat) (p : Pred) (segs : List Segment) : Option Bool :=
  if segs.any (fun s => metaSegmentExists countCol p s == some true) then
    some true
  else if segs.all (fun s => metaSegmentExists countCol p s == some false) then
    some false
  else
    none

/-- **#14b Metadata-driven `NOT EXISTS` check** across segments. -/
def metaNotExists (countCol : Nat) (p : Pred) (segs : List Segment) : Option Bool :=
  (metaExists countCol p segs).map (!·)

private theorem metaSegmentExists_true_sound {countCol : Nat} {p : Pred} {seg : Segment}
    (hvalid : seg.Valid) (hcounts : seg.ValidCountsAt countCol)
    (h : metaSegmentExists countCol p seg = some true) :
    (seg.rows.filter (test p)).isEmpty = false := by
  have heval := evalDecision_eq_filter (decideSegment_sound seg hvalid p)
  rw [← heval]
  unfold metaSegmentExists at h
  cases hd : decideSegment seg p with
  | skip => simp [hd] at h
  | acceptAll =>
    rcases hcounts with ⟨zm, hz, hrc, _⟩
    simp only [hd, hz, Option.some.injEq, decide_eq_true_eq] at h
    simp only [evalDecision, List.isEmpty_eq_false_iff]
    intro hnil
    rw [hnil] at hrc
    simp [hrc] at h
  | residual q =>
    simp only [hd] at h
    cases hz : seg.zone? countCol with
    | none => simp [hz] at h
    | some zm =>
      simp only [hz] at h
      split at h <;> cases h

private theorem metaSegmentExists_false_sound {countCol : Nat} {p : Pred} {seg : Segment}
    (hvalid : seg.Valid) (hcounts : seg.ValidCountsAt countCol)
    (h : metaSegmentExists countCol p seg = some false) :
    seg.rows.filter (test p) = [] := by
  have heval := evalDecision_eq_filter (decideSegment_sound seg hvalid p)
  rw [← heval]
  unfold metaSegmentExists at h
  cases hd : decideSegment seg p with
  | skip => rfl
  | acceptAll =>
    rcases hcounts with ⟨zm, hz, hrc, _⟩
    simp only [hd, hz, Option.some.injEq, decide_eq_false_iff_not, Nat.not_lt,
      Nat.le_zero] at h
    have hnil : seg.rows = [] := List.eq_nil_of_length_eq_zero (by rw [← hrc, h])
    simp [evalDecision, hnil]
  | residual q =>
    rcases hcounts with ⟨zm, hz, hrc, _⟩
    simp only [hd, hz] at h
    split at h
    · rename_i h0
      have hnil : seg.rows = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hrc]; exact eq_of_beq h0)
      simp [evalDecision, hnil]
    · cases h

theorem metaExists_sound {countCol : Nat} {p : Pred} {segs : List Segment}
    (hvalid : ∀ s ∈ segs, s.Valid)
    (hcounts : ∀ s ∈ segs, s.ValidCountsAt countCol)
    {ans : Bool} (hmeta : metaExists countCol p segs = some ans) :
    existsRows ((concatSegments segs).filter (test p)) = ans := by
  unfold metaExists at hmeta
  split at hmeta
  · rename_i hany
    simp only [Option.some.injEq] at hmeta
    subst hmeta
    rcases List.any_eq_true.mp hany with ⟨s, hs, hst⟩
    have hne := metaSegmentExists_true_sound (hvalid s hs) (hcounts s hs) (eq_of_beq hst)
    have ⟨r, hr⟩ : ∃ r, r ∈ s.rows.filter (test p) := by
      cases hf : s.rows.filter (test p) with
      | nil => simp [hf] at hne
      | cons r rs => exact ⟨r, List.mem_cons_self ..⟩
    have hmem : r ∈ (concatSegments segs).filter (test p) := by
      rw [concatSegments, List.filter_flatMap, List.mem_flatMap]
      exact ⟨s, hs, hr⟩
    unfold existsRows
    cases hfl : (concatSegments segs).filter (test p) with
    | nil => rw [hfl] at hmem; cases hmem
    | cons _ _ => rfl
  · split at hmeta
    · rename_i hall
      simp only [Option.some.injEq] at hmeta
      subst hmeta
      have hnil : (concatSegments segs).filter (test p) = [] := by
        rw [concatSegments, List.filter_flatMap, List.flatMap_eq_nil_iff]
        intro s hs
        exact metaSegmentExists_false_sound (hvalid s hs) (hcounts s hs)
          (eq_of_beq (List.all_eq_true.mp hall s hs))
      simp [existsRows, hnil]
    · cases hmeta

theorem metaNotExists_sound {countCol : Nat} {p : Pred} {segs : List Segment}
    (hvalid : ∀ s ∈ segs, s.Valid)
    (hcounts : ∀ s ∈ segs, s.ValidCountsAt countCol)
    {ans : Bool} (hmeta : metaNotExists countCol p segs = some ans) :
    notExistsRows ((concatSegments segs).filter (test p)) = ans := by
  unfold metaNotExists at hmeta
  cases hme : metaExists countCol p segs with
  | none => simp [hme] at hmeta
  | some b =>
    simp only [hme, Option.map, Option.some.injEq] at hmeta
    subst hmeta
    have h := metaExists_sound hvalid hcounts hme
    unfold existsRows at h
    unfold notExistsRows
    cases b <;> cases he : ((concatSegments segs).filter (test p)).isEmpty <;> simp_all

/-- **#14c Metadata-driven existence check from `CardBound`**. -/
def metaExistsCard (b : CardBound) : Option Bool :=
  if b.isEmpty then some false
  else if b.isNonEmpty then some true
  else none

theorem metaExistsCard_sound {b : CardBound} {t : Table} {ans : Bool}
    (hcard : b.holds t) (hmeta : metaExistsCard b = some ans) :
    existsRows t = ans := by
  unfold metaExistsCard at hmeta
  split at hmeta
  · rename_i hemp
    simp only [Option.some.injEq] at hmeta
    subst hmeta
    have h0 : t.length = 0 := Nat.eq_zero_of_le_zero (hcard.2 0 (eq_of_beq hemp))
    simp [existsRows, List.eq_nil_of_length_eq_zero h0]
  · split at hmeta
    · rename_i hne
      simp only [Option.some.injEq] at hmeta
      subst hmeta
      have hpos : 0 < t.length := Nat.lt_of_lt_of_le (of_decide_eq_true hne) hcard.1
      cases t with
      | nil => simp at hpos
      | cons _ _ => rfl
    · cases hmeta

/-! ## #15 Metadata-Driven Distinct Elimination (Disjoint Domains & Certified Uniqueness) -/

/-- Check whether two column zone maps certify strictly disjoint non-NULL value
domains (`hi₁ < lo₂` or `hi₂ < lo₁`, with neither containing `NULL`). -/
def zonesDisjoint (zm₁ zm₂ : ColZoneMap) : Bool :=
  match zm₁.bounds, zm₂.bounds with
  | none, _ => !zm₁.hasNull
  | _, none => !zm₂.hasNull
  | some (lo₁, hi₁), some (lo₂, hi₂) =>
    !zm₁.hasNull && !zm₂.hasNull && (cellGt lo₂ hi₁ || cellGt lo₁ hi₂)

theorem zonesDisjoint_sound {c : Nat} {zm₁ zm₂ : ColZoneMap} {t₁ t₂ : Table}
    (h₁ : zm₁.Valid c t₁) (h₂ : zm₂.Valid c t₂)
    (hdisj : zonesDisjoint zm₁ zm₂ = true) :
    ∀ r₁ ∈ t₁, ∀ r₂ ∈ t₂, Row.atCol r₁ c ≠ Row.atCol r₂ c := by
  unfold zonesDisjoint at hdisj
  cases hb₁ : zm₁.bounds with
  | none =>
    simp only [hb₁, Bool.not_eq_true'] at hdisj
    intro r₁ hr₁ _ _
    have hrow := h₁ r₁ hr₁
    by_cases hnull : Row.atCol r₁ c = .null
    · simp [hnull, hdisj] at hrow
    · simp [hnull, hb₁] at hrow
  | some b₁ =>
    cases hb₂ : zm₂.bounds with
    | none =>
      simp only [hb₁, hb₂, Bool.not_eq_true'] at hdisj
      intro _ _ r₂ hr₂
      have hrow := h₂ r₂ hr₂
      by_cases hnull : Row.atCol r₂ c = .null
      · simp [hnull, hdisj] at hrow
      · simp [hnull, hb₂] at hrow
    | some b₂ =>
      rcases b₁ with ⟨lo₁, hi₁⟩
      rcases b₂ with ⟨lo₂, hi₂⟩
      simp only [hb₁, hb₂, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hdisj
      rcases hdisj with ⟨⟨hnn₁, hnn₂⟩, hord⟩
      intro r₁ hr₁ r₂ hr₂
      have hrow₁ := h₁ r₁ hr₁
      have hrow₂ := h₂ r₂ hr₂
      by_cases hn₁ : Row.atCol r₁ c = .null
      · simp [hn₁, hnn₁] at hrow₁
      · by_cases hn₂ : Row.atCol r₂ c = .null
        · simp [hn₂, hnn₂] at hrow₂
        · simp only [hn₁, ↓reduceIte, hb₁] at hrow₁
          simp only [hn₂, ↓reduceIte, hb₂] at hrow₂
          rcases hrow₁ with ⟨b₁', hb₁', hlo₁, hhi₁⟩
          rcases hrow₂ with ⟨b₂', hb₂', hlo₂, hhi₂⟩
          injection hb₁' with heq₁; subst heq₁
          injection hb₂' with heq₂; subst heq₂
          rcases hord with hgt | hgt
          · have h21 : cellGt (Row.atCol r₂ c) (Row.atCol r₁ c) = true :=
              cellGt_of_cellGt_of_cellLe (cellGt_of_cellLe_of_cellGt hlo₂ hgt) hhi₁
            exact (ne_of_cellGt h21).symm
          · have h12 : cellGt (Row.atCol r₁ c) (Row.atCol r₂ c) = true :=
              cellGt_of_cellGt_of_cellLe (cellGt_of_cellLe_of_cellGt hlo₁ hgt) hhi₂
            exact ne_of_cellGt h12

/-- Check whether two segments have certified disjoint domains on column `c`. -/
def segmentsDisjointAt (c : Nat) (s₁ s₂ : Segment) : Bool :=
  match s₁.zone? c, s₂.zone? c with
  | some zm₁, some zm₂ => zonesDisjoint zm₁ zm₂
  | _, _ => false

theorem segmentsDisjointAt_sound {c : Nat} {s₁ s₂ : Segment}
    (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    (hdisj : segmentsDisjointAt c s₁ s₂ = true) :
    ∀ r₁ ∈ s₁.rows, ∀ r₂ ∈ s₂.rows, r₁ ≠ r₂ := by
  unfold segmentsDisjointAt at hdisj
  cases hz₁ : s₁.zone? c with
  | none => simp [hz₁] at hdisj
  | some zm₁ =>
    cases hz₂ : s₂.zone? c with
    | none => simp [hz₁, hz₂] at hdisj
    | some zm₂ =>
      simp only [hz₁, hz₂] at hdisj
      have hne := zonesDisjoint_sound (s₁.zone?_valid h₁ hz₁) (s₂.zone?_valid h₂ hz₂) hdisj
      intro r₁ hr₁ r₂ hr₂ heq
      subst heq
      exact hne r₁ hr₁ r₁ hr₂ rfl

/-- Check whether every pair of distinct subdivisions in `segs` has certified
disjoint zone maps on column `c`. -/
def pairwiseDisjointZones (c : Nat) : List Segment → Bool
  | [] => true
  | s :: rest => rest.all (segmentsDisjointAt c s) && pairwiseDisjointZones c rest

private theorem eraseDups_loop_nodup {α : Type} [BEq α] [LawfulBEq α]
    (xs acc : List α) (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ acc) :
    List.eraseDups.loop xs acc = acc.reverse ++ xs := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.eraseDups.loop]
    have hnot : List.elem x acc = false := by
      cases h : List.elem x acc with
      | false => rfl
      | true => exact absurd (List.elem_iff.mp h) (hdisj x (List.mem_cons_self ..))
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hdisj' : ∀ y ∈ xs, y ∉ x :: acc := by
      intro y hy hmem
      rcases List.mem_cons.mp hmem with rfl | hacc
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem _ hy) hacc
    rw [ih (x :: acc) hnd.2 hdisj']
    simp

private theorem eraseDups_eq_self_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hnd : xs.Nodup) : xs.eraseDups = xs := by
  simpa [List.eraseDups] using eraseDups_loop_nodup xs [] hnd (fun _ _ h => nomatch h)

theorem concatSegments_nodup_of_disjoint_keys {c : Nat} {cols : List Nat}
    {segs : List Segment}
    (hvalid : ∀ s ∈ segs, s.Valid)
    (hkeys : ∀ s ∈ segs, StrictKey s.rows cols)
    (hdisj : pairwiseDisjointZones c segs = true) :
    (concatSegments segs).Nodup := by
  induction segs with
  | nil => exact List.nodup_nil
  | cons s rest ih =>
    simp only [pairwiseDisjointZones, Bool.and_eq_true] at hdisj
    rcases hdisj with ⟨hall, hrest⟩
    have hsValid := hvalid s (List.mem_cons_self ..)
    have hsNodup : s.rows.Nodup := (hkeys s (List.mem_cons_self ..)).nodup
    have hrestNodup : (concatSegments rest).Nodup :=
      ih (fun t ht => hvalid t (List.mem_cons_of_mem _ ht))
         (fun t ht => hkeys t (List.mem_cons_of_mem _ ht))
         hrest
    simp only [concatSegments, List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hsNodup, hrestNodup, ?_⟩
    intro r₁ hr₁ hr₂
    rcases List.mem_flatMap.mp hr₂ with ⟨t, ht, hr₂t⟩
    have hdt : segmentsDisjointAt c s t = true := List.all_eq_true.mp hall t ht
    exact segmentsDisjointAt_sound hsValid (hvalid t (List.mem_cons_of_mem _ ht)) hdt r₁ hr₁ r₁ hr₂t rfl

/-- **#15a Distinct elimination over concatenated subdivisions**: when each
subdivision has a certified `StrictKey` and subdivisions have pairwise disjoint
domains on column `c`, `DISTINCT` (`eraseDups`) is a no-op! -/
theorem distinctElim_concatSegments_sound {c : Nat} {cols : List Nat}
    {segs : List Segment}
    (hvalid : ∀ s ∈ segs, s.Valid)
    (hkeys : ∀ s ∈ segs, StrictKey s.rows cols)
    (hdisj : pairwiseDisjointZones c segs = true) :
    (concatSegments segs).eraseDups = concatSegments segs :=
  eraseDups_eq_self_of_nodup (concatSegments_nodup_of_disjoint_keys hvalid hkeys hdisj)

/-- **#15b `UNION` → `UNION ALL` elimination** across two subdivisions with
certified `StrictKey` uniqueness and disjoint domains on column `c`. -/
theorem unionDistinct_to_unionAll_sound (db : DB) (get : Nat → Table)
    (i j c : Nat) (cols₁ cols₂ : List Nat) (s₁ s₂ : Segment)
    (hi : get i = s₁.rows) (hj : get j = s₂.rows)
    (hv₁ : s₁.Valid) (hv₂ : s₂.Valid)
    (hk₁ : StrictKey s₁.rows cols₁) (hk₂ : StrictKey s₂.rows cols₂)
    (hdisj : segmentsDisjointAt c s₁ s₂ = true) :
    (DAG.Node.union false i j).exec db get = (DAG.Node.union true i j).exec db get := by
  simp only [DAG.Node.exec, setRows, Bool.false_eq_true, ↓reduceIte, hi, hj]
  have hnodup : (s₁.rows ++ s₂.rows).Nodup := by
    rw [List.nodup_append]
    refine ⟨hk₁.nodup, hk₂.nodup, ?_⟩
    intro r hr₁ hr₂
    exact segmentsDisjointAt_sound hv₁ hv₂ hdisj r hr₁ r hr₂ rfl
  exact eraseDups_eq_self_of_nodup hnodup

end SummonDB.Rules.Storage.MetadataElim
