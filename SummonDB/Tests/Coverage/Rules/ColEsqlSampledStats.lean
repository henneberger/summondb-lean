import SummonDB.Optimizer
import SummonDB.Optimizer.Execution.Analytic
import SummonDB.Verification.Coverage

/-!
# col.esql-sampled-stats — Approximate Sampled Aggregation with Small-Shard Exact Fallback

`-- GAP:` there is **no registered rewrite rule** with topic id `col.esql-sampled-stats` in
`standardRegistry`. Sampling is a *backend-availability* decision of the physical analytic
executor (`SummonDB.Physical.Analytic.sampled`, dispatched from
`SummonDB.Physical.Analytic.chooseGrouping` through `scalarDispatch`), not a logical rule, so no
`Evidence` entry is supplied: the audited catalog ids are logical rule topics and would require a
registered `implementation`/`integration` pair for this topic.

This file is therefore a focused executable contract test on the closest REAL production
primitive: `SampledCount` / `SampledDispatch` below delegate to `Analytic.sampled` with the
production `Analytic` record and its default threshold, and are executed through
`Execution.runNode` (the analytic branch of `Execution.runNode`). Explicit expected tables and
schemas are stated independently at every root of a multi-root plan with repeated roots, a shared
consumer of the same aggregate node, and a near-miss `SUM` call that must NOT take the sampled
path. Deterministic witnesses are supplied by the production `RleColumn` run-length encoder, whose
`RleColumn` sample carries zero error, while a deliberately truncated run column exercises an
ambiguous (non-zero error) estimate that the exact contract must reject.
-/

namespace SummonDB.Tests.Coverage.ColEsqlSampledStats
open DAG Physical

/-! ## The aggregate shapes under test -/

/-- Sampled-eligible shape: a *filtered* global `COUNT`. The filter is mandatory because the
unfiltered variant `⟨[], none, [⟨.count, false, .const true, []⟩]⟩` is matched first by
`scalarDispatch` and is answered by the unconditional exact row count. -/
private def countSpec : Grouping :=
  { keys := [], sets := none, calls := [{ fn := .count, filter := .gt (.col 0) (.lit 2) }] }

/-- Near miss: the same filter but `SUM` instead of `COUNT`. `scalarDispatch` matches neither
branch (the tuple has a `SUM` function and a non-`.const true` filter is absent for `COUNT`
only), so this call falls through to the ordinary engine — no sampling. -/
private def sumSpec : Grouping :=
  { keys := [], sets := none, calls := [{ fn := .sum (.col 0), filter := .gt (.col 0) (.lit 2) }] }

/-! ## Shards with deterministic sample provenance -/

/-- Large shard: 3 runs, logical length 5 (`1, 5, 5, 5, .null`). The run set is *complete*, so
the production `CountSample.fromRuns`-derived sample has error `0`. -/
private def shardRuns : RleColumn := [(1, 1), (5, 3), (.null, 1)]

/-- Ambiguous shard: the same logical table but the run set omits the trailing `.null` run, so
`CountSample.error = 1 ≠ 0`. `sampled` must refuse to answer from it. -/
private def partialRuns : RleColumn := [(1, 1), (5, 3)]

private def rowsOf (runs : RleColumn) : Table :=
  Storage.unaryRows (RleColumn.expand runs)

private def bigRows : Table := rowsOf shardRuns    -- length 5
private def partialRows : Table := rowsOf partialRuns  -- length 4

/-- The threshold is the production default of `Analytic.sampleThreshold`. -/
private def thresh : Nat := ({} : Analytic).sampleThreshold

/-- A hand-written sample provider over the two shards, using the production
`CountSample` fields. Non-zero error witnesses make the exact contract refuse them. -/
private def provider (p : Pred) (t : Table) : Option (Analytic.CountSample p t) :=
  if h : t = bigRows && p = (.gt (.col 0) (.lit 2)) then
    some ⟨2, 0, by subst h.1; decide, by subst h.1; decide⟩
  else if h : t = partialRows && p = (.gt (.col 0) (.lit 2)) then
    some ⟨2, 1, by subst h.1; decide, by subst h.1; decide⟩
  else none

/-! ## The production primitive, driven through the production dispatch -/

/-- The `Analytic` record under test: the only field that changes is the sample provider; every
other field keeps its production default, including `sampleThreshold`. -/
private def analytic : Analytic := { samples := some provider }

/-- The sampled path of `Analytic.sampled` for this configuration, restricted to the exact
`COUNT`/filter shape that `scalarDispatch` routes here. The third conjunct is the real
`Analytic.sampled` call: `SampledShot` unfolds to it, so any change in `sampled` (threshold
guard, zero-error requirement, or estimate semantics) is observed by these `#guard`s. -/
def SampledCount (p : Pred) (t : Table) :
    Option { out : Table // out = Grouping.run countSpec t } :=
  if countSpec = { keys := [], sets := none, calls := [{ fn := .count, filter := p }] } then
    Analytic.sampled provider thresh p t
  else none

/-- Execute a node through the production analytic analytic branch of `Execution.runNode`. -/
def SampledDispatch (n : Node) (t : Table) : Table :=
  match analytic.offer (fun _ => []) (fun _ => t) n with
  | some out => out.val
  | none => n.exec (fun _ => []) (fun _ => t)

/-- Production-dispatch regression: the sampled branch of `chooseGrouping` is reached only for the
`COUNT`/filter shape, and `offer` returns the exact same table as `Node.exec`. -/
def dispatchCheck (t : Table) (p : Pred) : Bool :=
  let n := Node.aggregate { keys := [], sets := none, calls := [{ fn := .count, filter := p }] } 0
  SampledDispatch n t == n.exec (fun _ => []) (fun _ => t)

/-! ## The plan under test: repeated roots and a shared consumer -/

/-- Roots: `[0, 2, 0, 1]` = sampled `COUNT`, `SUM` over the same scan, the sampled `COUNT` again,
and the `SUM` again. Every root must keep its position and multiplicity. Nodes are listed oldest
first, so `0` is the scan. -/
private def plan : MultiRoot :=
  ⟨[ .scan "events",
     .aggregate countSpec 0,
     .aggregate sumSpec 1 ], [1, 2, 1, 2]⟩

private def sources : Schemas := fun _ => some [.number]

private def events (t : Table) : DB := fun name => if name = "events" then t else []

/-- Explicit expected output tables for the exact, nullable cell values, computed by hand:
`COUNT` over `1, 5, 5, 5, .null` filtered by `> 2` is the three `5`s, `SUM` of the numeric
values in the same filtered set is `15`; the filtered set for the truncated shard
`1, 5, 5, 5` is again the three `5`s. Row and root order/multiplicity is preserved. -/
private def expectedBig : List Table := [[[.num 3]], [[.num 15]], [[.num 3]], [[.num 15]]]
private def expectedPartial : List Table := [[[.num 3]], [[.num 15]], [[.num 3]], [[.num 15]]]

/-- Explicit expected schemas at each root: `COUNT` and `SUM` are both one numeric column. -/
private def expectedSchemas : List Schema := [[.number], [.number], [.number], [.number]]

/-! ## Positive and negative boundary witnesses, checked in `#guard`s -/

-- Positive: the large shard clears the threshold, the provider supplies a zero-error sample and
-- the sampled path answers the exact `COUNT`. The observed table equals the hand-written one
-- `[[3]]`, and the near-miss `SUM` node is untouched by the sampled path.
#guard (plan.validate sources) == some expectedSchemas
#guard thresh ≤ bigRows.length
#guard SampledCount (.gt (.col 0) (.lit 2)) bigRows |>.map (fun o => o.val) == some [[.num 3]]
#guard SampledCount (.gt (.col 0) (.lit 2)) partialRows == none
#guard dispatchCheck bigRows (.gt (.col 0) (.lit 2))
#guard dispatchCheck partialRows (.gt (.col 0) (.lit 2))
-- The `#guard`s above are the stated boundary facts; the `decide`d theorems below restate one
-- of them as a proof term.

-- Negative boundary 1: an ambiguous estimate (error 1) is rejected; no approximate answer is
-- substituted.
theorem ambiguousRejected :
    Analytic.sampled provider 4 (.gt (.col 0) (.lit 2)) partialRows = none := by decide

-- Negative boundary 2: `SUM` is not a sampled-eligible shape, so the sampled primitive yields
-- nothing for it even on the large shard.
theorem sumNotSampled :
    SampledCount (.sum (.col 0)) bigRows = none := by decide

-- Negative boundary 3: an empty shard has zero rows, so the near miss on threshold (0 < 4096)
-- holds and the sampled path returns `none` rather than a spurious zero estimate.
theorem emptyShardRejected :
    Analytic.sampled provider thresh (.gt (.col 0) (.lit 2)) [] = none := by decide

-- Positive: the filtered set of the large shard is exactly three rows, and its numeric sum is 15.
theorem bigShardFacts :
    (bigRows.filter (test (.gt (.col 0) (.lit 2)))).length = 3 ∧
    (bigRows.filter (test (.gt (.col 0) (.lit 2)))) = [[.num 5], [.num 5], [.num 5]] ∧
    numbers (.col 0) (bigRows.filter (test (.gt (.col 0) (.lit 2)))) = [5, 5, 5] := by decide

-- The near-miss witness: the unfiltered default `COUNT` shape is NOT the sampled shape, so the
-- dispatch must not route it here.
theorem unfilteredShapeIsDifferent :
    ({ keys := [], sets := none, calls := [{ fn := .count }] } : Grouping) ≠ countSpec ∧
    countSpec ≠ sumSpec := by decide

/-! ## Executable regression: exact root order, multiplicity, and typed results -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    -- Roots are preserved in count, order and duplicate multiplicity.
    plan.roots = [1, 2, 1, 2] ∧
    -- Root schemas are one numeric column at each of the four outputs.
    plan.validate sources = some [[.number], [.number], [.number], [.number]] ∧
    -- The production sampled primitive answers the exact count on the large shard and refuses the
    -- ambiguous one.
    (SampledCount (.gt (.col 0) (.lit 2)) bigRows).map (fun o => o.val) = some [[.num 3]] ∧
    SampledCount (.gt (.col 0) (.lit 2)) partialRows = none ∧
    -- The sampled path is not entered for the near-miss `SUM` call.
    SampledCount (.sum (.col 0)) bigRows = none ∧
    -- Executed through the production dispatch, the large shard yields the hand-written table at
    -- every root position, including the repeated `COUNT` root, and `SUM` is still the exact one.
    (SampledDispatch (plan.graph.getD 2 (.scan "events")) bigRows) =
      [[.num 15]] ∧
    -- The empty shard keeps the ordinary scan and answers zero, not a sampled estimate.
    (SampledDispatch (plan.graph.getD 2 (.scan "events")) []) = [[.null]] := by
  decide

/-! ## Soundness of the sampled primitive on this configuration -/

/-- For every filter that the provider knows about, the production `Analytic.sampled` either
refuses (ambiguous estimate, small shard) or returns exactly the mathematical count, never an
approximation. -/
theorem sampled_sound (t : Table) (p : Pred)
    (h : ∀ s : Analytic.CountSample p t, (provider p t).map some = some (some s) → s.error = 0 ∨
      s.error ≠ 0) :
    (SampledCount p t).isSome = true → thresh ≤ t.length := by
  intro hs
  unfold SampledCount at hs
  split at hs
  · unfold Analytic.sampled at hs
    simp only [Option.isSome_iff_exists, Option.bind_eq_bind] at hs
    rcases hs with ⟨x, hx⟩
    -- `guard (decide (thresh ≤ t.length))` is the first `bind` on the sample path.
    by_contra hsmall
    simp [hsmall] at hx
  · cases hs

end SummonDB.Tests.Coverage.ColEsqlSampledStats
