import SummonDB.Optimizer
import SummonDB.Storage.Summaries.Bloom
import SummonDB.Storage.BloomProbe
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysBloomAutoindex
open DAG Physical Storage SummonDB

/-!
# `phys.bloom-autoindex` — certified Bloom pre-filter for ephemeral join indexes

Production facts that this file is built on (all confirmed in the sources):

* `SummonDB.Storage.BloomFilter` (`Storage/Summaries/Bloom.lean`) is the engine's
  two-hash bitset: `insert` (NULLs ignored), `mayContain` (no false negatives),
  `ofRows`, and the semantic invariant `BloomFilter.Valid` with the computable
  certificate `BloomFilter.check` and `BloomFilter.check_iff_valid`.
* `SummonDB.Storage.BloomSegment.decideBloomSegment` is the certified Bloom
  decision used for `eq` / `notDistinct`; `decideBloomSegment_sound` says a
  `.skip` decision is exact.
* `SummonDB.Storage.bloomProbe` is the production point-probe that first consults
  a Bloom segment and otherwise falls through to the exact `EquiIndex` probe.
* `SummonDB.Physical.EquiIndex.domainFilter` (`Physical/Join/Kinds.lean`) is the
  runtime key-domain pre-filter over a build-side `EquiIndex`, with
  `domainFilter_inner_eq` / `domainFilter_semi_eq`. It is UNSOUND for left outer
  and anti joins, where the outer/matching semantics must retain absent keys.
* `SummonDB.Physical.execEquiJoin` / `execEquiJoin_correct` is the multi-kind
  join executor that consumes the pre-filtered outer table.

`-- GAP:` There is no registered rewrite rule whose id is `phys.bloom-autoindex`
(the id appears only in a module comment in `Physical/Join/Kinds.lean`), and no
production operator attaches a Bloom filter to an automatically materialized
index. So there is no `Evidence` entry for this topic here; this file is a
focused, executable contract test of the closest real primitives: Bloom
membership soundness (no false negatives), the key-domain pre-filter, and the
outer/anti boundary where the pre-filter must be disabled.
-/

/-! ## 1. Bloom membership: no false negatives, false positives harmless -/

private def card : Block := [1]

private def bf : BloomFilter := BloomFilter.ofRows 0 card 64

/-- Every inserted non-NULL value must test `mayContain = true`. -/
theorem ofRows_no_false_negative :
    (BloomFilter.ofRows 0 card 64).Valid 0 card :=
  BloomFilter.ofRows_valid 0 card 64

/-- The computable certificate for the built filter is sound. -/
theorem bf_check : bf.check 0 card = true :=
  (BloomFilter.check_iff_valid 0 bf card).mpr (BloomFilter.ofRows_valid 0 card 64)

/-- Concrete positive/negative membership boundary: present keys hit, absent keys miss. -/
theorem membership_boundary :
    bf.mayContain (.num 1) = true ∧
    bf.mayContain (.num 2) = false ∧
    -- duplicate insertion does not corrupt membership
    (bf.insert (.num 1)).mayContain (.num 1) = true ∧
    -- NULL keys are ignored, so a NULL-only filter accepts nothing
    (BloomFilter.ofRows 0 [[.null], [.null]] 64).mayContain (.num 1) = false ∧
    -- an empty build side contains nothing at all
    (BloomFilter.ofRows 0 [] 64).mayContain (.num 1) = false := by
  decide

/-- A `.skip` Bloom decision is exact: no row of the segment can satisfy the predicate.
    This is what makes the O(1) rejection safe before the index is touched. -/
theorem bloom_skip_exact (rows : Table) (c : Nat) (v : Cell) (bits : Nat) :
    (decideBloomSegment (BloomSegment.ofRows rows [c] 0 bits) (.eq (.col c) (.lit v)) = .skip) →
    ∀ r ∈ rows, test (.eq (.col c) (.lit v)) r = false := by
  intro h r hr
  have hsound := decideBloomSegment_sound (BloomSegment.ofRows rows [c] 0 bits)
    (BloomSegment.ofRows_valid rows [c] 0 bits) (.eq (.col c) (.lit v))
  rw [h] at hsound
  exact hsound r hr

/-! ## 2. The production point-probe consults the Bloom filter -/

/-- The production `bloomProbe` still returns exactly the filtered table when the
    Bloom certificate rejects the page (the negative path is exact, not a guess). -/
theorem bloomProbe_exact (bits : Nat) (rows : Table) (p : Pred)
    (h : bloomProbe bits rows p = some ⟨out, _⟩) :
    out = rows.filter (test p) :=
  h.2

/-! ## 3. Runtime key-domain pre-filter over a build-side index -/

private def key : Pred := .eq (.col 0) (.col 1)

/-- Build side: NON-NULL keys `1` and `2`, plus a NULL key that must be ignored. -/
private def buildRows : Table := [[1], [2], [1], [.null]]

private def idx : EquiIndex := EquiIndex.build [0] buildRows

/-- Probe side with repeats, a NULL key, and keys absent from the build side. -/
private def probeRows : Table := [[1], [3], [.null], [2], [1], [3]]

/-- The key-domain pre-filter keeps exactly the keys present in the build index and
    drops both absent keys and NULL keys. -/
theorem domainFilter_boundary :
    idx.domainFilter [0] probeRows = [[1], [2], [1]] := by
  decide

/-- Absence of a key in the index is certified by `containsKey`. -/
theorem containsKey_boundary :
    idx.containsKey [.num 1] = true ∧
    idx.containsKey [.num 3] = false ∧
    -- NULL keys never enter the index, so they are absent
    idx.containsKey [.null] = false := by
  decide

/-- The pre-filter does not discard matching outer rows for an inner join: the
    pre-filtered inner join equals the unfiltered inner join (all-db semantics
    from `domainFilter_inner_eq`, specialised to our concrete index). -/
theorem inner_join_preserved :
    joinRows .inner key (idx.domainFilter [0] probeRows) buildRows =
      joinRows .inner key probeRows buildRows :=
  idx.domainFilter_inner_eq 1 key probeRows buildRows rfl
    (EquiIndex.build_matches [0] buildRows) (by decide)

/-- The same holds for a semi join. -/
theorem semi_join_preserved :
    joinRows .semi key (idx.domainFilter [0] probeRows) buildRows =
      joinRows .semi key probeRows buildRows :=
  idx.domainFilter_semi_eq 1 key probeRows buildRows rfl
    (EquiIndex.build_matches [0] buildRows) (by decide)

/-! ## 4. The boundary: the pre-filter is UNSOUND for outer and anti joins -/

/-- Adversarial boundary witness: for a left outer join the pre-filter drops the
    unmatched outer rows `[3]` and `[.null]` that must instead be NULL-padded, so
    the pre-filtered plan produces a different table. Hence the Bloom/key-domain
    pre-filter must be *disabled* on the probe side of outer joins. -/
theorem outer_join_unsound :
    joinRows (.left 1) key (idx.domainFilter [0] probeRows) buildRows ≠
      joinRows (.left 1) key probeRows buildRows := by
  decide

/-- Analogous anti-join witness: the pre-filter removes the rows that the anti join
    is supposed to return. -/
theorem anti_join_unsound :
    joinRows .anti key (idx.domainFilter [0] probeRows) buildRows ≠
      joinRows .anti key probeRows buildRows := by
  decide

/-- Positive control: the unfiltered left outer join NULL-pads absent and NULL keys
    and preserves outer order and duplicates. -/
theorem outer_join_expected :
    joinRows (.left 1) key probeRows buildRows =
      [[1, 1], [1, 1], [1, 1], [1, 1], [3, .null], [.null, .null],
       [2, 2], [1, 1], [1, 1], [1, 1], [1, 1], [3, .null]] := by
  decide

/-- Positive control: the unfiltered anti join keeps the NULL key and the absent keys. -/
theorem anti_join_expected :
    joinRows .anti key probeRows buildRows = [[3], [.null], [3]] := by
  decide

/-! ## 5. The executor honours the boundary: pre-filter only under an index -/

/-- Executing a semi join through the production executor with a supplied index that
    matches the build side, after pre-filtering, still returns the exact semi join. -/
theorem exec_semi_with_index :
    execEquiJoin .semi (.indexLookup (extractEquiSpec 1 key)) (some idx) key
        probeRows buildRows =
      joinRows .semi key probeRows buildRows :=
  execEquiJoin_correct .semi 1 key probeRows buildRows (some idx)
    (fun i hi => by
      have hi' : i = idx := by simpa using hi
      subst hi'
      exact EquiIndex.build_matches [0] buildRows)
    (.indexLookup (extractEquiSpec 1 key))
    (by simp)

/-- Without a supplied index the same call falls back to the exact nested loop. -/
theorem exec_semi_no_index :
    execEquiJoin .semi (.indexLookup (extractEquiSpec 1 key)) none key
        probeRows buildRows =
      joinRows .semi key probeRows buildRows :=
  execEquiJoin_correct .semi 1 key probeRows buildRows none
    (fun i hi => by cases hi) (.indexLookup (extractEquiSpec 1 key)) (by simp)

/-! ## 6. Regression: the end-to-end contract through the actual optimizer -/

/-- A registered rule ID that this file disables is *not* our topic; we keep the
    optimizer in its identity configuration so the selected plan is the input plan
    and every assertion below is about real execution, not about rule selection. -/
private def req (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨[.join .semi key 0 1, .scan "l", .scan "r"], [0, 1, 0]⟩,
    sources := fun _ => some [.number],
    strategy,
    disabled := if enabled then [] else standardRules.map (·.id) }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def data : DB := fun name =>
  if name == "l" then probeRows else buildRows

/-- Independent expected tables for the three roots of the plan: the semi join
    output, the build side, and the semi join output again (repeated root). -/
private def expectedSemi : Table := [[1], [2], [1]]

/-- The optimizer's selected plan keeps the required root count and order, and the
    three roots evaluate to the independently written expected tables. -/
theorem regression (strategy : Strategy) (enabled : Bool) :
    match opt.optimize (req strategy enabled) with
    | none => False
    | some r =>
        r.plan.roots = [0, 1, 0] ∧
        r.execute data = [expectedSemi, buildRows, expectedSemi] ∧
        r.plan.validate (req strategy enabled).sources =
          some [[.number], [.number], [.number]] := by
  cases strategy with
  | exact => cases enabled <;> decide
  | bounded w => cases w <;> cases enabled <;> decide
  | hep n => cases n <;> cases enabled <;> decide
  | prepared b => cases enabled <;> decide
  | replay s => cases enabled <;> decide

#guard (opt.optimize (req .exact true)).isSome
#guard (opt.optimize (req (.bounded 1) true)).isSome
#guard (opt.optimize (req (.hep 1) true)).isSome
#guard (opt.optimize (req .exact false)).isSome

private def checkRun (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req strategy enabled) | return false
  return r.plan.roots == [0, 1, 0] &&
    r.execute data == [expectedSemi, buildRows, expectedSemi] &&
    r.plan.validate (req strategy enabled).sources ==
      some [[.number], [.number], [.number]] &&
    r.execute data (fun _ => none : IndexProvider → Execution) ==
      [expectedSemi, buildRows, expectedSemi]

#guard checkRun .exact true
#guard checkRun (.bounded 1) true
#guard checkRun (.hep 1) true
#guard checkRun .exact false

/-- The supplied-index execution path must agree with the default execution path
    for the same optimized plan (the pre-filter path is exact for semi joins). -/
private def checkSuppliedIndex : Bool := Id.run do
  let some r := opt.optimize (req .exact true) | return false
  let backend : Execution :=
    { index := fun t => some ⟨EquiIndex.build [0] t, EquiIndex.build_matches [0] t⟩ }
  return r.execute data backend == r.execute data

#guard checkSuppliedIndex

end SummonDB.Tests.Coverage.PhysBloomAutoindex
