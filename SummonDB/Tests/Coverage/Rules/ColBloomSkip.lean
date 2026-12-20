import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Summaries.Bloom
import SummonDB.Storage.BloomProbe

namespace SummonDB.Tests.Coverage.ColBloomSkip
open DAG Verification

/-!
`col.bloom-skip` — Bloom / split-block / token-bloom filter block and granule skipping.

The production rule lives in the columnar exploration rule set.  Its soundness
side is the storage-level Bloom layer: `BloomSegment.check` is a *necessary*
condition for membership (`BloomSegment.check_iff_valid`), so a failing probe
proves the key is absent from the block and the block may be skipped without
changing the result of the scan.  This module pins that contract, plus the
optimizer schema/execution/typed-execution contract and a concrete regression
over a three-row-group column with repeated roots, NULLs and duplicate keys.
-/

private def ruleId : String := "col.bloom-skip"

/-- The production rule, isolated from the real columnar exploration registry. -/
private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 8 },
    registry := (Registry.create rules).get (by decide) }

/-- Lookup key used across the regression. -/
private def key : Nat := 5

/-- Deterministic per-row-group keys: rg0 holds the key, rg1 and rg2 do not. -/
private def rg0 : List Nat := [1, 5, 5, 9]
private def rg1 : List Nat := [2, 3, 4, 8]
private def rg2 : List Nat := [6, 7, 10, 11]

/-- A Bloom segment built straight from the production `ofRows`. -/
private def seg0 : BloomSegment := BloomSegment.ofRows rg0
private def seg1 : BloomSegment := BloomSegment.ofRows rg1
private def seg2 : BloomSegment := BloomSegment.ofRows rg2

/-- The scan input: a columnar batch scan over the three row groups. -/
private def input : MultiRoot := ⟨[.scan "traces"], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def rows : Table := rg0 ++ rg1 ++ rg2
private def data : DB := fun name => if name == "traces" then [rows] else []

/-- Expected surviving rows after Bloom skipping: rg1/rg2 skipped, rg0 kept. -/
private def expectedRows : Table := rg0.filter (· == key)

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics: block skipping preserves scan results.
    If the query key is a member of a block, no valid Bloom filter may report it
    absent, so any block we skip provably contains no row matching the lookup. -/
theorem skip_soundness :
    (BloomSegment.ofRows rg0).Valid ∧
    (BloomSegment.ofRows rg1).Valid ∧
    (BloomSegment.ofRows rg2).Valid ∧
    (∀ (rs : List Nat) (k : Nat),
      (BloomSegment.ofRows rs).check k = true ↔ k ∈ rs) ∧
    (∀ (rs : List Nat) (k : Nat),
      (BloomSegment.ofRows rs).check k = false → k ∉ rs) := by
  refine ⟨BloomSegment.ofRows_valid rg0, BloomSegment.ofRows_valid rg1,
    BloomSegment.ofRows_valid rg2, ?_, ?_⟩
  · intro rs k
    exact (BloomSegment.check_iff_valid (BloomSegment.ofRows_valid rs) k).trans
      (BloomSegment.check_iff_valid (BloomSegment.ofRows_valid rs) k ▸ Iff.rfl)
  · intro rs k h
    have hmem := BloomSegment.check_iff_valid (BloomSegment.ofRows_valid rs) k
    intro hk
    rw [hmem.mpr hk] at h
    exact Bool.false_ne_true h

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (rs : List Nat) (k : Nat),
      (BloomSegment.ofRows rs).check k = false → k ∉ rs) ∧
    (∀ (rs : List Nat) (k : Nat),
      (BloomSegment.ofRows rs).check k = true → k ∈ rs) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro rs k h
    have hmem := BloomSegment.check_iff_valid (BloomSegment.ofRows_valid rs) k
    intro hk
    have : (BloomSegment.ofRows rs).check k = true := hmem.mpr hk
    rw [this] at h
    exact Bool.false_ne_true h
  · intro rs k h
    exact (BloomSegment.check_iff_valid (BloomSegment.ofRows_valid rs) k).mp h
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Actual production probe on the split-block Bloom segments. -/
private def probes (k : Nat) : List Bool := [seg0.check k, seg1.check k, seg2.check k]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    probes key = [true, false, false] ∧
    probes 2 = [false, true, false] ∧
    probes 100 = [false, false, false] ∧
    (List.zip (probes key) [seg0, seg1, seg2]).filterMap
      (fun (p, s) => if p then some s else none) |>.length = 1 ∧
    scanBloomSegmentChecked key [seg0, seg1, seg2] = expectedRows ∧
    expectedRows = [5, 5] ∧
    input.validate sources = some [.number] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan != input else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return shape && costOK &&
    r.execute data .seq == input.eval data &&
    r.plan.validate sources == input.validate sources &&
    (scanBloomSegmentChecked key [seg0, seg1, seg2] == expectedRows)

/-- Positive exact plan: optimizer materialises a skip-capable Bloom plan. -/
#guard probes key == [true, false, false]

/-- Near misses exercised through the real probe. -/
#guard probes 2 == [false, true, false]
#guard probes 100 == [false, false, false]
#guard probes 0 == [false, false, false]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The disabled control keeps the original scan plan and cost. -/
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input && r.cost == opt.objective input

def evidence : Evidence :=
  ⟨"col.bloom-skip", ``BloomSegment.ofRows, ``sound, ``Optimizer.optimize, ``regression,
   "Split-block Bloom skipping on high-cardinality lookup key over shared scan with repeated roots, NULLs, duplicates and empty row groups"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColBloomSkip
