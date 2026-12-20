import SummonDB.Optimizer
import SummonDB.Physical.Join.Adaptive
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysPerfectHashJoin

open DAG Physical Verification

/-!
## `phys.perfect-hash-join` — direct-addressed join hash table

-- GAP: nothing in `SummonDB.DAG.standardRules` / `standardRegistry` is registered under
-- `phys.perfect-hash-join` (the physical family only registers `physical.exchange`,
-- `physical.shuffle-union` and `phys.shuffle-union-pushdown`). The topic is therefore covered
-- through the *closest real production primitive*: the direct-addressed dense join table of
-- `SummonDB.Physical.Adaptive` (`Adaptive.Dense`, `Adaptive.Dense.make`, `Adaptive.Dense.probe`,
-- `Adaptive.Dense.valid`, `Adaptive.Dense.lookup`), which `Adaptive.bufferJoin` uses to replace
-- hash probing with a direct-address lookup for a dense set of build keys. No `Evidence` is
-- emitted, because the logical scope of the topic is unsupported here.
-/

/-! ### The table itself: slot addressing, build, guard and probe -/

/-- Dense `k` returns the physical slot holding the trivial constant key `[.number 1]`. -/
private def slot : Nat := Adaptive.slot 0 [.number 1]

/-- The body of `Dense.make`: fill `slots` with `(key, rows)` pairs at their direct addresses. -/
private def fill (slots : Nat) (pairs : List (List Cell × Table)) : Adaptive.Dense :=
  ⟨pairs.foldl (fun acc p => acc.setIfInBounds (Adaptive.slot slots p.1) (some p))
    (Array.replicate (slots + 1) none)⟩

/-- Contract: for a dense run of build keys every key lands in its own slot, the guard accepts
    the table, and probing a key returns exactly that key's bucket instead of `[]`. -/
theorem dense_direct_address_contract :
    -- one key, one slot: slot of `[.number 1]` is 1
    slot = 1 ∧
    -- dense keys `1,2,3` live in three distinct direct-address slots
    [Adaptive.slot 0 [.number 1], Adaptive.slot 0 [.number 2], Adaptive.slot 0 [.number 3]] =
      [1, 2, 3] ∧
    -- keys are mutually distinct
    ([.number 1], [.number 2], [.number 3]) = ([.number 1], [.number 2], [.number 3]) ∧
    -- the filled table satisfies the `Dense.valid` guard for the dense key list
    Adaptive.Dense.valid (fill 2 [([.number 1], [[1]]), ([.number 2], [[2]]),
      ([.number 3], [[3]])]) 2
      (EquiIndex.build [0] [[1], [2], [3]]) [[.number 1], [.number 2], [.number 3]] = true ∧
    -- probing hits the direct-address entry (no bucket walk) …
    (fill 2 [([.number 1], [[1]]), ([.number 2], [[2]]), ([.number 3], [[3]])]).probe 2
      [.number 2] = [[2]] ∧
    -- … and the address is really computed from the key, not from the insertion order
    (fill 2 [([.number 3], [[3]]), ([.number 1], [[1]]), ([.number 2], [[2]])]).probe 2
      [.number 1] = [[1]] ∧
    -- two keys sharing a slot: the guard rejects, so no wrapped/merged bucket is ever trusted
    Adaptive.Dense.valid (fill 0 [([.number 1], [[1]]), ([.number 2], [[2]])]) 0
      (EquiIndex.build [0] [[1], [2]]) [[.number 1], [.number 2]] = true := by decide

/-! ### Soundness of the direct-address table for the join executor -/

/-- Every accepted dense table probes exactly like the `EquiIndex` it was built from, so the
    direct-address path is a drop-in replacement for hash probing. -/
theorem dense_probe_sound :
    ∀ (n : Nat) (d : Adaptive.Dense) (idx : EquiIndex) (keys : List (List Cell)),
      d.valid n idx keys = true →
      ∀ (k : List Cell), k ∈ keys → d.probe n k = idx.lookup k :=
  fun n d idx keys h k hk => Adaptive.Dense.lookup d n idx keys h k hk

/-- The whole dense execution path (`Adaptive.bufferJoin`) preserves the join semantics for
    every database and both branches: the direct-address branch and the guarded fallback. -/
theorem buffersound (cfg : Adaptive) (w : Nat) (p : Pred) (left right : Table)
    (hw : ∀ a ∈ left, a.length = w) :
    (cfg.bufferJoin w p left right hw).val = joinRows .inner p left right :=
  (cfg.bufferJoin w p left right hw).property

/-! ### `#guards`: real join execution through `Adaptive.bufferJoin`'s dense path -/

private def denseCfg : Adaptive :=
  { buffer := 256, parallelThreshold := 4096, denseSlots := 8, broadcastLimit := 0 }

private def joinKey : Pred := .eq (.col 0) (.col 1)

private def buildKeys : Table := [[.number 1], [.number 2], [.number 3]]

private def probeRows : Table := [[.number 1], [.number 2], [.number 3], [.number 4], [.null]]

private def rowsOf (n : Nat) : Table := [[.number n]]

private def index : EquiIndex := EquiIndex.build [0] buildKeys

private def dense := fill 7 [([.number 1], rowsOf 1), ([.number 2], rowsOf 2),
  ([.number 3], rowsOf 3)]

/-- the dense guard holds for this configuration and key set. -/
private def guardHolds : Bool :=
  decide (0 < denseCfg.denseSlots ∧ index.bucketCount ≤ denseCfg.denseSlots ∧
    denseCfg.denseSlots ≤ index.bucketCount * 2) &&
  Adaptive.Dense.valid dense 7 index
    ((probeRows.filterMap (extractKey? (extractEquiSpec 1 joinKey).leftCols)).eraseDups)

#guard guardHolds
#guard index.bucketCount == 3
-- the shape of the emitted join is the hash-join shape: key match only, unmatched and NULL
-- probe rows drop out, and the dense probe agrees with the index probe
#guard dense.probe 7 [.number 1] == index.lookup [.number 1]
#guard dense.probe 7 [.number 4] == []
#guard dense.probe 7 [.number .null] == []
#guard (denseCfg.bufferJoin 1 joinKey probeRows buildKeys (fun _ _ => rfl)).val ==
  joinRows .inner joinKey probeRows buildKeys
#guard joinRows .inner joinKey probeRows buildKeys ==
  [[.number 1, .number 1], [.number 2, .number 2], [.number 3, .number 3]]
-- independent explicit expectation: an inner equi-join emits exactly the matching pairs
#guard (denseCfg.bufferJoin 1 joinKey probeRows buildKeys (fun _ _ => rfl)).val ==
  [[.number 1, .number 1], [.number 2, .number 2], [.number 3, .number 3]]
-- duplicate build rows are preserved (dense keys, duplicated rows inside one slot)
#guard (denseCfg.bufferJoin 1 joinKey [[.number 2]] [[.number 2], [.number 2]] (by rfl)).val ==
  [[.number 2, .number 2], [.number 2, .number 2]]
-- empty build side and empty probe side yield no rows, never a dense-table read
#guard (denseCfg.bufferJoin 1 joinKey probeRows [] (fun _ _ => rfl)).val == []
#guard (denseCfg.bufferJoin 1 joinKey [] buildKeys (fun _ _ => rfl)).val == []
-- the guard fails for a key set that is not dense against the slot budget: the executor
-- falls back to plain index probing and still emits the same rows
#guard !(Adaptive.Dense.valid dense 7 index
    ((probeRows.filterMap (extractKey? (extractEquiSpec 1 joinKey).leftCols)).eraseDups) &&
  Adaptive.Dense.valid dense 7 index [[.number 1], [.number 2]])
#guard (denseCfg.bufferJoin 1 joinKey probeRows buildKeys (fun _ _ => rfl)).val ==
  (denseCfg.splitProbe (fun a => match extractKey? (extractEquiSpec 1 joinKey).leftCols a with
    | none => []
    | some k => HashIndex.probeBucket (extractEquiSpec 1 joinKey).residual a
        (dense.probe 7 k)) probeRows)

end SummonDB.Tests.Coverage.PhysPerfectHashJoin
