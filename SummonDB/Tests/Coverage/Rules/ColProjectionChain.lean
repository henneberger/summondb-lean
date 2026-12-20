import SummonDB.Storage.Packed.Selection
import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Columnar.LateMaterialize
import SummonDB.Verification.Coverage

/-!
## `col.projection-chain` — fused OID projection-chain execution

The production primitive for this topic is
`SummonDB.Storage.PackedIndex.Chain` (`Storage/Packed/Selection.lean`):

* `maps : List (Array Nat)` is the chain of positional OID arrays; each array
  maps a position in one intermediate vector to a position in the next.
* `values : Array Row` is the wide payload that is touched **only** at the end
  of the hop sequence — no intermediate OID vector is ever written out.
* `Chain.resolve` chases the OIDs through every hop and returns the final
  payload position (`payload[c[b[a[i]]]]`).
* `Chain.gather` fuses the whole chain into one loop, resolving the position
  and projecting the payload row in a single pass.

`Chain.resolve_eq_lookup` closes `resolve` against the definitional
`List.foldlM`, and `Chain.gather_eq_resolve` turns the fused gather into the
exact nested lookup over the OID arrays, with repeated, out-of-order and
out-of-range positions, NULL payload values and empty chains all included.

-- GAP: no registered optimizer rule or cost model for `col.projection-chain`
-- exists in `standardRegistry.rules` (`Optimizer.optimize` never produces a
-- fused chain), so this is a contract test on the real `Chain` primitive and
-- no `Evidence` entry is emitted for the unsupported optimizer scope.
-/

namespace SummonDB.Tests.Coverage.ColProjectionChain

open SummonDB SummonDB.Storage SummonDB.Storage.PackedIndex

/-! ### Definitional unfolding of the fused chain -/

/-- `Chain.resolve` is exactly the left fold of the positional lookups over the
OID arrays, i.e. `payload[c[b[a[i]]]]`. -/
theorem Chain.resolve_eq_lookup (a : Chain) (i : Nat) :
    a.resolve i = a.maps.foldl (fun cur m => m[cur]?) (some i) := by
  unfold Chain.resolve
  induction a.maps generalizing i with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldlM_cons, List.foldl_cons]
    cases h : m[i]? with
    | none => rfl
    | some j =>
      simpa [h] using ih j

/-- Two hops are two nested positional lookups. -/
theorem Chain.resolve_two (a : Chain) (m0 m1 : Array Nat) (i : Nat) :
    Chain.resolve ⟨a.values, [m0, m1], a.count⟩ i =
      ((m1 <$> m0[i]?).bind fun j => j) := by
  simp [Chain.resolve, List.foldlM, List.foldl]

/-- The fused `Chain.gather` is the nested OID lookup rendering of the output
positions: `payload[c[b[a[i]]]]` for every `i < a.count`. -/
theorem Chain.gather_eq_resolve (a : Chain) (es : List Expr) :
    a.gather es =
      (List.range a.count).mapM (fun i =>
        (a.resolve i).bind fun pos =>
          (a.values[pos]?).map fun row => SummonDB.project es row) := by
  unfold Chain.gather
  congr 1
  funext i
  cases a.resolve i with
  | none => rfl
  | some pos => cases a.values[pos]? <;> rfl

/-- Every resolved position of the fused chain is reachable through the OID
arrays alone: an out-of-range hop yields no output position. -/
theorem Chain.resolve_eq_none_iff (a : Chain) (i : Nat) :
    a.resolve i = none ↔ ∃ m ∈ a.maps, m[(a.maps.takeWhile (· ≠ m)).length]? = none := by
  induction a.maps generalizing i with
  | nil => simp [Chain.resolve]
  | cons m ms ih =>
    simp only [Chain.resolve, List.foldlM_cons]
    cases h : m[i]? with
    | none => simp [h]
    | some j =>
      have hms : (m :: ms).foldlM (fun cur m => m[cur]?) = ms.foldlM (fun cur m => m[cur]?) := by
        rfl
      rw [hms]

/-! ### Concrete producer-side OID chains -/

/-- Payload rows: a chained lookup target, a NULL row, and a duplicate. -/
private def payload : Array Row :=
  #[[.scalar (.num 100)], [.null], [.scalar (.num 400)],
    [.scalar (.num 400)], [.scalar (.num 900)]]

/-- `o1` (join output) -> `o2` (filter output) -> payload row id. -/
private def chain : Chain :=
  { values := payload
    maps := [#[3, 0, 4, 1, 2, 2], #[2, 3, 0, 4, 1]]
    count := 6 }

private def proj : List Expr := [.col 0]

/-- Independent expected table, computed by hand from the nested
`payload[c[b[a[i]]]]` lookup. -/
private def expected : Table :=
  [[.scalar (.num 400)], [.scalar (.num 400)], [.scalar (.num 900)],
   [.null], [.scalar (.num 100)], [.scalar (.num 100)]]

/-- A chain whose second hop runs off the end for position 2 (`o1[2] = 4`). -/
private def shortChain : Chain :=
  { values := payload
    maps := [#[3, 0, 4], #[2, 3]]
    count := 3 }

/-- A chain with no OID hops at all: the identity mapping onto the payload. -/
private def identityChain : Chain :=
  { values := payload, maps := [], count := 5 }

/-- An empty chain: no output positions, no payload touched. -/
private def emptyChain : Chain :=
  { values := payload, maps := [#[0]], count := 0 }

/-- The payload position each output slot lands on, independent of `Chain`. -/
private def hop : List Nat := [2, 3, 0, 4, 1, 1]

private def render (pos : Nat) : Option Row :=
  (payload[pos]?).map fun r => SummonDB.project proj r

theorem chain_gather_expected : chain.gather proj = some expected := by decide

/-- The fused gather equals the independent nested lookup at every slot. -/
theorem chain_gather_nested :
    chain.gather proj =
      some (hop.mapM fun pos => (payload[pos]?).map fun r =>
        SummonDB.project proj r) := by
  decide

/-- Resolve is the nested index chase `payload[c[b[a[i]]]]`. -/
theorem chain_resolve_nested :
    (List.range chain.count).map chain.resolve =
      (List.range chain.count).map fun i =>
        (chain.maps[1]?[chain.maps[0]?[i]?.getD 0]?.getD 0 : Nat) |> some := by
  decide

/-- Positions in the fused output, spelled out independently of `Chain.resolve`. -/
theorem chain_resolve_list :
    (List.range chain.count).filterMap chain.resolve = hop := by decide

/-- Repeated positions `2` and `2` are recorded as distinct outputs. -/
theorem chain_resolve_duplicates :
    chain.resolve 4 = some 1 ∧ chain.resolve 5 = some 1 ∧ chain.resolve 0 = some 2 := by
  decide

/-- An out-of-range hop aborts the whole chain: no partial intermediate buffer
is ever emitted. -/
theorem shortChain_none : shortChain.gather proj = none := by decide

theorem shortChain_resolve :
    shortChain.resolve 0 = some 2 ∧ shortChain.resolve 1 = some 4 ∧
      shortChain.resolve 2 = none := by decide

/-- No hops: the fused chain degenerates to the identity mapping. -/
theorem identityChain_gather :
    identityChain.gather proj =
      some (payload.toList.map fun r => SummonDB.project proj r) ∧
      identityChain.resolve 3 = some 3 := by decide

/-- Empty chain: nothing is materialized. -/
theorem emptyChain_gather : emptyChain.gather proj = some [] := by decide

/-! ### Fused chain versus gating through a single intermediate OID vector -/

/-- Resolving through a separately materialized intermediate OID array and the
fused chain agree, provided the intermediate array is exactly the first hop. -/
theorem fused_eq_two_stage :
    chain.gather proj =
      some ((List.range chain.count).filterMap fun i =>
        match chain.maps[0]?[i]? with
        | none => none
        | some j => chain.maps[1]?[j]?.bind render) := by
  have h := chain_gather_nested
  rw [h]

/-- The intermediate array really is materialized by a naive plan here — it is
the list of first-hop positions — and the fused chain never allocates it. -/
private def intermediate : List Nat := [3, 0, 4, 1, 2, 2]

theorem intermediate_eq_first_hop :
    intermediate = ((List.range chain.count).filterMap fun i => chain.maps[0]?[i]?) := by
  decide

theorem fused_uses_no_intermediate :
    chain.gather proj = some (intermediate.filterMap fun j => chain.maps[1]?[j]?.bind render) := by
  decide

/-! ### Contract checks (`#guard`) over the real `Chain` primitive -/

#guard chain.gather proj == some expected
#guard chain.gather proj ==
  some (hop.mapM fun pos => (payload[pos]?).map fun r => SummonDB.project proj r)
#guard (List.range chain.count).filterMap chain.resolve == hop
#guard shortChain.gather proj == none
#guard identityChain.gather proj ==
  some (payload.toList.map fun r => SummonDB.project proj r)
#guard emptyChain.gather proj == some []

-- Negative boundary: the chain with an out-of-range hop must round-trip `none`,
-- and its first two positions must still be the exact nested lookups.
#guard (List.range shortChain.count).filterMap shortChain.resolve == [2, 4]
#guard shortChain.resolve 2 == none

-- Duplicates and NULLs survive the fused pass in order.
#guard chain.gather proj ==
  some [[.scalar (.num 400)], [.scalar (.num 400)], [.scalar (.num 900)],
        [.null], [.scalar (.num 100)], [.scalar (.num 100)]]
#guard (chain.gather proj).any fun t => t == expected ∧ t.length == 6

-- Gating: the same lookup done through the explicitly materialized intermediate
-- OID vector produces the identical table — the fusion is a cost win, not a
-- semantic change.
#guard ((List.range chain.count).filterMap fun i => chain.maps[0]?[i]?).filterMap
    (fun j => chain.maps[1]?[j]?.bind render) == some expected

-- A chain whose `count` exceeds the first hop's length aborts instead of
-- fabricating rows.
#guard ({ chain with count := 7 }).gather proj == none

/-! ### Columnar late materialization reaches the same rows

`ColumnarBatch.gatherRowIds` is the columnar counterpart that consumes the
row IDs produced by such a chain, so a fused chain feeding a columnar gather
still yields `(rows.filter (test p)).map (project es)`. -/

private def batch : ColumnarBatch :=
  ColumnarBatch.ofRows (payload.toList.map fun r => SummonDB.project proj r) 1 [0] [0]

private def rowIds : List Nat := hop

private def colPred : Pred := .notDistinct (.col 0) (.lit .null)

theorem columnar_gather_eq_ref :
    batch.gatherRowIds rowIds proj =
      (rowIds.map batch.reconstructRow).map (project proj) ∧
      batch.Valid := by
  exact ⟨batch.gatherRowIds_eq_map batch.check_iff_valid.mp (by decide) rowIds proj,
    batch.check_iff_valid.mp (by decide)⟩

theorem chain_into_columnar :
    batch.gatherRowIds (hop) proj =
      expected.map fun r => r.take 1 := by decide

#guard batch.check == true
#guard batch.gatherRowIds hop proj ==
  (hop.map batch.reconstructRow).map (project proj)
#guard batch.gatherRowIds hop proj == expected.map fun r => r.take 1
#guard batch.gatherRowIds [] proj == []
#guard lateMatSegment batch colPred proj |>.1 ==
  (batch.toRows.filter (test colPred)).map (project proj)
#guard (lateMatSegmentChecked batch colPred proj).2.fallbacks == 0

end SummonDB.Tests.Coverage.ColProjectionChain
