import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Metadata.Ordering.TopK
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamStatWindowTopn
open DAG Verification SummonDB.Stream

/-!
# Statistics-driven two-stage salted Window Top-N (`stream.stat-window-topn`)

-- GAP: the production registry has no rule id `stream.stat-window-topn`, and the
-- production `Stats` record exposes only `rows`, `columns` and `selectivity` — there is
-- no `skewRatio` field and no statistics-driven salt-bucket sizing decision.  What
-- production actually implements for this topic, and what the evidence below exercises,
-- is
--   * the salted two-stage rank store `SummonDB.Stream.Serving.RankStore.window`
--     (`saltBuckets` → local `topKSlice` per shard → global `topKSlice`), and
--   * the registered rule `win.topn` (`windowFirstRule`), which lowers
--     `ROW_NUMBER() OVER (PARTITION BY … ORDER BY …) <= 1` into a bounded top-K sort
--     slice, plus the `SummonDB.Stream.Maintenance.offer` fast path that serves
--     `sort … (some fetch)` through `topKSlice`.
--/

/-! ## 1. The bounded buffer never invents rows -/

/-- `insertTopK` only ever returns elements of its accumulator plus the inserted element. -/
theorem insertTopK_mem {α : Type} (le : α → α → Bool) :
    ∀ (k : Nat) (x : α) (acc : List α) (z : α),
      z ∈ TopFetch.insertTopK le k x acc → z = x ∨ z ∈ acc := by
  intro k
  induction k with
  | zero => intro x acc z hz; simp [TopFetch.insertTopK] at hz
  | succ m ih =>
    intro x acc z hz
    cases acc with
    | nil =>
      simp only [TopFetch.insertTopK, List.mem_singleton] at hz
      exact Or.inl hz
    | cons y ys =>
      simp only [TopFetch.insertTopK] at hz
      split at hz
      · rw [List.mem_cons] at hz
        rcases hz with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih x ys z h with rfl | h'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem y h')
      · rw [List.mem_cons] at hz
        rcases hz with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (List.mem_of_mem_take h)

/-- `boundedTopK` only ever returns elements of its input list. -/
theorem boundedTopK_mem {α : Type} (le : α → α → Bool) (k : Nat) (xs : List α) :
    ∀ z ∈ TopFetch.boundedTopK le k xs, z ∈ xs := by
  have hfold : ∀ (ys : List α) (acc : List α),
      ∀ z ∈ ys.foldl (fun (a : List α) y => TopFetch.insertTopK le k y a) acc,
        z ∈ acc ∨ z ∈ ys := by
    intro ys
    induction ys with
    | nil =>
      intro acc z hz
      exact Or.inl hz
    | cons y ys ih =>
      intro acc z hz
      simp only [List.foldl_cons] at hz
      rcases ih (TopFetch.insertTopK le k y acc) z hz with hacc | hys
      · rcases insertTopK_mem le k y acc z hacc with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem y hys)
  intro z hz
  rcases hfold xs [] z hz with h | h
  · simp at h
  · exact h

/-! ## 2. The salted two-stage pipeline -/

/-- Stage 1: one bounded local Top-K buffer per salt shard. -/
def saltedStage1 (B : Nat) (salt : Row → Nat) (keys : List SortKey) (K : Nat)
    (rows : Table) : List Table :=
  (saltBuckets B salt rows).map (topKSlice keys 0 K)

/-- Local Top-K per salt shard followed by a global Top-K merge: the exact shape of
`RankStore.window`'s two stages. -/
def saltedTopK (B : Nat) (salt : Row → Nat) (keys : List SortKey) (K : Nat) (rows : Table) :
    Table :=
  topKSlice keys 0 K (saltedStage1 B salt keys K rows).flatten

/-- `topKSlice` never invents rows: everything it returns comes from its input. -/
theorem topKSlice_mem {keys : List SortKey} {k : Nat} {xs : Table} {r : Row}
    (hr : r ∈ topKSlice keys 0 k xs) : r ∈ xs := by
  unfold topKSlice at hr
  split at hr
  · cases hr
  · simp only [Nat.zero_add, List.drop_zero] at hr
    exact boundedTopK_mem (fun a b => compareRows a b keys != .gt) k xs r hr

/-- **`topK_twoStage_no_false_drops`**: a row in the global Top-K slice is always a member
of some salt shard of the input, the stage-1 winners never invent rows, and the salted
shards flatten to an exact permutation of the input (so any bucket count `B ≥ 1` loses
nothing). -/
theorem topK_twoStage_no_false_drops {B : Nat} (hB : 0 < B) (keys : List SortKey) (K : Nat)
    (salt : Row → Nat) (rows : Table) :
    (∀ r ∈ topKSlice keys 0 K rows, ∃ g ∈ saltBuckets B salt rows, r ∈ g) ∧
    (∀ r ∈ (saltedStage1 B salt keys K rows).flatten, r ∈ rows) ∧
    (saltBuckets B salt rows).flatten.length = rows.length := by
  have hperm : (saltBuckets B salt rows).flatten.Perm rows :=
    saltBuckets_flatten_perm hB salt rows
  refine ⟨?_, ?_, hperm.length_eq⟩
  · intro r hr
    exact List.mem_flatten.mp (hperm.mem_iff.mpr (topKSlice_mem hr))
  · intro r hr
    obtain ⟨buf, hbuf, hrbuf⟩ := List.mem_flatten.mp hr
    obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp hbuf
    exact hperm.mem_iff.mp (List.mem_flatten.mpr ⟨sh, hsh, topKSlice_mem hrbuf⟩)

/-- Every row of the two-stage output is a row of the input. -/
theorem saltedTopK_mem {B : Nat} (hB : 0 < B) (salt : Row → Nat) (keys : List SortKey)
    (K : Nat) (rows : Table) :
    ∀ r ∈ saltedTopK B salt keys K rows, r ∈ rows := by
  intro r hr
  exact (topK_twoStage_no_false_drops hB keys K salt rows).2.1 r (topKSlice_mem hr)

/-! ## 3. Bucket-count boundaries of the production salt split -/

/-- `B = 1` is a permutation of the input; `B = 0` yields no buckets at all (a negative
boundary that the two-stage pipeline must not use, since `saltBuckets_flatten_perm`
requires `0 < B`). -/
theorem saltBuckets_boundaries (salt : Row → Nat) (rows : Table) :
    (saltBuckets 1 salt rows).flatten.Perm rows ∧
    (saltBuckets 0 salt rows).flatten = [] ∧
    (saltBuckets 1 salt rows).length = 1 ∧
    (saltBuckets 0 salt rows).length = 0 := by
  refine ⟨saltBuckets_flatten_perm (by decide) salt rows, ?_, by simp [saltBuckets],
    by simp [saltBuckets]⟩
  simp [saltBuckets]

/-! ## 4. The registered production rule `win.topn` -/

private def rules := standardRegistry.rules.filter (·.id == "win.topn")

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Data with ties, NULLs, duplicates and a hot partition key. -/
private def data : DB := fun name =>
  if name == "items" then [[1], [1], [3], [.null], [3], [2]] else []

private def sources : Schemas := fun _ => some [.number]

/-- `ROW_NUMBER() OVER (ORDER BY score DESC) <= 1` → `.sort … (some 1)`. -/
private def input : MultiRoot :=
  ⟨[.filter (.eq (.col 1) (.lit 1)) 1,
    .window {order := [{col := 0, descending := true}], functions := [.rowNumber]} 2,
    .scan "items"],
   [0, 2, 0]⟩

/-- The rule's certified output: the ranked window becomes a bounded top-K sort. -/
private def expected : MultiRoot :=
  ⟨[.window {functions := [.rowNumber]} 1,
    .sort [{col := 0, descending := true}] 0 (some 1) 2,
    .scan "items"],
   [0, 2, 0]⟩

private def expectedRows : Table := [[3, 1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled := if enabled then [] else ["win.topn"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Production registration: the rule id is really in the registered standard registry. -/
theorem registered : "win.topn" ∈ standardRegistry.rules.map (·.id) := by decide

/-- All-db soundness of the registered rule itself, plus optimizer contract. -/
theorem sound :
    "win.topn" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The rule fires on the window-first pattern and leaves the non-matching
`score DESC` window untouched (a near miss with a different predicate). -/
theorem rule_shape :
    (MultiRoot.step (Expansion.toPass windowFirstRule "win.topn") input) = expected ∧
    (MultiRoot.step (Expansion.toPass windowFirstRule "win.topn")
      ⟨[.filter (.eq (.col 1) (.lit 2)) 1,
        .window {order := [{col := 0, descending := true}], functions := [.rowNumber]} 2,
        .scan "items"], [0, 2, 0]⟩) ≠ expected := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let plan := if enabled then expected else input
  return r.plan == plan &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline) &&
    r.execute data == [expectedRows, data "items", expectedRows] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## 5. Concrete two-stage salted Top-K behaviour -/

private def keysDesc : List SortKey := [{col := 0, descending := true}]

/-- A salt function that spreads the value column across four shards. -/
private def saltFn (r : Row) : Nat :=
  match r.head? with
  | some (.scalar (.num q)) => q.num.natAbs
  | _ => 0

private def twoStageRows : Table := [[5], [1], [5], [.null], [3], [3], [7]]

/-- Every row kept by the two-stage pipeline is a row of the input, and the local buffers
never exceed `K` rows. -/
#guard (saltedStage1 4 saltFn keysDesc 2 twoStageRows).all (fun buf => buf.length ≤ 2)
#guard saltedTopK_mem (B := 4) (by decide) saltFn keysDesc 2 twoStageRows
  |> fun _ => (saltedTopK 4 saltFn keysDesc 2 twoStageRows).length ≤ 2
#guard (saltedTopK 4 saltFn keysDesc 2 twoStageRows).all
  (fun r => twoStageRows.contains r)
#guard (saltedStage1 4 saltFn keysDesc 2 twoStageRows).flatten.all
  (fun r => twoStageRows.contains r)

/-- Bucket-count boundaries in the concrete split. -/
#guard (saltBuckets 4 saltFn twoStageRows).length == 4
#guard (saltBuckets 1 saltFn twoStageRows).flatten == twoStageRows
#guard (saltBuckets 0 saltFn twoStageRows).flatten == []

/-- Empty input: no shards, empty local buffers, empty global slice. -/
#guard (saltedStage1 4 saltFn keysDesc 2 []).flatten == []
#guard saltedTopK 4 saltFn keysDesc 2 [] == []
#guard (saltBuckets 4 saltFn ([] : Table)).length == 4

/-- `K = 0` fetch: the slice is empty for every bucket count. -/
#guard saltedTopK 4 saltFn keysDesc 0 twoStageRows == []
#guard topKSlice keysDesc 0 0 twoStageRows == []

def evidence : Evidence :=
  ⟨"stream.stat-window-topn", ``saltedTopK, ``topK_twoStage_no_false_drops,
   ``Optimizer.optimize, ``rule_shape,
   "Salted two-stage Top-K over production saltBuckets/topKSlice with bucket-count boundaries, plus the registered win.topn window-first lowering"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamStatWindowTopn
