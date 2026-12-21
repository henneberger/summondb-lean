import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import SummonDB.Semantics.Aggregates
import SummonDB.Semantics.Evaluation
import SummonDB.Cost.Pricing.Weights

namespace SummonDB.Physical

/-!
## Streaming Ordered Aggregation and Direct-Hash Aggregation

Covers:
- Ordered / streaming grouped aggregation (`streamGrouping`) operating in a single linear
  pass over key-contiguous runs with O(1) working-set memory and zero blocking startup.
- Exact refinement `streamGrouping_eq_run` proving exact equality with `Grouping.run`
  (preserving exact group order, duplicate semantics, and NULL keys) whenever input is
  `KeyContiguous`.
- Runtime contiguity verification (`keyContiguousCheck`) and verified fallback to
  `Grouping.run` (`execGrouping_correct`).
- Resource model `aggResources` and cost-based `selectAggAlgo` with optimality theorem.
- Instrumented `AggMetrics` separating rows scanned, groups emitted, and fallback usage.
-/

private theorem span_snd_length_le (p : Row → Bool) (rs : Table) :
    (rs.span p).2.length ≤ rs.length := by
  rw [List.span_eq_takeWhile_dropWhile]
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    simp only [List.dropWhile_cons]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.le_refl _

private theorem span_fst_all_eq (keyOf : Row → Row) (k : Row) (rs : Table) :
    ∀ x ∈ (rs.span (fun x => keyOf x == k)).1, keyOf x = k := by
  rw [List.span_eq_takeWhile_dropWhile]
  induction rs with
  | nil => intro x hx; simp at hx
  | cons r rs ih =>
    intro x hx
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact eq_of_beq h
      · exact ih x hx'
    · simp at hx

private theorem span_append (p : Row → Bool) (rs : Table) :
    (rs.span p).1 ++ (rs.span p).2 = rs := by
  rw [List.span_eq_takeWhile_dropWhile]
  exact List.takeWhile_append_dropWhile

/-- Split a table into contiguous runs sharing the same projected grouping key. -/
def groupRuns (keyOf : Row → Row) : Table → List (Row × Table)
  | [] => []
  | r :: rs =>
    let k := keyOf r
    let sp := rs.span (fun x => keyOf x == k)
    (k, r :: sp.1) :: groupRuns keyOf sp.2
termination_by t => t.length
decreasing_by
  have hle := span_snd_length_le (fun x => keyOf x == keyOf r) rs
  simp only [List.length_cons]
  omega

/-- Semantic precondition for streaming aggregation: once a key run ends, that key never
    reappears in the remainder of the table. -/
def KeyContiguous (keyOf : Row → Row) : Table → Prop
  | [] => True
  | r :: rs =>
    let k := keyOf r
    let rest := (rs.span (fun x => keyOf x == k)).2
    (∀ x ∈ rest, keyOf x ≠ k) ∧ KeyContiguous keyOf rest
termination_by t => t.length
decreasing_by
  have hle := span_snd_length_le (fun x => keyOf x == keyOf r) rs
  simp only [List.length_cons]
  omega

/-- Computable runtime check for `KeyContiguous`. -/
def keyContiguousCheck (keyOf : Row → Row) : Table → Bool
  | [] => true
  | r :: rs =>
    let k := keyOf r
    let rest := (rs.span (fun x => keyOf x == k)).2
    rest.all (fun x => keyOf x != k) && keyContiguousCheck keyOf rest
termination_by t => t.length
decreasing_by
  have hle := span_snd_length_le (fun x => keyOf x == keyOf r) rs
  simp only [List.length_cons]
  omega

theorem keyContiguousCheck_iff (keyOf : Row → Row) :
    ∀ t : Table, keyContiguousCheck keyOf t = true ↔ KeyContiguous keyOf t
  | [] => by simp [keyContiguousCheck, KeyContiguous]
  | r :: rs => by
    unfold keyContiguousCheck KeyContiguous
    rw [Bool.and_eq_true, List.all_eq_true]
    have ih := keyContiguousCheck_iff keyOf (rs.span (fun x => keyOf x == keyOf r)).2
    rw [ih]
    constructor
    · rintro ⟨hall, hrest⟩
      refine ⟨fun x hx => ?_, hrest⟩
      exact bne_iff_ne.mp (hall x hx)
    · rintro ⟨hall, hrest⟩
      refine ⟨fun x hx => ?_, hrest⟩
      exact bne_iff_ne.mpr (hall x hx)
termination_by t => t.length
decreasing_by
  have hle := span_snd_length_le (fun x => keyOf x == keyOf r) rs
  simp only [List.length_cons]
  omega

private theorem eraseDups_loop_append_right (k : Row) :
    ∀ (xs acc : List Row), k ∉ xs → k ∉ acc →
      List.eraseDups.loop xs (acc ++ [k]) = k :: List.eraseDups.loop xs acc
  | [], acc, _, _ => by
    simp [List.eraseDups.loop]
  | x :: xs, acc, hxs, hacc => by
    have hxk : x ≠ k := fun h => hxs (h ▸ List.mem_cons_self)
    have hxs' : k ∉ xs := fun h => hxs (List.mem_cons_of_mem x h)
    have hmem : List.elem x (acc ++ [k]) = List.elem x acc := by
      simp [List.elem_eq_mem, hxk]
    rw [List.eraseDups.loop, List.eraseDups.loop]
    simp only [hmem]
    cases List.elem x acc
    · exact eraseDups_loop_append_right k xs (x :: acc) hxs' (by simp [hxk.symm, hacc])
    · exact eraseDups_loop_append_right k xs acc hxs' hacc

private theorem eraseDups_loop_skip_prefix (k : Row) (ks : List Row) :
    ∀ (pre acc : List Row), (∀ x ∈ pre, x = k) → k ∈ acc →
      List.eraseDups.loop (pre ++ ks) acc = List.eraseDups.loop ks acc
  | [], acc, _, _ => rfl
  | x :: pre, acc, hpre, hk => by
    have hxk : x = k := hpre x List.mem_cons_self
    subst hxk
    have hcont : List.elem x acc = true := by simp [List.elem_eq_mem, hk]
    rw [List.cons_append, List.eraseDups.loop]
    simp only [hcont]
    exact eraseDups_loop_skip_prefix x ks pre acc
      (fun y hy => hpre y (List.mem_cons_of_mem x hy)) hk

private theorem eraseDups_append_prefix (k : Row) (ks : List Row)
    (hnot : k ∉ ks) (pre : List Row) (hpre : ∀ x ∈ pre, x = k) :
    (k :: (pre ++ ks)).eraseDups = k :: ks.eraseDups := by
  unfold List.eraseDups
  rw [List.eraseDups.loop]
  simp only [List.elem_nil]
  rw [eraseDups_loop_skip_prefix k ks pre [k] hpre List.mem_cons_self]
  exact eraseDups_loop_append_right k ks [] hnot (by simp)

/-- Core theorem: on any key-contiguous table, `groupRuns` yields the exact same
    ordered `(key, groupRows)` list as `eraseDups` + `filter`. -/
theorem groupRuns_eq_eraseDups_filter (keyOf : Row → Row) :
    ∀ t : Table, KeyContiguous keyOf t →
      groupRuns keyOf t =
        (t.map keyOf).eraseDups.map fun k => (k, t.filter fun r => keyOf r == k)
  | [], _ => by simp [groupRuns, List.eraseDups, List.eraseDups.loop]
  | r :: rs, hContig => by
    unfold KeyContiguous at hContig
    rcases hContig with ⟨hNoMore, hRest⟩
    conv_lhs => unfold groupRuns
    set k := keyOf r
    set sp := rs.span (fun x => keyOf x == k)
    have hSplit : rs = sp.1 ++ sp.2 := (span_append (fun x => keyOf x == k) rs).symm
    have hSame : ∀ x ∈ sp.1, keyOf x = k := span_fst_all_eq keyOf k rs
    have hNotInRest : k ∉ sp.2.map keyOf := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hxk⟩
      exact hNoMore x hx hxk
    have hMap : (r :: rs).map keyOf = k :: (sp.1.map keyOf ++ sp.2.map keyOf) := by
      rw [List.map_cons, hSplit, List.map_append]
    have hPre : ∀ y ∈ sp.1.map keyOf, y = k := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hSame x hx
    rw [hMap, eraseDups_append_prefix k (sp.2.map keyOf) hNotInRest (sp.1.map keyOf) hPre,
        List.map_cons]
    refine congrArg₂ List.cons ?_ ?_
    · refine congrArg (k, ·) ?_
      conv_rhs => rw [hSplit]
      rw [List.filter_cons, beq_self_eq_true, List.filter_append]
      simp only [↓reduceIte]
      have hf1 : sp.1.filter (fun x => keyOf x == k) = sp.1 := by
        rw [List.filter_eq_self]
        intro x hx; simp [hSame x hx]
      have hf2 : sp.2.filter (fun x => keyOf x == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [beq_false_of_ne (hNoMore x hx)]
      rw [hf1, hf2, List.append_nil]
    · rw [groupRuns_eq_eraseDups_filter keyOf sp.2 hRest]
      apply List.map_congr_left
      intro k' hk'
      have hk'mem : k' ∈ sp.2.map keyOf := by
        have hmem_loop : ∀ (l acc : List Row), k' ∈ List.eraseDups.loop l acc →
            k' ∈ l ∨ k' ∈ acc := by
          intro l
          induction l with
          | nil => intro acc h; simp [List.eraseDups.loop] at h; exact .inr h
          | cons a as ihl =>
            intro acc h
            simp only [List.eraseDups.loop] at h
            split at h
            · rcases ihl acc h with hl | hr
              · exact .inl (List.mem_cons_of_mem a hl)
              · exact .inr hr
            · rcases ihl (a :: acc) h with hl | hr
              · exact .inl (List.mem_cons_of_mem a hl)
              · rcases List.mem_cons.mp hr with rfl | hr'
                · exact .inl List.mem_cons_self
                · exact .inr hr'
        rcases hmem_loop (sp.2.map keyOf) [] hk' with h | h
        · exact h
        · simp at h
      have hne : k ≠ k' := fun heq => hNotInRest (heq ▸ hk'mem)
      refine congrArg (k', ·) ?_
      rw [hSplit, List.filter_cons, beq_false_of_ne hne, List.filter_append]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf1 : sp.1.filter (fun x => keyOf x == k') = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [hSame x hx]
        simp [beq_false_of_ne hne]
      rw [hf1, List.nil_append]
termination_by t => t.length
decreasing_by
  have hle := span_snd_length_le (fun x => keyOf x == keyOf r) rs
  simp only [List.length_cons]
  omega

/-- Streaming grouped aggregation for standard (non-GROUPING-SETS, non-global) `Grouping`. -/
def streamGrouping (spec : Grouping) (t : Table) : Table :=
  if spec.sets.isNone && !spec.keys.isEmpty then
    (groupRuns (project spec.keys) t).map fun (k, grp) =>
      k ++ spec.calls.map (fun a => a.run grp)
  else
    spec.run t

private theorem zipIdx_range_id (xs : Row) :
    xs.zipIdx.map (fun (x, i) => if (List.range xs.length).contains i then x else Cell.null) = xs := by
  have h : ∀ (l : Row) (n : Nat),
      l.zipIdx.map (fun (x, i) => if i < l.length then x else Cell.null) = l := by
    intro l _
    apply List.ext_getElem
    · simp
    · intro i hi h₂
      simp [h₂]
  have h1 : ∀ (x : Cell) (i : Nat),
      (if (List.range xs.length).contains i then x else Cell.null) =
      (if i < xs.length then x else Cell.null) := by
    intro x i
    by_cases hi : i < xs.length
    · have hc : (List.range xs.length).contains i = true := by
        simp [List.contains_eq_mem, List.mem_range, hi]
      simp [hi, hc]
    · have hc : (List.range xs.length).contains i = false := by
        simp [List.contains_eq_mem, List.mem_range, hi]
      simp [hi, hc]
  calc
    xs.zipIdx.map (fun (x, i) => if (List.range xs.length).contains i then x else Cell.null)
      = xs.zipIdx.map (fun (x, i) => if i < xs.length then x else Cell.null) := by
          apply List.map_congr_left; intro ⟨x, i⟩ _; exact h1 x i
    _ = xs := h xs 0

/-- Exact refinement: on any key-contiguous table, `streamGrouping` equals `Grouping.run`. -/
theorem streamGrouping_eq_run (spec : Grouping) (t : Table)
    (hContig : KeyContiguous (project spec.keys) t) :
    streamGrouping spec t = spec.run t := by
  unfold streamGrouping
  split
  · next hcond =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hcond
    rcases hcond with ⟨hsets, hkeys⟩
    unfold Grouping.run
    rw [hsets]
    simp only [Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hkeyEq : (fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
        if (List.range spec.keys.length).contains i then x else Cell.null) =
        project spec.keys := by
      funext r
      have hlen : (project spec.keys r).length = spec.keys.length := by
        simp [project]
      rw [← hlen]
      exact zipIdx_range_id (project spec.keys r)
    have hnotEmpty : (List.range spec.keys.length).isEmpty = false := by
      cases h : spec.keys with
      | nil => exact absurd h hkeys
      | cons _ _ => simp [List.range_succ]
    simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte]
    have hkeyEq' : ∀ r, (project spec.keys r).zipIdx.map (fun (x, i) =>
        if (List.range spec.keys.length).contains i then x else Cell.null) =
        project spec.keys r := fun r => congrFun hkeyEq r
    simp only [hkeyEq']
    rw [groupRuns_eq_eraseDups_filter (project spec.keys) t hContig, List.map_map]
    rfl
  · rfl

/-! ### Physical Aggregation Algorithm Selection, Costing, and Verified Fallback -/

/-- Physical implementation choices for grouped aggregation. -/
inductive PhysicalAggAlgo where
  | hashAgg
  | streamAgg
  deriving Repr, DecidableEq, Hashable

/-- Capabilities and pricing for physical aggregation selection. -/
structure AggCapabilities where
  prices : Cost.ResourceWeights := .execution
  rowBytes : Nat := 64
  hashEntryBytes : Nat := 32
  /-- Whether the input is known to be key-contiguous / sorted on the grouping keys. -/
  inputKeyContiguous : Bool := false

/-- Selected physical aggregation candidate with modeled price. -/
structure AggCandidate where
  algo : PhysicalAggAlgo
  estimatedCost : Nat
  deriving Repr, DecidableEq

/-- Modeled resource vector for executing an aggregate node under `PhysicalAggAlgo`. -/
def aggResources (w : Weights) (rowBytes hashEntryBytes : Nat) (inputRows outRows : Nat)
    (algo : PhysicalAggAlgo) : Cost.ResourceVector :=
  let work := inputRows * w.scalar + outRows * w.emitRow
  let bytes := (inputRows + outRows) * rowBytes
  match algo with
  | .hashAgg =>
    let mem := outRows * (rowBytes + hashEntryBytes)
    let st := inputRows * w.scalar
    { work := work, bytes := bytes, peakMemory := mem, startup := st, latency := st + work }
  | .streamAgg =>
    let mem := if outRows = 0 then 0 else rowBytes
    { work := work, bytes := bytes, peakMemory := mem, startup := 0, latency := work }

def estimateAggCost (w : Weights) (inputRows outRows : Nat) (algo : PhysicalAggAlgo)
    (prices : Cost.ResourceWeights := .execution) (rowBytes : Nat := 64)
    (hashEntryBytes : Nat := 32) : Nat :=
  prices.price (aggResources w rowBytes hashEntryBytes inputRows outRows algo)

/-- Cost-based physical aggregation selector. -/
def selectAggAlgo (w : Weights := {}) (caps : AggCapabilities := {})
    (spec : Grouping) (inputRows outRows : Nat) : AggCandidate :=
  let hashCost := estimateAggCost w inputRows outRows .hashAgg
    caps.prices caps.rowBytes caps.hashEntryBytes
  let baseline : AggCandidate := ⟨.hashAgg, hashCost⟩
  if spec.sets.isNone && !spec.keys.isEmpty && caps.inputKeyContiguous then
    let streamCost := estimateAggCost w inputRows outRows .streamAgg
      caps.prices caps.rowBytes caps.hashEntryBytes
    if streamCost < hashCost then ⟨.streamAgg, streamCost⟩ else baseline
  else baseline

theorem selectAggAlgo_optimal (w : Weights) (caps : AggCapabilities)
    (spec : Grouping) (inputRows outRows : Nat) :
    let best := (selectAggAlgo w caps spec inputRows outRows).estimatedCost
    let score := fun a => estimateAggCost w inputRows outRows a
      caps.prices caps.rowBytes caps.hashEntryBytes
    best ≤ score .hashAgg ∧
    (spec.sets.isNone && !spec.keys.isEmpty && caps.inputKeyContiguous →
      best ≤ score .streamAgg) := by
  unfold selectAggAlgo
  dsimp only
  split_ifs <;> dsimp only <;> constructor <;> (try intro _) <;> (try omega)
  all_goals exact absurd ‹_› ‹_›

/-- Execute a grouped aggregate using `PhysicalAggAlgo` with runtime contiguity guard
    and verified fallback to `Grouping.run`. -/
def execGrouping (algo : PhysicalAggAlgo) (spec : Grouping) (t : Table) : Table :=
  match algo with
  | .hashAgg => spec.run t
  | .streamAgg =>
    if spec.sets.isNone && !spec.keys.isEmpty && keyContiguousCheck (project spec.keys) t then
      streamGrouping spec t
    else
      spec.run t

theorem execGrouping_correct (algo : PhysicalAggAlgo) (spec : Grouping) (t : Table) :
    execGrouping algo spec t = spec.run t := by
  cases algo with
  | hashAgg => rfl
  | streamAgg =>
    unfold execGrouping
    dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      exact streamGrouping_eq_run spec t ((keyContiguousCheck_iff (project spec.keys) t).mp h.2)
    · rfl

theorem execGrouping_node_exec_eq (db : DB) (get : Nat → Table)
    (algo : PhysicalAggAlgo) (spec : Grouping) (i : Nat) :
    execGrouping algo spec (get i) = (DAG.Node.aggregate spec i).exec db get :=
  execGrouping_correct algo spec (get i)

/-! ### Instrumented Aggregation Metrics -/

/-- Exact runtime operation counters for physical aggregation execution. -/
structure AggMetrics where
  rowsScanned : Nat := 0
  groupsEmitted : Nat := 0
  usedStream : Bool := false
  usedFallback : Bool := false
  deriving Repr, DecidableEq

/-- Execute `execGrouping` while recording exact operation counts. -/
def execGroupingWithMetrics (algo : PhysicalAggAlgo) (spec : Grouping) (t : Table) :
    Table × AggMetrics :=
  match algo with
  | .hashAgg =>
    let out := spec.run t
    (out, { rowsScanned := t.length, groupsEmitted := out.length })
  | .streamAgg =>
    if spec.sets.isNone && !spec.keys.isEmpty && keyContiguousCheck (project spec.keys) t then
      let out := streamGrouping spec t
      (out, { rowsScanned := t.length, groupsEmitted := out.length, usedStream := true })
    else
      let out := spec.run t
      (out, { rowsScanned := t.length, groupsEmitted := out.length, usedFallback := true })

theorem execGroupingWithMetrics_fst (algo : PhysicalAggAlgo) (spec : Grouping) (t : Table) :
    (execGroupingWithMetrics algo spec t).1 = execGrouping algo spec t := by
  cases algo with
  | hashAgg => rfl
  | streamAgg =>
    unfold execGroupingWithMetrics execGrouping
    dsimp only
    split <;> rfl

theorem execGroupingWithMetrics_accounting (algo : PhysicalAggAlgo) (spec : Grouping) (t : Table) :
    let res := execGroupingWithMetrics algo spec t
    res.2.rowsScanned = t.length ∧ res.2.groupsEmitted = res.1.length := by
  cases algo with
  | hashAgg => exact ⟨rfl, rfl⟩
  | streamAgg =>
    unfold execGroupingWithMetrics
    dsimp only
    split <;> exact ⟨rfl, rfl⟩

end SummonDB.Physical
