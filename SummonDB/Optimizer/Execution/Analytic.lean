import SummonDB.Optimizer.Execution.AnalyticBounds
import SummonDB.Physical.Aggregate.Streaming
import SummonDB.Rules.Sort.Span
import SummonDB.Metadata.Ordering.TopK
import SummonDB.Rules.Window.Simplify
import SummonDB.Rules.Aggregate.Combine
import SummonDB.Rules.Aggregate.Partial

namespace SummonDB.Physical
open DAG

/-- Optional batch execution for analytic operators. The schema is checked on
    the actual input before using comparison laws for bounded sorting. -/
structure Analytic where
  schema : Schema := [.number]
  access : (t : Table) → Option (Storage.FilterAccess t) := fun _ => none
  pages : Analytic.PageProvider := fun _ _ => none
  samples : Option Analytic.Samples := none
  sampleThreshold : Nat := 4096
  cube : (t : Table) → Option (Analytic.Cube t) := fun _ => none
  denseCap : Nat := 256
  parallelAt : Nat := 2048
  splitWindowAt : Nat := 1024

namespace Analytic

private def render (v : Option ℚ) := (v.map Cell.num).getD Cell.null

/-- Numeric count and zero-initialized sum, computed without building the list
    of non-null values. This also handles NULL and nonnumeric values in untyped DBs. -/
def moments (e : Expr) : Table → Nat × ℚ
  | [] => (0,0)
  | r :: rs =>
    let (n,s) := moments e rs
    match (e.eval r).number? with
    | some v => (n+1,v+s)
    | none => (n,s)

theorem moments_eq (e : Expr) (t : Table) :
    moments e t = ((numbers e t).length, (numbers e t).sum) := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    cases h : (e.eval r).number? <;> simp [moments, ih, numbers, h]

/-- Compute SUM and AVG from one state, sharing filtering, ordering and
    argument DISTINCT when present. -/
def fused (e : Expr) (d : Bool) (p : Pred) (ks : List SortKey) (t : Table) : Row :=
  let input := orderRows ks (t.filter (test p))
  let rows := if d then distinctBy (fun a b => e.eval a == e.eval b) input else input
  let (n,s) := moments e rows
  [render (finishSum n s), render (finishAvg n s)]

theorem fused_eq (e : Expr) (d : Bool) (p : Pred) (ks : List SortKey) (t : Table) :
    fused e d p ks t =
      [AggCall.run ⟨.sum e,d,p,ks⟩ t, AggCall.run ⟨.avg e,d,p,ks⟩ t] := by
  unfold fused
  simp only [moments_eq]
  rfl

private def measure (e : Expr) (p : Pred) (t : Table) : Cell :=
  let (n,s) := moments e (t.filter (test p))
  render (finishAvg n s)

private theorem measure_eq (e : Expr) (p : Pred) (t : Table) :
    measure e p t = AggCall.run ⟨.avg e,false,p,[]⟩ t := by
  unfold measure
  rw [moments_eq]
  rfl

/-- Map an aggregate kernel over the exact grouping-set enumeration. -/
private def grouped (spec : Grouping) (kernel : Table → Row) (t : Table) : Table :=
  (spec.sets.getD [List.range spec.keys.length]).flatMap fun indices =>
    let key := fun r => (project spec.keys r).zipIdx.map fun (x,i) =>
      if indices.contains i then x else Cell.null
    let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                  else (t.map key).eraseDups
    groups.map fun k => k ++ kernel (t.filter fun r => key r == k)

private theorem grouped_eq (spec : Grouping) (kernel : Table → Row) (t : Table)
    (h : ∀ rows, kernel rows = spec.calls.map (fun a => a.run rows)) :
    grouped {spec with calls := []} kernel t = spec.run t := by
  rw [funext h]
  rfl

/-- Pivot two conditional count measures in a single scan. -/
def pivot (p q : Pred) : Table → Nat × Nat
  | [] => (0,0)
  | r :: rs =>
    let (a,b) := pivot p q rs
    (if test p r then a+1 else a, if test q r then b+1 else b)

theorem pivot_eq (p q : Pred) (t : Table) :
    pivot p q t = ((t.filter (test p)).length, (t.filter (test q)).length) := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    cases hp : test p r <;> cases hq : test q r <;> simp [pivot, ih, hp, hq]

private def counts (p q : Pred) (t : Table) : Row :=
  let (a,b) := pivot p q t
  [.num a,.num b]

private theorem counts_eq (p q : Pred) (t : Table) :
    counts p q t =
      [AggCall.run ⟨.count,false,p,[]⟩ t, AggCall.run ⟨.count,false,q,[]⟩ t] := by
  unfold counts
  rw [pivot_eq]
  rfl

private def partitions (e : Expr) (t : Table) : List (Row × Table) :=
  (t.map (project [e])).eraseDups.map fun k => (k,t.filter fun r => project [e] r == k)

/-- Export each fine group's partial state once. The grand total consumes the
    unfinalized states so averages are weighted by their numeric counts. -/
def cascade (fn : Aggregate) (parts : List (Row × Table)) : Table :=
  let states := parts.map fun pair => (pair.1,AggState.init fn pair.2)
  let details := states.map fun pair => pair.1 ++ [render (AggState.finish fn pair.2)]
  let total := (states.map Prod.snd).foldl AggState.merge (AggState.empty fn)
  details ++ [[.null,render (AggState.finish fn total)]]

private theorem cascade_eq (e : Expr) (fn : Aggregate) (t : Table)
    (h : ((partitions e t).map Prod.snd).flatten = t) :
    cascade fn (partitions e t) =
      Grouping.run ⟨[e],some [[0],[]],[{fn := fn}]⟩ t := by
  have ht : AggState.finish fn (AggState.combinePartitions fn ((partitions e t).map Prod.snd)) =
      fn.eval t := by rw [AggState.multiPartition_sound, h]
  have hf (xs : Table) : xs.filter (test (.const true)) = xs :=
    List.filter_eq_self.mpr (by intros; rfl)
  have call (xs : Table) : AggCall.run {fn := fn} xs = render (fn.eval xs) := by
    unfold AggCall.run
    rw [hf]
    rfl
  unfold cascade
  simp only [List.map_map, Function.comp_apply, List.foldl_map, Function.comp_def,
    AggState.finish_init]
  simp only [AggState.combinePartitions, List.foldl_map] at ht
  rw [ht]
  have hk (r : Row) :
      ((project [e] r).zipIdx.map fun (x,i) => if [0].contains i then x else Cell.null) =
        project [e] r := rfl
  have hz (r : Row) :
      ((project [e] r).zipIdx.map fun (x,i) => if ([] : List Nat).contains i then x else Cell.null) =
        [Cell.null] := rfl
  have htrue : t.filter (fun _ => [Cell.null] == [Cell.null]) = t :=
    List.filter_eq_self.mpr (by intros; exact beq_self_eq_true _)
  simp only [Grouping.run, Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, hk, hz,
    List.length_cons, List.length_nil, List.replicate_succ, List.replicate_zero,
    List.map_cons, List.map_nil, call, htrue, partitions, List.map_map, Function.comp_def]
  all_goals rfl

private def aggregate (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t} :=
  match spec with
  | ⟨[e],some [[0],[]],[⟨fn,false,.const true,[]⟩]⟩ =>
    let ps := partitions e t
    if h : (ps.map Prod.snd).flatten = t then
      some ⟨cascade fn ps, cascade_eq e fn t h⟩
    else none
  | ⟨ks,sets,[⟨.sum e,d,p,ord⟩,⟨.avg f,b,q,keys⟩]⟩ =>
    if h : e = f ∧ d = b ∧ p = q ∧ ord = keys then
      some ⟨grouped ⟨ks,sets,[]⟩ (fused e d p ord) t, by
        obtain ⟨he,hd,hp,ho⟩ := h
        subst f b q keys
        exact grouped_eq ⟨ks,sets,[⟨.sum e,d,p,ord⟩,⟨.avg e,d,p,ord⟩]⟩ (fused e d p ord)
          t (fused_eq e d p ord)⟩
    else none
  | ⟨ks,sets,[⟨.avg e,false,p,[]⟩]⟩ =>
    some ⟨grouped ⟨ks,sets,[]⟩ (fun t => [measure e p t]) t, by
      apply grouped_eq ⟨ks,sets,[⟨.avg e,false,p,[]⟩]⟩ (fun t => [measure e p t]) t
      intro rows
      rw [measure_eq]
      rfl⟩
  | ⟨ks,sets,[⟨.count,false,p,[]⟩,⟨.count,false,q,[]⟩]⟩ =>
    some ⟨grouped ⟨ks,sets,[]⟩ (counts p q) t, by
      exact grouped_eq ⟨ks,sets,[⟨.count,false,p,[]⟩,⟨.count,false,q,[]⟩]⟩
        (counts p q) t (counts_eq p q)⟩
  | _ => none

private def windowSum (e : Expr) (t : Table) : Table :=
  let (n,s) := moments e t
  let v := render (finishSum n s)
  t.map fun r => r ++ [v]

private theorem windowSum_eq (e : Expr) (t : Table) :
    windowSum e t = Window.run
      {functions := [.aggregate {fn := .sum e} (.range none none)]} t := by
  rw [Window.run_unordered]
  have hf : t.filter (test (.const true)) = t :=
    List.filter_eq_self.mpr (by intros; rfl)
  unfold windowSum
  rw [moments_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [WindowFn.run, Frame.rowsAt, AggCall.run, hf, orderRows, Aggregate.eval, render]

/-- Merge partial states from independent partitions before finalization. -/
private def parallelScalar (fn : Aggregate) (cut : Nat) (t : Table) : Table :=
  let left := Task.spawn fun _ => AggState.init fn (t.take cut)
  let right := AggState.init fn (t.drop cut)
  [[render (AggState.finish fn (AggState.merge left.get right))]]

private theorem parallelScalar_eq (fn : Aggregate) (cut : Nat) (t : Table) :
    parallelScalar fn cut t = Grouping.run {calls := [{fn := fn}]} t := by
  have h : t.filter (test (.const true)) = t := List.filter_eq_self.mpr (by intros; rfl)
  change [[render (AggState.finish fn (AggState.merge (AggState.init fn (t.take cut))
    (AggState.init fn (t.drop cut))))]] = _
  rw [← AggState.init_append, List.take_append_drop, AggState.finish_init, scalarColumns]
  simp only [List.map_cons, List.map_nil, AggCall.run, h]
  rfl

private def scalarDispatch (a : Analytic) (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t} :=
  match spec with
  | ⟨[],none,[⟨.count,false,p,[]⟩]⟩ =>
    a.samples.bind fun samples => sampled samples a.sampleThreshold p t
  | ⟨[],none,[⟨fn,false,.const true,[]⟩]⟩ =>
    if t.length ≥ a.parallelAt then
      some ⟨_, parallelScalar_eq fn (t.length / 2) t⟩
    else none
  | _ => none

private def filterDispatch (a : Analytic) (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t} :=
  match spec with
  | ⟨[],none,[⟨fn,false,p,[]⟩]⟩ =>
    if p = .const true then none else
      (a.access t).map fun index => filtered index fn p
  | _ => none

private def chooseGrouping (a : Analytic) (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t} := do
  if let some hit := (a.cube t).bind (fun c => c.read spec) then return hit
  if let some hit := scalarDispatch a spec t then return hit
  if let some hit := filterDispatch a spec t then return hit
  if let some hit := aggregate spec t then return hit
  if let some hit := dense a.denseCap spec t then return hit
  if spec.sets.isNone && !spec.keys.isEmpty && keyContiguousCheck (project spec.keys) t then
    return ⟨_,execGrouping_correct .streamAgg spec t⟩
  else none

/-- Split heavy partitions before sorting. Rank and frame evaluation see
    only the merged partition, preserving peers and offsets across the cut. -/
private def skewWindow (threshold : Nat) (cols : List Nat) (k : SortKey) (ks : List SortKey)
    (fs : List WindowFn) (t : Table) : Table :=
  let key := fun r => cols.map (Row.atCol r)
  (t.map key).eraseDups.flatMap fun v =>
    let part := t.filter fun r => key r == v
    let rows := if threshold ≤ part.length then (Spans.incremental k ks part).val
                else orderRows (k :: ks) part
    rows.zipIdx.map fun (r,i) => r ++ fs.map (WindowFn.run (k :: ks) rows r i)

private theorem skewWindow_eq (threshold : Nat) (cols : List Nat) (k : SortKey)
    (ks : List SortKey) (fs : List WindowFn) (t : Table) :
    skewWindow threshold cols k ks fs t = Window.run ⟨cols,k :: ks,fs⟩ t := by
  have h (part : Table) : (Spans.incremental k ks part).val = orderRows (k :: ks) part :=
    (Spans.incremental k ks part).property
  simp [skewWindow,Window.run,h]

def offer (a : Analytic) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .aggregate spec i => chooseGrouping a spec (get i)
  | .window ⟨cols,k :: ks,fs⟩ i => some ⟨_,skewWindow_eq a.splitWindowAt cols k ks fs (get i)⟩
  | .window ⟨[],[],[.rowNumber]⟩ i =>
    some ⟨(get i).zipIdx.map (fun (r,j) => r ++ [Cell.num (j+1)]),
      (Window.run_unordered [.rowNumber] (get i)).symm⟩
  | .window ⟨[],[],[.aggregate ⟨.sum e,false,.const true,[]⟩ (.range none none)]⟩ i =>
    some ⟨_, windowSum_eq e (get i)⟩
  | .sort (k :: ks) off (some len) i =>
    if hs : a.schema.sortable (k :: ks) then
      if ha : (get i).all a.schema.accepts then
        let result := bounded a.pages (k :: ks) off len (get i)
        some ⟨result.val,result.property.trans
          (topKSlice_eq_sort_slice (List.cons_ne_nil k ks) _ _ _
            (keysComparable_of_sortable_accepts _ _ _ hs ha))⟩
      else none
    else none
  | .sort (k :: ks) off none i =>
    let s := Spans.incremental k ks (get i)
    some ⟨s.val.drop off, by rw [s.property]; rfl⟩
  | _ => none

end Analytic
end SummonDB.Physical
