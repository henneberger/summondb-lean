import SummonDB.Stream.Serving

namespace SummonDB.Stream.Serving
open Physical

def cross (l r : Table) := l.flatMap (fun x => r.map (x ++ ·))

private theorem assoc (a b c : Table) : cross (cross a b) c = cross a (cross b c) := by
  simp only [cross, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, List.append_assoc]

def shiftedEq : Pred := .eq (.col 1) (.col 2)

theorem equiFirst (a b c : Table) (ha : ∀ x ∈ a, x = [Row.atCol x 0]) :
    joinRows .inner shiftedEq (cross a b) c =
      cross a (joinRows .inner parentEq b c) := by
  change (cross (cross a b) c).filter (test shiftedEq) =
    cross a ((cross b c).filter (test parentEq))
  rw [assoc]
  unfold cross
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro x hx
  rw [List.filter_map]
  apply congrArg (List.map (x ++ ·))
  apply List.filter_congr
  intro y _
  rw [ha x hx] <;> rfl

def Materialized.threeWay (a b c : Table) (leftRate rightRate fanout : Nat) : Materialized :=
  let ab := cross a b
  if h : (∀ x ∈ a, x = [Row.atCol x 0]) ∧
      (rightRate + 1) * b.length * fanout < (leftRate + 1) * a.length * b.length then
    ⟨ab, c, shiftedEq, cross a (joinRows .inner parentEq b c), (equiFirst a b c h.1).symm⟩
  else Materialized.build shiftedEq ab c

def Materialized.disjoint (schema : Schema) (p q : Pred) (l r : Table) :
    Option Materialized := do
  let s := extractEquiSpec schema.length p
  let t := extractEquiSpec schema.length q
  guard (!s.keys.isEmpty && !t.keys.isEmpty && l.all schema.accepts)
  let branch := Task.spawn fun _ => indexedEquiInnerJoin s l r
  let onlySecond := (indexedEquiInnerJoin t l r).filter (fun x => !test p x)
  let rows := branch.get ++ onlySecond
  if h : rows = joinRows .inner (.or p q) l r then
    some ⟨l, r, .or p q, rows, h⟩
  else none

def mixedProbes (idx : EquiIndex) (spec : EquiJoinSpec) (hot : List Row)
    (p : Pred) (l r : Table) : Table :=
  l.flatMap fun a =>
    if hot.contains a then idx.probeInner spec [a]
    else joinRows .inner p [a] r

theorem mixedProbes_eq (idx : EquiIndex) (width : Nat) (hot : List Row)
    (p : Pred) (l r : Table) (hc : idx.cols = (extractEquiSpec width p).rightCols)
    (hi : idx.Matches r) (hw : ∀ a ∈ l, a.length = width) :
    mixedProbes idx (extractEquiSpec width p) hot p l r = joinRows .inner p l r := by
  rw [← nestedLoopInnerJoin_eq_joinRows]
  unfold mixedProbes nestedLoopInnerJoin
  apply List.flatMap_congr
  intro a ha
  have he : idx.probeInner (extractEquiSpec width p) [a] = joinRows .inner p [a] r :=
    idx.probeInner_extract_eq_joinRows width p [a] r hc hi (by simpa using hw a ha)
  rw [he, ite_self, ← nestedLoopInnerJoin_eq_joinRows]
  simp [nestedLoopInnerJoin]

def Materialized.skew (schema : Schema) (p : Pred) (l r : Table) (threshold : Nat) :
    Option Materialized := do
  let spec := extractEquiSpec schema.length p
  guard (!spec.keys.isEmpty)
  let hot := l.eraseDups.filter (fun a => l.count a ≥ threshold)
  guard (!hot.isEmpty)
  if h : l.all schema.accepts then
    let idx := EquiIndex.build spec.rightCols r
    some ⟨l, r, p, mixedProbes idx spec hot p l r,
      mixedProbes_eq idx schema.length hot p l r rfl (EquiIndex.build_matches _ _)
        (schema_accepts_length _ _ h)⟩
  else none

def Materialized.preAggregate (s : Parents) (facts : Table) (ratio : Nat) :
    Option Materialized := do
  let keys := facts.eraseDups
  guard (keys.length * ratio ≤ facts.length)
  let groups := keys.map fun k => (k, facts.count k, Task.spawn (fun _ => s.children k))
  guard (groups.all (fun g => g.2.2.get.length ≤ 1))
  let rows := groups.flatMap fun g =>
    List.replicate g.2.1 (g.2.2.get.map (g.1 ++ ·)) |>.flatten
  if h : rows = joinRows .inner parentEq facts s.rows then
    some ⟨facts, s.rows, parentEq, rows, h⟩
  else none

structure TimeBucket where
  stamp : ℚ
  rows : Table
  aligned : ∀ x ∈ rows, Row.atCol x 0 = .num stamp

def TimeBucket.build (stamp : ℚ) (rows : Table) : Option TimeBucket :=
  if h : ∀ x ∈ rows, Row.atCol x 0 = .num stamp then some ⟨stamp, rows, h⟩ else none

def TimeBucket.select (b : TimeBucket) (now age : ℚ) : Table :=
  if test (.gt (.lit (.num b.stamp)) (.lit (.num (now-age)))) [] then b.rows else []

theorem TimeBucket.select_eq (b : TimeBucket) (now age : ℚ) :
    b.select now age = b.rows.filter (test (.gt (.col 0) (.lit (.num (now-age))))) := by
  let p := Pred.gt (.lit (.num b.stamp)) (.lit (.num (now-age)))
  have he : b.rows.filter (test (.gt (.col 0) (.lit (.num (now-age))))) =
      b.rows.filter (fun _ => test p []) := by
    apply List.filter_congr
    intro r hr
    simp [test, Pred.eval, Expr.eval, b.aligned r hr, p]
  rw [he]
  change (if test p [] then b.rows else []) = _
  cases h : test p [] <;> simp

structure Rolling where
  now : ℚ
  age : ℚ
  buckets : List TimeBucket

def Rolling.select (s : Rolling) (p : Pred) (t : Table) :
    Option {out : Table // out = t.filter (test p)} :=
  if h : p = .gt (.col 0) (.lit (.num (s.now-s.age))) ∧
      t = s.buckets.flatMap TimeBucket.rows then
    some ⟨s.buckets.flatMap (fun b => b.select s.now s.age), by
      rw [h.1, h.2, List.filter_flatMap]
      apply List.flatMap_congr
      exact fun b _ => b.select_eq s.now s.age⟩
  else none



structure RankStore where
  keys : List SortKey
  fetch : Nat
  input : Table
  output : Table
  exactRank : output = (orderRows keys input).take fetch

def RankStore.window (window : Cell) (keys : List SortKey) (fetch shards estimate : Nat)
    (input : Table) : Option RankStore := do
  guard (shards > 1 && fetch * shards < estimate && input.all (fun r => Row.atCol r 0 == window))
  let groups := saltBuckets shards (fun r => (hash r).toNat) input
  let localRanks := groups.map (fun g => Task.spawn (fun _ => topKSlice keys 0 fetch g))
  let output := topKSlice keys 0 fetch (localRanks.flatMap (fun job => job.get))
  if h : output = (orderRows keys input).take fetch then
    some ⟨keys, fetch, input, output, h⟩
  else none

def RankStore.distinctUpdate (s : Schema) (keys : List SortKey) (n : Nat)
    (base : Snapshot) (d : Delta) : Option RankStore := do
  guard (base.validBool && d.applicableBool base)
  let after := ((DistinctView.init base).step d).1
  let input := after.output.toTable
  if h : keys ≠ [] ∧ s.sortable keys ∧ input.all s.accepts then
    some ⟨keys, n, input, topKSlice keys 0 n input,
      topKSlice_eq_sort_slice h.1 0 n input
        (keysComparable_of_sortable_accepts s keys input h.2.1 h.2.2)⟩
  else none

def RankStore.serve (s : RankStore) (keys : List SortKey) (skip n : Nat) (input : Table) :
    Option {out : Table // out = limitRows (some n) ((orderRows keys input).drop skip)} :=
  if h : keys = s.keys ∧ n = s.fetch ∧ input = s.input ∧ skip = 0 then
    some ⟨s.output, by rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; exact s.exactRank⟩
  else none

structure FirstBy where
  ranked : Table
  keep : Pred
  heads : Table
  valid : heads = ranked.filter (test keep)

def FirstBy.build (key width : Nat) (order : List SortKey) (input : Table) :
    Option FirstBy := do
  guard (input.all (fun r => r.length == width))
  let w : Window := {partitionBy := [key], order, functions := [.rowNumber]}
  let ranked := w.run input
  let keep := Pred.eq (.col width) (.lit 1)
  let keys := (input.map (fun r => Row.atCol r key)).eraseDups
  let grouped := Parents.build key input.length input
  let heads := keys.flatMap fun k =>
    let bucket := (grouped.get k).read
    let first := if order.isEmpty then bucket.take 1 else topKSlice order 0 1 bucket
    first.map (fun row => row ++ [1])
  if h : heads = ranked.filter (test keep) then some ⟨ranked, keep, heads, h⟩
  else none

def FirstBy.select (s : FirstBy) (p : Pred) (rows : Table) :
    Option {out : Table // out = rows.filter (test p)} :=
  if h : s.keep = p ∧ s.ranked = rows then
    some ⟨s.heads, by rw [← h.1, ← h.2]; exact s.valid⟩
  else none

structure DistinctGroups where
  projected : Table
  spec : Grouping
  output : Table
  valid : output = spec.run projected

def DistinctGroups.flatten (keys : List Expr) (input : Table) : Option DistinctGroups := do
  let spec : Grouping := {keys, calls := []}
  guard (!keys.isEmpty)
  let projected := input.eraseDups
  let output := (input.map (project keys)).eraseDups
  if h : output = spec.run projected then some ⟨projected, spec, output, h⟩
  else none

def DistinctGroups.serve (s : DistinctGroups) (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t} :=
  if h : spec = s.spec ∧ t = s.projected then
    some ⟨s.output, by rw [h.1, h.2]; exact s.valid⟩
  else none

structure JoinProjection where
  input : Table
  columns : List Expr
  output : Table
  valid : output = input.map (project columns)

def JoinProjection.fuse (s : Materialized) (es : List Expr) : JoinProjection :=
  let output := s.left.flatMap fun a =>
    (s.right.filter (fun b => test s.pred (a ++ b))).map (fun b => project es (a ++ b))
  ⟨s.rows, es, output, by
    rw [s.valid, ← nestedLoopInnerJoin_eq_joinRows]
    simp only [output, nestedLoopInnerJoin, List.map_flatMap, List.map_map, Function.comp_def]⟩

def JoinProjection.serve (s : JoinProjection) (es : List Expr) (rows : Table) :
    Option {out : Table // out = rows.map (project es)} :=
  if h : es = s.columns ∧ rows = s.input then
    some ⟨s.output, by rw [h.1, h.2]; exact s.valid⟩
  else none

end SummonDB.Stream.Serving
