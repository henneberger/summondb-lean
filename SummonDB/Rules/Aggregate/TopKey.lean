import SummonDB.Rules.Aggregate.Distinct
import SummonDB.Metadata.Ordering.TopK

namespace SummonDB.DAG

private def buckets (j : Nat) (rows : Table) :=
  (rows.map (project [.col j])).eraseDups

/-- Group keys arrive in first occurrence order. Build aggregate payloads only for
    surviving keys after the sort and slice. -/
private def fillGroup (j : Nat) (cs : List AggCall) (rows : Table) : Row → Row
  | [] => []
  | x :: xs =>
    let group := rows.filter fun r => project [.col j] r == (x :: xs)
    (x :: xs) ++ cs.map (fun c => c.run group)

private theorem fillGroup_eq (j : Nat) (cs : List AggCall) (rows : Table) :
    (buckets j rows).map (fillGroup j cs rows) =
      Grouping.run ⟨[.col j],none,cs⟩ rows := by
  unfold Grouping.run
  simp only [Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    zipIdx_proj_range]
  change (buckets j rows).map (fillGroup j cs rows) =
    (buckets j rows).map (fun k => k ++ cs.map fun c => c.run (rows.filter fun r => project [.col j] r == k))
  apply List.map_congr_left
  intro k hk
  have hmem : k ∈ rows.map (project [.col j]) := SetEq.mem_eraseDups.mp hk
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hmem
  rfl

private theorem sliceGroups (j : Nat) (cs : List AggCall) (rows : Table)
    (desc nulls : Bool) (off len : Nat) :
    (((orderRows [⟨0,desc,nulls⟩] (buckets j rows)).drop off).take len).map
      (fillGroup j cs rows) =
    ((orderRows [⟨0,desc,nulls⟩] (Grouping.run ⟨[.col j],none,cs⟩ rows)).drop off).take len := by
  let leRows := fun a b : Row => compareRows a b [⟨0,desc,nulls⟩] != .gt
  have hc (a b : Row) : leRows (fillGroup j cs rows a) (fillGroup j cs rows b) = leRows a b := by
    cases a <;> cases b <;> rfl
  rw [← fillGroup_eq, List.map_take, List.map_drop]
  exact congrArg (fun t : Table => (t.drop off).take len)
    (List.mergeSort_map_comm (fillGroup j cs rows) leRows leRows hc (buckets j rows))

/-- Literal domains can seed a bounded top-key buffer at optimization time.
    A non-sortable or malformed key column never supplies comparison evidence. -/
def groupTopKey : Expansion where
  apply g n := match n with
    | .sort [⟨0,d,nf⟩] off (some len) i => match prior g i with
      | .aggregate ⟨[.col j],none,cs⟩ a => match prior g a with
        | .values schema rows =>
          let keys := [SortKey.mk 0 d nf]
          let domain := buckets j rows
          let ty := schema[j]?.getD .null
          if Schema.sortable [ty] keys && domain.all (Schema.accepts [ty]) then
            .keep (.values (ty :: List.replicate cs.length .number)
              ((topKSlice keys off len domain).map (fillGroup j cs rows)))
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next d nf off len i =>
      split
      · next j cs a hi =>
        split
        · next schema rows ha =>
          dsimp only
          split
          · next h =>
            have hc := keysComparable_of_sortable_accepts _ _ _ (Bool.and_eq_true _ _ |>.mp h).1
              (Bool.and_eq_true _ _ |>.mp h).2
            simp only [Node.exec, ← prior_exec db g i, hi, ← prior_exec db g a, ha]
            change (topKSlice [⟨0,d,nf⟩] off len (buckets j rows)).map (fillGroup j cs rows) = _
            rw [topKSlice_eq_sort_slice (by simp) off len _ hc]
            exact sliceGroups j cs rows d nf off len
          · rfl
        · rfl
      · rfl
    · rfl

private def metricRows (j : Nat) (metric : AggCall) (rows : Table) :=
  (buckets j rows).map (fillGroup j [metric] rows)

private def children (j : Nat) (cs : List AggCall) (rows : Table) : Row → Row
  | x :: m :: xs =>
    let input := rows.filter fun r => project [.col j] r == [x]
    (x :: m :: xs) ++ cs.map (fun c => c.run input)
  | r => r

private theorem children_eq (j : Nat) (metric : AggCall) (cs : List AggCall) (rows : Table) :
    (metricRows j metric rows).map (children j cs rows) =
      Grouping.run ⟨[.col j],none,metric :: cs⟩ rows := by
  rw [← fillGroup_eq, metricRows, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hmem : k ∈ rows.map (project [.col j]) := SetEq.mem_eraseDups.mp hk
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hmem
  rfl

private theorem sliceMetrics (j : Nat) (m : AggCall) (cs : List AggCall) (rows : Table)
    (desc nulls : Bool) (off len : Nat) :
    (((orderRows [⟨1,desc,nulls⟩] (metricRows j m rows)).drop off).take len).map
      (children j cs rows) =
    ((orderRows [⟨1,desc,nulls⟩] (Grouping.run ⟨[.col j],none,m :: cs⟩ rows)).drop off).take len := by
  let leRows := fun a b : Row => compareRows a b [⟨1,desc,nulls⟩] != .gt
  have h (r : Row) : Row.atCol (children j cs rows r) 1 = Row.atCol r 1 := by
    cases r with
    | nil => rfl
    | cons _ xs => cases xs <;> rfl
  have hc (a b : Row) : leRows (children j cs rows a) (children j cs rows b) = leRows a b := by
    simp [leRows,compareRows,SortKey.compareRows,h]
  rw [← children_eq, List.map_take, List.map_drop]
  exact congrArg (fun t : Table => (t.drop off).take len)
    (List.mergeSort_map_comm (children j cs rows) leRows leRows hc (metricRows j m rows))

/-- Rank on the first measure only, then evaluate the rest on winning buckets.
    The second pass uses null-safe equality on the original grouping key. -/
def metricFirst : Expansion where
  apply g n := match n with
    | .sort [⟨1,d,nf⟩] off (some len) i => match prior g i with
      | .aggregate ⟨[.col j],none,m :: cs⟩ a => match prior g a with
        | .values schema rows =>
          let keys := [SortKey.mk 1 d nf]
          let metrics := metricRows j m rows
          let ty := schema[j]?.getD .null
          if Schema.sortable [ty,.number] keys && metrics.all (Schema.accepts [ty,.number]) then
            .keep (.values (ty :: .number :: List.replicate cs.length .number)
              ((topKSlice keys off len metrics).map (children j cs rows)))
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next d nf off len i =>
      split
      · next j m cs a hi =>
        split
        · next schema rows ha =>
          dsimp only
          split
          · next h =>
            have hc := keysComparable_of_sortable_accepts _ _ _ (Bool.and_eq_true _ _ |>.mp h).1
              (Bool.and_eq_true _ _ |>.mp h).2
            simp only [Node.exec, ← prior_exec db g i, hi, ← prior_exec db g a, ha]
            change (topKSlice [⟨1,d,nf⟩] off len (metricRows j m rows)).map (children j cs rows) = _
            rw [topKSlice_eq_sort_slice (by simp) off len _ hc]
            exact sliceMetrics j m cs rows d nf off len
          · rfl
        · rfl
      · rfl
    · rfl

end SummonDB.DAG
