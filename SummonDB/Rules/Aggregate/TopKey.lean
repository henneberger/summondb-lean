import Mathlib.Data.List.Nodup
import SummonDB.Rules.Aggregate.Winners
import SummonDB.Rules.Join.Elimination
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Metadata.Ordering.TopK

namespace SummonDB.DAG.Winners

private def keys (j : Nat) (t : Table) :=
  (t.map (project [.col j])).eraseDups

private def grouped (j : Nat) (cs : List AggCall) : Grouping :=
  {keys := [.col j], calls := cs}

private theorem grouped_eq (j : Nat) (cs : List AggCall) (t : Table) :
    (grouped j cs).run t = (keys j t).map (attachPayload j cs t) := by
  unfold grouped Grouping.run
  simp only [Option.getD_none,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    zipIdx_proj_range]
  change (keys j t).map (fun k => k ++ cs.map (fun c =>
    c.run (t.filter fun r => project [.col j] r == k))) = _
  apply List.map_congr_left
  intro k hk
  have hm : k ∈ t.map (project [.col j]) := SetEq.mem_eraseDups.mp hk
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
  rfl

private theorem keyOf (j : Nat) (cs : List AggCall) (t : Table) (k : Row) (hk : k ∈ keys j t) :
    [Row.atCol (attachPayload j cs t k) 0] = k := by
  have hm : k ∈ t.map (project [.col j]) := SetEq.mem_eraseDups.mp hk
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
  rfl

private theorem unique (j : Nat) (cs : List AggCall) (t : Table) :
    ((grouped j cs).run t).Nodup := by
  rw [grouped_eq]
  refine List.Nodup.map_on ?_ (SetEq.nodup_eraseDups _)
  intro a ha b hb he
  exact (keyOf j cs t a ha).symm.trans
    ((congrArg (fun w => [Row.atCol w 0]) he).trans (keyOf j cs t b hb))

private theorem eligible (j : Nat) (cs : List AggCall) (t : Table)
    (w : Row) (hw : w ∈ (grouped j cs).run t) :
    w.length = 1 + cs.length ∧ group j t w ≠ [] := by
  rw [grouped_eq] at hw
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
  have hkey := keyOf j cs t k hk
  have hm : k ∈ t.map (project [.col j]) := SetEq.mem_eraseDups.mp hk
  obtain ⟨r,hr,hkr⟩ := List.mem_map.mp hm
  constructor
  · rw [← hkr]
    simp [attachPayload,project, Nat.add_comm]
  · have hmem : r ∈ group j t (attachPayload j cs t k) := by
      unfold group
      exact List.mem_filter.mpr ⟨hr,by rw [hkey,hkr]; exact beq_self_eq_true _⟩
    exact List.ne_nil_of_mem hmem

private def finish (j : Nat) (cs : List AggCall) (t : Table) (k : SortKey) (w : Row) :=
  if k.col < w.length then attachPayload j cs t w else w

private theorem finish_eq (j : Nat) (lead cs : List AggCall) (t : Table)
    (k : SortKey) (hk : k.col < 1 + lead.length) :
    ((grouped j lead).run t).map (finish j cs t k) = (grouped j (lead ++ cs)).run t := by
  rw [grouped_eq,grouped_eq,List.map_map]
  apply List.map_congr_left
  intro x hx
  have hw : attachPayload j lead t x ∈ (grouped j lead).run t := by
    rw [grouped_eq]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have hl := (eligible j lead t _ hw).1
  have hg : group j t (attachPayload j lead t x) = group j t x := by
    have h₁ := keyOf j lead t x hx
    have h₂ := keyOf j [] t x hx
    simp only [attachPayload,List.map_nil,List.append_nil] at h₂
    unfold group
    rw [h₁,h₂]
  simp only [Function.comp_apply,finish,hl,if_pos hk]
  change attachPayload j lead t x ++ cs.map (fun c => c.run (group j t (attachPayload j lead t x))) = _
  rw [hg]
  simp only [attachPayload,List.map_append,List.append_assoc]

private theorem rankFirst (j : Nat) (lead cs : List AggCall) (t : Table)
    (k : SortKey) (hk : k.col < 1 + lead.length) (off len : Nat) :
    (((orderRows [k] ((grouped j lead).run t)).drop off).take len).map (finish j cs t k) =
      ((orderRows [k] ((grouped j (lead ++ cs)).run t)).drop off).take len := by
  let leRows := fun a b : Row => compareRows a b [k] != .gt
  have hz (w : Row) : Row.atCol (finish j cs t k w) k.col = Row.atCol w k.col := by
    unfold finish
    split
    · next h => simp [attachPayload,Row.atCol,List.getElem?_append_left h]
    · rfl
  have hc (a b : Row) : leRows (finish j cs t k a) (finish j cs t k b) = leRows a b := by
    simp [leRows,compareRows,SortKey.compareRows,hz]
  rw [← finish_eq j lead cs t k hk,List.map_take,List.map_drop]
  exact congrArg (fun rows : Table => (rows.drop off).take len)
    (List.mergeSort_map_comm (finish j cs t k) leRows leRows hc ((grouped j lead).run t))

private theorem restore (w r : Row) :
    project (identityExprs w.length) (w ++ r) = w := by
  rw [project_append_left,project_identityExprs]
  simp [identityExprs,List.all_map,List.all_eq_true,exprColsBelow]

private theorem top_eq (j : Nat) (lead cs : List AggCall) (t : Table)
    (k : SortKey) (hk : k.col < 1 + lead.length) (off len : Nat)
    (hc : ∀ c ∈ cs, c.distinct = false) :
    let width := 1 + lead.length
    let top := ((orderRows [k] ((grouped j lead).run t)).drop off).take len
    (residual (identityExprs width) cs).run (joinRows .inner (lookupPred j width) top t) =
      ((orderRows [k] ((grouped j (lead ++ cs)).run t)).drop off).take len := by
  let width := 1 + lead.length
  let all := (grouped j lead).run t
  let top := ((orderRows [k] all).drop off).take len
  have hsub : top.Sublist (orderRows [k] all) :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hn : top.Nodup := List.Nodup.sublist hsub
    ((orderRows_perm [k] all).symm.nodup (unique j lead t))
  have hw (w : Row) (h : w ∈ top) : w.length = width ∧ group j t w ≠ [] :=
    eligible j lead t w ((orderRows_perm [k] all).mem_iff.mp (hsub.subset h))
  have hlen : (identityExprs width).length = width := by simp [identityExprs]
  have hg := gather (identityExprs width) cs j t top (by simp [identityExprs,width]) hn hc
    (fun w h => (hw w h).1.trans hlen.symm)
    (fun w h r => by rw [← (hw w h).1]; exact restore w r)
    (fun w h => (hw w h).2)
  rw [hlen] at hg
  refine hg.trans (Eq.trans ?_ (rankFirst j lead cs t k hk off len))
  apply List.map_congr_left
  intro w h
  unfold finish
  rw [if_pos (show k.col < w.length by rw [(hw w h).1]; exact hk)]

/-- Order a narrow first pass and join its winners back to the shared source.
    The second grouping retains the rank order and evaluates the remaining calls. -/
private def plan (j : Nat) (lead cs : List AggCall) (k : SortKey) (off len src : Nat) : Replacement :=
  let width := 1 + lead.length
  ⟨[.aggregate (residual (identityExprs width) cs) 0,
    .join .inner (lookupPred j width) 0 (src+2),
    .sort [k] off (some len) 0,
    .aggregate (grouped j lead) src],0⟩

private theorem plan_eq (db : DB) (g : Graph) (j : Nat) (lead cs : List AggCall)
    (k : SortKey) (off len src : Nat) (hk : k.col < 1 + lead.length)
    (hc : cs.all (!·.distinct) = true) :
    (plan j lead cs k off len src).result db g =
      ((orderRows [k] ((grouped j (lead ++ cs)).run (read (tables db g) src))).drop off).take len := by
  exact top_eq j lead cs (read (tables db g) src) k hk off len (by simpa [List.all_eq_true] using hc)

end SummonDB.DAG.Winners

namespace SummonDB.DAG
open Winners

def groupTopKey : Expansion where
  apply g n := match n with
    | .sort [⟨0,d,nf⟩] off (some len) i => match prior g i with
      | .aggregate ⟨[.col j],none,cs⟩ a =>
        if !cs.isEmpty && cs.all (!·.distinct) then plan j [] cs ⟨0,d,nf⟩ off len a
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next d nf off len i =>
      split
      · next j cs a hi =>
        split
        · next h =>
          simp only [Node.exec,← prior_exec db g i,hi]
          exact plan_eq db g j [] cs ⟨0,d,nf⟩ off len a (by simp) ((Bool.and_eq_true _ _).mp h).2
        · rfl
      · rfl
    · rfl

def metricFirst : Expansion where
  apply g n := match n with
    | .sort [⟨1,d,nf⟩] off (some len) i => match prior g i with
      | .aggregate ⟨[.col j],none,m :: cs⟩ a =>
        if !cs.isEmpty && cs.all (!·.distinct) then plan j [m] cs ⟨1,d,nf⟩ off len a
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next d nf off len i =>
      split
      · next j m cs a hi =>
        split
        · next h =>
          simp only [Node.exec,← prior_exec db g i,hi]
          exact plan_eq db g j [m] cs ⟨1,d,nf⟩ off len a (by simp) ((Bool.and_eq_true _ _).mp h).2
        · rfl
      · rfl
    · rfl

end SummonDB.DAG
