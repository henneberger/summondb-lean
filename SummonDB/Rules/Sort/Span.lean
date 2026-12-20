import SummonDB.Metadata.Ordering.TopK
import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs

namespace SummonDB.DAG.Spans

/-- A span whose leading key is constant needs only suffix comparisons. -/
private def sortSpan (k : SortKey) (ks : List SortKey) (t : Table) :
    {out : Table // out = orderRows (k :: ks) t} :=
  let v := Row.atCol (t.headD []) k.col
  if h : t.all (fun r => Row.atCol r k.col == v) then
    ⟨t.mergeSort (fun a b => compareRows a b ks != .gt), by
      let A := {r : Row // r ∈ t}
      let cmp := fun a b : A => compareRows a.val b.val ks != .gt
      have hv (a : A) : Row.atCol a.val k.col = v :=
        eq_of_beq (List.all_eq_true.mp h _ a.property)
      have hc (a b : A) : cmp a b = (compareRows a.val b.val (k :: ks) != .gt) := by
        simp [cmp, compareRows, SortKey.compareRows, hv a, hv b]
      have ht : t.attach.map Subtype.val = t := by
        rw [List.map_attach_eq_pmap]
        simp
      have h₁ := List.mergeSort_map_comm (@Subtype.val Row (· ∈ t)) cmp
        (fun a b => compareRows a b ks != .gt) (fun _ _ => rfl) t.attach
      have h₂ := List.mergeSort_map_comm (@Subtype.val Row (· ∈ t)) cmp
        (fun a b => compareRows a b (k :: ks) != .gt) (fun x y => (hc x y).symm) t.attach
      rw [ht] at h₁ h₂
      exact h₁.symm.trans h₂⟩
  else ⟨_, rfl⟩

/-- Split the two contiguous spans at the stable mergesort boundary. The
    original comparator resolves all ties during the final merge. -/
def incremental (k : SortKey) (ks : List SortKey) (t : Table) :
    {out : Table // out = orderRows (k :: ks) t} :=
  match t with
  | a :: b :: xs =>
    let halves := List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩
    let l := sortSpan k ks halves.1.val
    let r := sortSpan k ks halves.2.val
    ⟨List.merge l.val r.val (fun x y => compareRows x y (k :: ks) != .gt), by
      rw [l.property, r.property]
      simp only [orderRows, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      conv => rhs; rw [List.mergeSort]
      all_goals rfl⟩
  | _ => ⟨_, rfl⟩

/-- The two spans can be concatenated when every left row precedes the
    first sorted right row. Ties stay left-first. -/
private theorem merge_append (le : Row → Row → Bool) (l r : Table)
    (h : r.head?.all (fun y => l.all (fun x => le x y)) = true) :
    l ++ r = l.merge r le := by
  cases r with
  | nil => simp
  | cons y ys =>
    change l.all (fun x => le x y) = true at h
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      rw [List.merge, if_pos h.1, List.cons_append, ih h.2]

private def splitPlan (schema : Schema) (k : SortKey) (ks : List SortKey) (t : Table) :
    Option {pair : Table × Table // pair.1 ++ pair.2 = orderRows (k :: ks) t} :=
  match t with
  | a :: b :: xs =>
    let halves := List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩
    let left := halves.1.val
    let right := halves.2.val
    if left.all (fun x => Row.atCol x k.col == Row.atCol a k.col) &&
        right.all (fun x => Row.atCol x k.col == Row.atCol (right.headD []) k.col) &&
        schema.sortable (k :: ks) then
      let l := sortSpan k ks left
      let r := sortSpan k ks right
      let leRows := fun x y => compareRows x y (k :: ks) != .gt
      if h : r.val.head?.all (fun y => l.val.all (fun x => leRows x y)) then
        some ⟨(l.val,r.val), by
          exact (merge_append leRows l.val r.val h).trans
            (incremental k ks (a :: b :: xs)).property⟩
      else none
    else none
  | _ => none

def splitSpanUnion : Expansion where
  apply g n := match n with
    | .sort (k :: ks) 0 none i => match prior g i with
      | .values schema t => match splitPlan schema k ks t with
        | some pair => ⟨[.union true 0 1, .values schema pair.val.1, .values schema pair.val.2],0⟩
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next k ks i =>
      split
      · next schema t hi =>
        split
        · next pair _ =>
          simp only [Node.exec, ← prior_exec db g i, hi]
          exact pair.property
        · rfl
      · rfl
    · rfl

end SummonDB.DAG.Spans
