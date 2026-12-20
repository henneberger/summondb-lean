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
      conv => rhs; rw [List.mergeSort]⟩
  | _ => ⟨_, rfl⟩

private theorem append_merge (le : Row → Row → Bool) (l r : Table)
    (h : ∀ x ∈ l, ∀ y ∈ r, le x y = true) : l ++ r = l.merge r le := by
  cases r with
  | nil => simp
  | cons y ys =>
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.merge, if_pos (h x List.mem_cons_self y List.mem_cons_self), List.cons_append,
        ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private theorem equalHalves (le : Row → Row → Bool) (l r : Table) (h : l.length = r.length) :
    (l ++ r).mergeSort le = (l.mergeSort le).merge (r.mergeSort le) le := by
  have splitRows (xs : Table) (hn : 2 ≤ xs.length) :
      xs.mergeSort le = ((xs.take ((xs.length + 1) / 2)).mergeSort le).merge
        ((xs.drop ((xs.length + 1) / 2)).mergeSort le) le := by
    match xs with
    | [] => simp at hn
    | [_] => simp at hn
    | a :: b :: xs =>
      rw [List.mergeSort.eq_3]
      simp only [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]
  by_cases hz : l.length = 0
  · rw [List.length_eq_zero_iff.mp hz]
    simp
  · have hh : ((l ++ r).length + 1) / 2 = l.length := by rw [List.length_append]; omega
    rw [splitRows (l ++ r) (by rw [List.length_append]; omega),hh,List.take_left,List.drop_left]

private theorem suffix (k : SortKey) (hk : k.col = 0) (ks : List SortKey)
    (x : Cell) (es : List Expr) (t : Table) :
    orderRows (k :: ks) (t.map (project (.lit x :: es))) =
      (t.map (project (.lit x :: es))).mergeSort (fun a b => compareRows a b ks != .gt) := by
  let f := project (.lit x :: es)
  let cmp := fun a b => compareRows (f a) (f b) ks != .gt
  have h (a b : Row) : (compareRows (f a) (f b) (k :: ks) != .gt) = cmp a b := by
    have hx (r : Row) : Row.atCol (f r) k.col = x := by rw [hk]; rfl
    simp [cmp,compareRows,SortKey.compareRows,hx]
  exact (List.mergeSort_map_comm f cmp (fun a b => compareRows a b (k :: ks) != .gt)
    h t).symm.trans (List.mergeSort_map_comm f cmp (fun a b => compareRows a b ks != .gt) (fun _ _ => rfl) t)

/-- Projections of one source have equal lengths, so the two input spans
    coincide with the stable sort's first split even for an untyped database.
    Distinct ordered tags allow concatenation after sorting just the suffix. -/
private theorem tagged (k : SortKey) (hk : k.col = 0) (s : SortKey) (ks : List SortKey)
    (x y : Cell) (a b : List Expr) (t : Table) (h : k.compareRows [x] [y] = .lt) :
    let l := t.map (project (.lit x :: a))
    let r := t.map (project (.lit y :: b))
    orderRows (s :: ks) l ++ orderRows (s :: ks) r = orderRows (k :: s :: ks) (l ++ r) := by
  let l := t.map (project (.lit x :: a))
  let r := t.map (project (.lit y :: b))
  let leRows := fun u v => compareRows u v (k :: s :: ks) != .gt
  have ha := suffix k hk (s :: ks) x a t
  have hb := suffix k hk (s :: ks) y b t
  change (l.mergeSort leRows) = orderRows (s :: ks) l at ha
  change (r.mergeSort leRows) = orderRows (s :: ks) r at hb
  change orderRows (s :: ks) l ++ orderRows (s :: ks) r = (l ++ r).mergeSort leRows
  rw [← ha,← hb,equalHalves leRows l r (by simp [l,r])]
  apply append_merge
  intro u hu v hv
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hu)
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hv)
  have htag : k.compareRows (project (.lit x :: a) p) (project (.lit y :: b) q) = .lt := by
    unfold SortKey.compareRows at h ⊢
    rw [hk] at h ⊢
    exact h
  simp [leRows,compareRows,htag]

def splitSpanUnion : Expansion where
  apply g n := match n with
    | .sort (k :: s :: ks) 0 none i => match prior g i with
      | .union true l r => match prior g l, prior g r with
        | .project (.lit x :: a) src, .project (.lit y :: b) other =>
          if src = other ∧ k.col = 0 ∧ k.compareRows [x] [y] = .lt then
            ⟨[.union true 0 1, .sort (s :: ks) 0 none (l+1), .sort (s :: ks) 0 none r],0⟩
          else .keep n
        | _, _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next k s ks i =>
      split
      · next l r hi =>
        split
        · next x a src y b other hl hr =>
          split
          · next h =>
            obtain ⟨he,hk,ht⟩ := h
            subst other
            change orderRows (s :: ks) (read (tables db g) l) ++
              orderRows (s :: ks) (read (tables db g) r) =
              orderRows (k :: s :: ks) (read (tables db g) i)
            simp only [← prior_exec db g i,hi,Node.exec,setRows,↓reduceIte,
              ← prior_exec db g l,hl,← prior_exec db g r,hr]
            exact tagged k hk s ks x y a b (read (tables db g) src) ht
          · rfl
        · rfl
      · rfl
    · rfl

end SummonDB.DAG.Spans
