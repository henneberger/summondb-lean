import SummonDB.Rules.Aggregate.Combine
import SummonDB.Rules.Aggregate.Distinct
import SummonDB.Rules.Aggregate.Simplify
import SummonDB.Rules.Join.Existence
import SummonDB.Rules.Materialization.Reuse

namespace SummonDB.DAG

/-- Separate a DISTINCT state from ordinary global measures, retaining filters. -/
def distinctSplit : Expansion where
  apply _ n := match n with
    | .aggregate ⟨[],none,a :: b :: cs⟩ i =>
      if a.distinct && (b :: cs).all (!·.distinct) then
        ⟨[.join .inner (.const true) 0 1,
          .aggregate {calls := [a]} (i+1), .aggregate {calls := b :: cs} i],0⟩
      else .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next a b cs i =>
      split
      · exact combineScalars [a] (b :: cs) (read (tables db g) i)
      · rfl
    · rfl

/-- (x, abs x) is injective in x even for NULL. Compute the redundant
    expression once per output group instead of once per input row. -/
def injectiveKey : Expansion where
  apply _ n := match n with
    | .aggregate ⟨[e, .abs f],none,cs⟩ i =>
      if e = f then
        ⟨[.project ([.col 0, .abs (.col 0)] ++
            (List.range cs.length).map (fun j => Expr.col (1+j))) 0,
          .aggregate ⟨[e],none,cs⟩ i],0⟩
      else .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next e f cs i =>
      split
      · next h =>
        subst f
        apply Grouping.restoreKeys ⟨[e,.abs e],none,cs⟩ [e] [.col 0,.abs (.col 0)]
          (read (tables db g) i) rfl (by simp) (by simp)
        · intro r tail
          rfl
        · intro a ha b hb he
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
          obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
          change [e.eval x,(e.eval x).absolute] = [e.eval y,(e.eval y).absolute] at he
          exact congrArg (fun c => [c]) (List.cons.inj he).1
      · rfl
    · rfl

private def Node.isGroupedInput : Node → Bool
  | .aggregate .. => true
  | _ => false

/-- Deduplicate the probe domain before computing an aggregate over a semi join. -/
def restrictDomain : Expansion where
  apply g n := match n with
    | .aggregate s i => match prior g i with
      | .join .semi p a b =>
        match read (tabulate rowWidthProperty.derive g) b with
        | some (w+1) =>
          if (prior g b).isGroupedInput then .keep n else
            ⟨[.aggregate s 0, .join .semi p (a+1) 0, .aggregate (distinctGroup (w+1)) b],0⟩
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next s i =>
      split
      · next p a b hi =>
        split
        · next w hw =>
          split
          · rfl
          let l := read (tables db g) a
          let r := read (tables db g) b
          change s.run (joinRows .semi p l ((distinctGroup (w+1)).run r)) =
            s.run (read (tables db g) i)
          rw [distinctGroup_sound _ r (Nat.succ_ne_zero _) (rowWidthProperty.correct db trivial g b _ hw),
            ← existence_drop_distinct .semi (.inl rfl), ← prior_exec db g i, hi]
          rfl
        · rfl
      · rfl
    · rfl

private theorem splitSemi (p : Pred) (l r : Table) (u v : Nat)
    (hl : ∀ x ∈ l, List.length x = u+1) (hr : ∀ x ∈ r, List.length x = v+1) :
    joinRows .semi p ((distinctGroup (u+1)).run l) ((distinctGroup (v+1)).run r) =
      (distinctGroup (u+1)).run (joinRows .semi p l r) := by
  rw [distinctGroup_sound _ l (Nat.succ_ne_zero _) hl,
      distinctGroup_sound _ r (Nat.succ_ne_zero _) hr,
      ← existence_drop_distinct .semi (.inl rfl)]
  have hf : ∀ x ∈ joinRows .semi p l r, List.length x = u+1 :=
    fun x hx => hl x (List.mem_filter.mp hx).1
  rw [distinctGroup_sound _ _ (Nat.succ_ne_zero _) hf]
  simp only [joinRows, FilterLaws.filter_eraseDups]

def distinctComponents : Expansion where
  apply g n := match n with
    | .aggregate s i => match prior g i with
      | .join .semi p a b =>
        match read (tabulate rowWidthProperty.derive g) a, read (tabulate rowWidthProperty.derive g) b with
        | some (u+1), some (v+1) =>
          if s = distinctGroup (u+1) then
            ⟨[.join .semi p 0 1, .aggregate s (a+1), .aggregate (distinctGroup (v+1)) b],0⟩
          else .keep n
        | _, _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next s i =>
      split
      · next p a b hi =>
        split
        · next u v hu hv =>
          split
          · next h =>
            subst s
            simp only [Node.exec, ← prior_exec db g i, hi]
            exact splitSemi p _ _ u v (rowWidthProperty.correct db trivial g a _ hu)
              (rowWidthProperty.correct db trivial g b _ hv)
          · rfl
        · rfl
      · rfl
    · rfl

/-- Reuse the materialized aggregate on the left of a semi join. -/
def semiSink : Expansion where
  apply g n := match n with
    | .join .semi p a b => match prior g a with
      | .aggregate s i => match Rules.Materialization.cached g (.aggregate s i) with
        | some k => .keep (.join .semi p k.val b)
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next p a b =>
      split
      · next s i ha =>
        split
        · next k _ =>
          change joinRows .semi p (read (tables db g) k.val) (read (tables db g) b) =
            joinRows .semi p (read (tables db g) a) (read (tables db g) b)
          rw [k.property db, ← prior_exec db g a, ha]
        · rfl
      · rfl
    · rfl

private theorem firstDistinct (t : Table) : t.eraseDups.take 1 = t.take 1 := by
  cases t with
  | nil => rfl
  | cons a xs =>
    have h := SummonDB.eraseDups_append [a] xs
    rw [List.singleton_append] at h
    rw [h]
    rfl

/-- Unordered FIRST over UNION DISTINCT stops after the first row. -/
def limitedDistinct : Expansion where
  apply g n := match n with
    | .sort [] 0 (some 1) i => match prior g i with
      | .union false a b => ⟨[.sort [] 0 (some 1) 0, .union true a b],0⟩
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next i =>
      split
      · next a b hi =>
        simp only [Node.exec, ← prior_exec db g i, hi]
        exact (firstDistinct (read (tables db g) a ++ read (tables db g) b)).symm
      · rfl
    · rfl

private theorem avgMeasure_eq (es : List Expr) (e : Expr) (t : Table) :
    Grouping.run {calls := [{fn := .avg (e.substCols es)}]} t =
      Grouping.run {calls := [{fn := .avg e}]} (t.map (project es)) := by
  have hn : numbers (e.substCols es) t = numbers e (t.map (project es)) := by
    simp only [numbers, List.filterMap_map, Function.comp_def, Expr.subst_eval]
  simp only [scalarColumns, List.map_cons, List.map_nil, AggCall.run,
    FilterLaws.filter_const_true, orderRows, List.isEmpty_nil, ↓reduceIte,
    Bool.false_eq_true, Aggregate.eval, avg, hn]

/-- Expand an AVG measure through the projection defining its input expressions. -/
def expandMeasure : Expansion where
  apply g n := match n with
    | .aggregate ⟨[],none,[⟨.avg e,false,.const true,[]⟩]⟩ i =>
      match prior g i with
      | .project es j => .keep (.aggregate {calls := [{fn := .avg (e.substCols es)}]} j)
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next e i =>
      split
      · next es j hi =>
        simp only [Node.exec, ← prior_exec db g i, hi]
        exact avgMeasure_eq es e _
      · rfl
    · rfl

private def sortOneArgs? : Node → Option (List SortKey × Nat × Nat)
  | .sort ks a (some 1) s => some (ks, a, s)
  | _ => none

private theorem sortOneArgs?_eq_some {n : Node} {ks : List SortKey} {a s : Nat}
    (h : sortOneArgs? n = some (ks, a, s)) : n = .sort ks a (some 1) s := by
  cases n with
  | sort ks' a' f' s' =>
    cases f' with
    | none => cases h
    | some k =>
      cases k with
      | zero => cases h
      | succ k' =>
        cases k' with
        | zero =>
          simp only [sortOneArgs?, Option.some.injEq, Prod.mk.injEq] at h
          rw [h.1, h.2.1, h.2.2]
        | succ _ => cases h
  | _ => cases h

/-- Ordered discrete percentiles represented by two one-row rank slices
    use one stable sorted producer, including when ties straddle the ranks. -/
def fuseRanks : Expansion where
  apply g n := match n with
    | .join .inner (.const true) i j =>
      match sortOneArgs? (prior g i), sortOneArgs? (prior g j) with
      | some (ks, a, s), some (ls, b, t) =>
        if s = t ∧ ks = ls ∧ ks ≠ [] ∧ a ≠ b then
          ⟨[.join .inner (.const true) 0 1, .sort [] a (some 1) 1,
            .sort [] b (some 1) 0, .sort ks 0 none s],0⟩
        else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next i j =>
      split
      · next ks a s ls b t hi hj =>
        have hi' := sortOneArgs?_eq_some hi
        have hj' := sortOneArgs?_eq_some hj
        split
        · next h =>
          obtain ⟨hs,hk,_,_⟩ := h
          subst t ls
          simp only [Node.exec, ← prior_exec db g i, hi', ← prior_exec db g j, hj']
          rfl
        · rfl
      · rfl
    · rfl

/-- Retain the series identifier in the grouping key, and extract the
    derived dimension once after aggregation. The identifier distinguishes
    groups even when two records contain equal or missing fields. -/
def lateDimension : Expansion where
  apply _ n := match n with
    | .aggregate ⟨[e,.call op f (.lit b)],none,cs⟩ i =>
      if e = f then
        ⟨[.project ([.col 0,.call op (.col 0) (.lit b)] ++
            (List.range cs.length).map (fun j => Expr.col (1+j))) 0,
          .aggregate ⟨[e],none,cs⟩ i],0⟩
      else .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next e op f b cs i =>
      split
      · next h =>
        subst f
        apply Grouping.restoreKeys ⟨[e,.call op e (.lit b)],none,cs⟩ [e]
          [.col 0,.call op (.col 0) (.lit b)] (read (tables db g) i) rfl (by simp) (by simp)
        · intro r tail
          rfl
        · intro a ha y hy he
          obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
          obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
          change [e.eval r,op.eval (e.eval r) b] = [e.eval s,op.eval (e.eval s) b] at he
          exact congrArg (fun c => [c]) (List.cons.inj he).1
      · rfl
    · rfl

end SummonDB.DAG
