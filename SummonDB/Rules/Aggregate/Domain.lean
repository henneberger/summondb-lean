import SummonDB.Rules.Aggregate.Combine
import SummonDB.Rules.Aggregate.Distinct
import SummonDB.Rules.Aggregate.Simplify
import SummonDB.Rules.Aggregate.SemiPush
import SummonDB.Rules.Join.Existence
import SummonDB.Rules.Materialization.Reuse
import SummonDB.Metadata.Properties.MatchBounds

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

/-! ## Inner-Join Aggregate Domain Restriction

Restricts a grouped aggregate on the left side of an inner join (either bare
`.aggregate grp a` or projected `.project es (.aggregate grp a)`) to the
deduplicated matching join keys from the right input `r`:

```
  Join(.inner, p, Aggregate(grp, a), r)
    ==>
  Join(.inner, p, Aggregate(grp, Join(.semi, col k = col wA, a, Distinct(Project([col c], r)))), r)
```
and symmetrically when the aggregate is wrapped by a `.project es` that forwards
the grouping-key column `idx` to output column `outCol`.

Preserves exact output rows (including multiplicities, row order, and NULL semantics).
-/

/-- Match a top-level conjunct of `p` equating an aggregate grouping-key column
    (optionally forwarded through projection `es?`) against a right-input column `c`. -/
def findAggKeyEqRight (numKeys wL : Nat) (es? : Option (List Expr)) (p : Pred) :
    Option (Nat × Nat) :=
  (splitConjuncts p).findSome? fun q =>
    match es? with
    | none => matchKeyEqRight numKeys wL q
    | some es =>
      match matchKeyEqRight wL wL q with
      | some (outCol, c) =>
        match es[outCol]? with
        | some (.col idx) => if idx < numKeys then some (idx, c) else none
        | _ => none
      | none => none

private theorem matchKeyEqRight_test_gen {wL outCol c : Nat} {q : Pred}
    (hm : matchKeyEqRight wL wL q = some (outCol, c))
    {row b : Row} (hrow : row.length = wL) :
    outCol < wL ∧
      test q (row ++ b) = ((Row.atCol row outCol).sqlEq (Row.atCol b c)).accept := by
  cases q with
  | eq e1 e2 =>
    cases e1 with
    | col i =>
      cases e2 with
      | col j =>
        simp only [matchKeyEqRight] at hm
        by_cases h1 : i < wL ∧ wL ≤ j
        · have hb1 : (decide (i < wL) && decide (wL ≤ j)) = true := by simp [h1.1, h1.2]
          simp only [hb1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          have hi : i < row.length := by omega
          have hj : row.length ≤ j := by omega
          refine ⟨h1.1, ?_⟩
          simp only [test, Pred.eval, Expr.eval, Row.atCol,
            List.getElem?_append_left hi, List.getElem?_append_right hj, hrow]
        · have hb1 : (decide (i < wL) && decide (wL ≤ j)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp h1
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hm
          by_cases h2 : j < wL ∧ wL ≤ i
          · have hb2 : (decide (j < wL) && decide (wL ≤ i)) = true := by simp [h2.1, h2.2]
            simp only [hb2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            have hj : j < row.length := by omega
            have hi : row.length ≤ i := by omega
            refine ⟨h2.1, ?_⟩
            simp only [test, Pred.eval, Expr.eval, Row.atCol,
              List.getElem?_append_left hj, List.getElem?_append_right hi, hrow]
            exact congrArg Truth.accept (Cell.sqlEq_comm _ _)
          · have hb2 : (decide (j < wL) && decide (wL ≤ i)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              exact not_and_or.mp h2
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hm
            cases hm
      | _ => cases hm
    | _ => cases hm
  | _ => cases hm

private theorem findAggKeyEqRight_sound {numKeys wL idx c : Nat} {es? : Option (List Expr)}
    {p : Pred} (hkw : es?.isNone = true → numKeys ≤ wL)
    (hm : findAggKeyEqRight numKeys wL es? p = some (idx, c)) :
    idx < numKeys ∧
      ∃ q ∈ splitConjuncts p,
        ∀ (g b : Row),
          (es?.elim g (fun es => project es g)).length = wL →
          test q (es?.elim g (fun es => project es g) ++ b) =
            ((Row.atCol g idx).sqlEq (Row.atCol b c)).accept := by
  unfold findAggKeyEqRight at hm
  obtain ⟨q, hqmem, hq⟩ := List.exists_of_findSome?_eq_some hm
  cases es? with
  | none =>
    have hkw' : numKeys ≤ wL := hkw rfl
    dsimp only at hq
    cases q with
    | eq e1 e2 =>
      cases e1 with
      | col i =>
        cases e2 with
        | col j =>
          simp only [matchKeyEqRight] at hq
          by_cases h1 : i < numKeys ∧ wL ≤ j
          · have hb1 : (decide (i < numKeys) && decide (wL ≤ j)) = true := by simp [h1.1, h1.2]
            simp only [hb1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩
            refine ⟨h1.1, .eq (.col i) (.col j), hqmem, fun g b hlen => ?_⟩
            dsimp only [Option.elim] at hlen ⊢
            have hi : i < g.length := by omega
            have hj : g.length ≤ j := by omega
            simp only [test, Pred.eval, Expr.eval, Row.atCol,
              List.getElem?_append_left hi, List.getElem?_append_right hj, hlen]
          · have hb1 : (decide (i < numKeys) && decide (wL ≤ j)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              exact not_and_or.mp h1
            simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hq
            by_cases h2 : j < numKeys ∧ wL ≤ i
            · have hb2 : (decide (j < numKeys) && decide (wL ≤ i)) = true := by simp [h2.1, h2.2]
              simp only [hb2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hq
              rcases hq with ⟨rfl, rfl⟩
              refine ⟨h2.1, .eq (.col i) (.col j), hqmem, fun g b hlen => ?_⟩
              dsimp only [Option.elim] at hlen ⊢
              have hj : j < g.length := by omega
              have hi : g.length ≤ i := by omega
              simp only [test, Pred.eval, Expr.eval, Row.atCol,
                List.getElem?_append_left hj, List.getElem?_append_right hi, hlen]
              exact congrArg Truth.accept (Cell.sqlEq_comm _ _)
            · have hb2 : (decide (j < numKeys) && decide (wL ≤ i)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                exact not_and_or.mp h2
              simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hq
              cases hq
        | _ => cases hq
      | _ => cases hq
    | _ => cases hq
  | some es =>
    dsimp only at hq
    cases hmq : matchKeyEqRight wL wL q with
    | none => simp [hmq] at hq
    | some pair =>
      rcases pair with ⟨outCol, c'⟩
      simp only [hmq] at hq
      cases hes : es[outCol]? with
      | none => simp [hes] at hq
      | some e =>
        cases e with
        | col idx' =>
          simp only [hes] at hq
          split at hq
          · next hlt =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩
            refine ⟨hlt, q, hqmem, fun g b hlen => ?_⟩
            dsimp only [Option.elim] at hlen ⊢
            rw [(matchKeyEqRight_test_gen hmq hlen).2]
            have hat : Row.atCol (project es g) outCol = Row.atCol g idx' := by
              simp [Row.atCol, project, List.getElem?_map, hes, Expr.eval]
            rw [hat]
          · cases hq
        | _ => simp [hes] at hq

private theorem semi_distinct_proj_eq (wA k c : Nat) (hk : k < wA) (A R : Table)
    (hwA : ∀ x ∈ A, x.length = wA) :
    joinRows .semi (.eq (.col k) (.col wA)) A
      ((distinctGroup 1).run (R.map (project [.col c]))) =
    joinRows .semi (.eq (.col k) (.col (wA + c))) A R := by
  have hprojLen : ∀ y ∈ R.map (project [.col c]), y.length = 1 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
    simp [project]
  rw [distinctGroup_sound 1 (R.map (project [.col c])) (by decide) hprojLen,
      ← existence_drop_distinct .semi (.inl rfl)]
  simp only [joinRows, limitRows]
  apply List.filter_congr
  intro x hx
  have hxl : x.length = wA := hwA x hx
  have hkl : k < x.length := by omega
  have hle : x.length ≤ wA + c := by omega
  have hle0 : x.length ≤ wA := by omega
  have hf_eq :
      (R.filter fun b => test (.eq (.col k) (.col wA)) (x ++ project [.col c] b)) =
      (R.filter fun b => test (.eq (.col k) (.col (wA + c))) (x ++ b)) := by
    apply List.filter_congr
    intro b _
    simp only [test, Pred.eval, Expr.eval, Row.atCol, project,
      List.map_cons, List.map_nil, List.getElem?_append_left hkl,
      List.getElem?_append_right hle0, List.getElem?_append_right hle, hxl,
      Nat.sub_self, Nat.add_sub_cancel_left]
    rfl
  rw [List.filter_map]
  simp only [Function.comp_def]
  rw [hf_eq]
  cases R.filter fun b => test (.eq (.col k) (.col (wA + c))) (x ++ b) <;> rfl

private theorem grouping_run_row_len (grp : Grouping) (A : Table) (hsets : grp.sets = none)
    {row : Row} (hrow : row ∈ grp.run A) :
    row.length = grp.keys.length + grp.calls.length := by
  unfold Grouping.run at hrow
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hrow
  split at hrow
  · rcases List.mem_singleton.mp hrow with rfl
    simp [List.length_map]
  · rcases List.mem_map.mp hrow with ⟨gk, hgk, rfl⟩
    rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hgk) with ⟨r0, _, rfl⟩
    simp [List.length_append, List.length_map, project]

private theorem flatMap_filter_eq {α β : Type} (xs : List α) (keep : α → Bool)
    (g : α → List β) (hzero : ∀ x ∈ xs, keep x = false → g x = []) :
    (xs.filter keep).flatMap g = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun y hy => hzero y (List.mem_cons_of_mem x hy))
    rw [List.filter_cons, List.flatMap_cons]
    cases hk : keep x with
    | true => simp [List.flatMap_cons, ih']
    | false => simp [hzero x (List.mem_cons_self ..) hk, ih']

/-- Exact soundness of restricting an inner-joined grouped aggregate (optionally wrapped
    by a projection forwarding a grouping key) to the deduplicated right-side join keys. -/
theorem innerJoin_restrict_agg_domain
    (p : Pred) (grp : Grouping) (A R : Table) (wA wL idx k c : Nat)
    (es? : Option (List Expr))
    (hsets : grp.sets = none)
    (hkw : es?.isNone = true → grp.keys.length ≤ wL)
    (hwA : ∀ x ∈ A, x.length = wA)
    (hkey : grp.keys[idx]? = some (.col k))
    (hk : k < wA)
    (hlen : ∀ g ∈ grp.run A, (es?.elim g (fun es => project es g)).length = wL)
    (hmatch : findAggKeyEqRight grp.keys.length wL es? p = some (idx, c)) :
    let rKeys := (distinctGroup 1).run (R.map (project [.col c]))
    let restricted := grp.run (joinRows .semi (.eq (.col k) (.col wA)) A rKeys)
    let outL := es?.elim restricted (fun es => restricted.map (project es))
    let origL := es?.elim (grp.run A) (fun es => (grp.run A).map (project es))
    joinRows .inner p outL R = joinRows .inner p origL R := by
  dsimp only
  obtain ⟨hidx, q, hqmem, hqtest⟩ := findAggKeyEqRight_sound hkw hmatch
  have hmSemi :
      matchKeyEqRight grp.keys.length (grp.keys.length + grp.calls.length)
        (.eq (.col idx) (.col (grp.keys.length + grp.calls.length + c))) = some (idx, c) := by
    simp [matchKeyEqRight, hidx]
  rw [semi_distinct_proj_eq wA k c hk A R hwA,
      grouping_semi_push grp (.eq (.col idx) (.col (grp.keys.length + grp.calls.length + c)))
        A R wA idx k c hsets hwA hmSemi hkey hk]
  let f : Row → Row := fun g => es?.elim g (fun es => project es g)
  have hmap_eq : ∀ t : Table, es?.elim t (fun es => t.map (project es)) = t.map f := by
    intro t
    cases es? <;> simp [f]
  rw [hmap_eq, hmap_eq]
  simp only [joinRows, limitRows, List.flatMap_map, List.filter_flatMap, List.filter_map,
    Function.comp_def]
  apply flatMap_filter_eq
  intro g hg hemp
  simp only [Bool.not_eq_false', List.isEmpty_iff] at hemp
  have hglen : g.length = grp.keys.length + grp.calls.length :=
    grouping_run_row_len grp A hsets hg
  have hnil : (R.filter fun b => test p (f g ++ b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b hb htp
    have htq : test q (f g ++ b) = true := test_of_mem_splitConjuncts htp hqmem
    rw [hqtest g b (hlen g hg)] at htq
    have hnone : b ∉ R.filter fun b =>
        test (.eq (.col idx) (.col (grp.keys.length + grp.calls.length + c))) (g ++ b) := by
      rw [hemp]; simp
    have hfb : test (.eq (.col idx) (.col (grp.keys.length + grp.calls.length + c))) (g ++ b) = false := by
      cases ht : test (.eq (.col idx) (.col (grp.keys.length + grp.calls.length + c))) (g ++ b) with
      | false => rfl
      | true => exact False.elim (hnone (List.mem_filter.mpr ⟨hb, ht⟩))
    have hidxg : idx < g.length := by omega
    have hle : g.length ≤ grp.keys.length + grp.calls.length + c := by omega
    simp only [test, Pred.eval, Expr.eval, Row.atCol,
      List.getElem?_append_left hidxg, List.getElem?_append_right hle, hglen,
      Nat.add_sub_cancel_left] at hfb
    change ((Row.atCol g idx).sqlEq (Row.atCol b c)).accept = false at hfb
    rw [hfb] at htq
    cases htq
  simp [hnil]

private def isSemiNode : Node → Bool
  | .join .semi .. => true
  | _ => false

/-- Certified `Expansion` pushing a deduplicated key semi-join from the right side of an
    inner join below a grouped aggregate (bare or wrapped in a key-forwarding projection)
    on the left side. -/
def restrictAggDomainJoin : Expansion where
  apply g n := match n with
    | .join .inner p l r =>
      let widths := tabulate rowWidthProperty.derive g
      match prior g l with
      | .aggregate grp a =>
        if grp.sets.isNone && !isSemiNode (prior g a) then
          let wL := grp.keys.length + grp.calls.length
          match findAggKeyEqRight grp.keys.length wL none p, read widths a with
          | some (idx, c), some wA =>
            match grp.keys[idx]? with
            | some (.col k) =>
              if k < wA then
                ⟨[.join .inner p 0 (r + 4),
                  .aggregate grp 0,
                  .join .semi (.eq (.col k) (.col wA)) (a + 2) 0,
                  .aggregate (distinctGroup 1) 0,
                  .project [.col c] r], 0⟩
              else .keep n
            | _ => .keep n
          | _, _ => .keep n
        else .keep n
      | .project es aggRef =>
        match prior g aggRef with
        | .aggregate grp a =>
          if grp.sets.isNone && !isSemiNode (prior g a) then
            let wL := es.length
            match findAggKeyEqRight grp.keys.length wL (some es) p, read widths a with
            | some (idx, c), some wA =>
              match grp.keys[idx]? with
              | some (.col k) =>
                if k < wA then
                  ⟨[.join .inner p 0 (r + 5),
                    .project es 0,
                    .aggregate grp 0,
                    .join .semi (.eq (.col k) (.col wA)) (a + 2) 0,
                    .aggregate (distinctGroup 1) 0,
                    .project [.col c] r], 0⟩
                else .keep n
              | _ => .keep n
            | _, _ => .keep n
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | join kind p l r =>
      cases kind with
      | inner =>
        dsimp only
        cases hl : prior g l with
        | aggregate grp a =>
          dsimp only
          split
          · next hcond =>
            simp only [Bool.and_eq_true] at hcond
            have hsets : grp.sets = none := Option.isNone_iff_eq_none.mp hcond.1
            cases hm : findAggKeyEqRight grp.keys.length (grp.keys.length + grp.calls.length) none p with
            | none => rfl
            | some pair =>
              rcases pair with ⟨idx, c⟩
              cases hwA : read (tabulate rowWidthProperty.derive g) a with
              | none => rfl
              | some wA =>
                dsimp only
                cases hkopt : grp.keys[idx]? with
                | none => rfl
                | some ke =>
                  cases ke with
                  | col k =>
                    dsimp only
                    split
                    · next hk =>
                      have hwA' : ∀ x ∈ read (tables db g) a, x.length = wA :=
                        rowWidthProperty.correct db trivial g a wA hwA
                      have hlen : ∀ row ∈ grp.run (read (tables db g) a),
                          row.length = grp.keys.length + grp.calls.length :=
                        fun _ hrow => grouping_run_row_len grp _ hsets hrow
                      have hmain := innerJoin_restrict_agg_domain p grp
                        (read (tables db g) a) (read (tables db g) r)
                        wA (grp.keys.length + grp.calls.length) idx k c none
                        hsets (fun _ => Nat.le_add_right _ _) hwA' hkopt hk hlen hm
                      have hl_exec : read (tables db g) l = grp.run (read (tables db g) a) := by
                        rw [← prior_exec db g l, hl]; rfl
                      simpa [Replacement.result, tables_cons, read_cons, Node.exec, hl_exec] using hmain
                    · rfl
                  | _ => rfl
          · rfl
        | project es aggRef =>
          dsimp only
          cases hagg : prior g aggRef with
          | aggregate grp a =>
            dsimp only
            split
            · next hcond =>
              simp only [Bool.and_eq_true] at hcond
              have hsets : grp.sets = none := Option.isNone_iff_eq_none.mp hcond.1
              cases hm : findAggKeyEqRight grp.keys.length es.length (some es) p with
              | none => rfl
              | some pair =>
                rcases pair with ⟨idx, c⟩
                cases hwA : read (tabulate rowWidthProperty.derive g) a with
                | none => rfl
                | some wA =>
                  dsimp only
                  cases hkopt : grp.keys[idx]? with
                  | none => rfl
                  | some ke =>
                    cases ke with
                    | col k =>
                      dsimp only
                      split
                      · next hk =>
                        have hwA' : ∀ x ∈ read (tables db g) a, x.length = wA :=
                          rowWidthProperty.correct db trivial g a wA hwA
                        have hlen : ∀ row ∈ grp.run (read (tables db g) a),
                            (project es row).length = es.length := fun _ _ => by simp [project]
                        have hmain := innerJoin_restrict_agg_domain p grp
                          (read (tables db g) a) (read (tables db g) r)
                          wA es.length idx k c (some es)
                          hsets (by simp) hwA' hkopt hk hlen hm
                        have hagg_exec : read (tables db g) aggRef = grp.run (read (tables db g) a) := by
                          rw [← prior_exec db g aggRef, hagg]; rfl
                        have hl_exec : read (tables db g) l =
                            (grp.run (read (tables db g) a)).map (project es) := by
                          rw [← prior_exec db g l, hl]
                          change (read (tables db g) aggRef).map (project es) = _
                          rw [hagg_exec]
                        simpa [Replacement.result, tables_cons, read_cons, Node.exec, hl_exec] using hmain
                      · rfl
                    | _ => rfl
            · rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

/-- Exploration rule for inner-join aggregate domain restriction (`agg.domain-join`). -/
def restrictAggDomainJoinRule : Rule :=
  .ofExpansion
    ⟨"agg.domain-join", "aggregate", [.explore], 29,
     fun | .join .inner .. => true | _ => false⟩
    restrictAggDomainJoin

end SummonDB.DAG
