import SummonDB.Rewrite.Registry.Core
import SummonDB.Metadata.Width
import SummonDB.Semantics.NullLaws
import SummonDB.Semantics.Refinement.Sets

namespace SummonDB.DAG

/-!
# Semi-Join Key Pushdown Below Aggregate (`agg.semi-push`)

Pushes a semi-join whose predicate equates a grouping-key output column of a
non-global aggregate (with `sets = none` and a column group key `Expr.col k`)
against a right-hand column `c` directly below the aggregate:

```
  Join(.semi, col idx = col (wL + c), Aggregate(grp, a), r)
    ==>
  Aggregate(grp, Join(.semi, col k = col (wA + c), a, r))
```

Because `grp.keys` is non-empty and `grp.sets = none`, `Grouping.run` emits one
output row per distinct group key present in its input (and zero rows on an
empty input). Filtering the input by a predicate that depends solely on a
grouping-key column retains every matching group in full (preserving exact
group contents and first-seen key order) and drops every non-matching group
(including `NULL` groups, since SQL `=` rejects `NULL` on both sides).
-/

/-- Match an equality predicate equating a grouping-key output column `idx < numKeys`
    against a right-hand column `c` shifted by the aggregate output width `wL`. -/
def matchKeyEqRight (numKeys wL : Nat) : Pred → Option (Nat × Nat)
  | .eq (.col i) (.col j) =>
    if i < numKeys && wL ≤ j then some (i, j - wL)
    else if j < numKeys && wL ≤ i then some (j, i - wL)
    else none
  | _ => none

private theorem zipIdx_map_range_contains (xs : List Cell) :
    xs.zipIdx.map (fun x => if (List.range xs.length).contains x.2 then x.1 else Cell.null) =
      xs := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      List.contains_iff_mem, List.mem_range, hi2, ↓reduceIte]

theorem semiGrouping_run_none_nonempty (grp : Grouping)
    (hsets : grp.sets = none) (hne : grp.keys ≠ []) (t : Table) :
    grp.run t =
      (t.map (project grp.keys)).eraseDups.map fun gk =>
        gk ++ grp.calls.map fun call => call.run (t.filter fun r => project grp.keys r == gk) := by
  have hlen : grp.keys.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  have hrange : (List.range grp.keys.length).isEmpty = false := by
    cases h : grp.keys.length with
    | zero => exact absurd h hlen
    | succ n => simp [List.range_succ]
  have hkey : ∀ r : Row,
      ((project grp.keys r).zipIdx.map fun x =>
        if (List.range grp.keys.length).contains x.2 then x.1 else Cell.null) =
      project grp.keys r := fun r => by
    have hplen : (project grp.keys r).length = grp.keys.length := by simp [project]
    rw [← hplen]
    exact zipIdx_map_range_contains (project grp.keys r)
  unfold Grouping.run
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hrange, Bool.false_eq_true, ↓reduceIte, hkey]

private theorem matchKeyEqRight_test {numKeys wL idx c : Nat} {p : Pred}
    (hm : matchKeyEqRight numKeys wL p = some (idx, c))
    {gk aggCells b : Row} (hgk : gk.length = numKeys)
    (hout : (gk ++ aggCells).length = wL) :
    idx < numKeys ∧
      test p ((gk ++ aggCells) ++ b) = ((Row.atCol gk idx).sqlEq (Row.atCol b c)).accept := by
  cases p with
  | eq e1 e2 =>
    cases e1 with
    | col i =>
      cases e2 with
      | col j =>
        simp only [matchKeyEqRight] at hm
        by_cases h1 : i < numKeys ∧ wL ≤ j
        · have hb1 : (decide (i < numKeys) && decide (wL ≤ j)) = true := by
            simp [h1.1, h1.2]
          simp only [hb1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          have hi_gk : i < gk.length := by omega
          have hi_out : i < (gk ++ aggCells).length := by simp; omega
          have hj_out : (gk ++ aggCells).length ≤ j := by omega
          refine ⟨h1.1, ?_⟩
          simp only [test, Pred.eval, Expr.eval, Row.atCol,
            List.getElem?_append_left hi_out, List.getElem?_append_left hi_gk,
            List.getElem?_append_right hj_out, hout]
        · have hb1 : (decide (i < numKeys) && decide (wL ≤ j)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp h1
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hm
          by_cases h2 : j < numKeys ∧ wL ≤ i
          · have hb2 : (decide (j < numKeys) && decide (wL ≤ i)) = true := by
              simp [h2.1, h2.2]
            simp only [hb2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            have hj_gk : j < gk.length := by omega
            have hj_out : j < (gk ++ aggCells).length := by simp; omega
            have hi_out : (gk ++ aggCells).length ≤ i := by omega
            refine ⟨h2.1, ?_⟩
            simp only [test, Pred.eval, Expr.eval, Row.atCol,
              List.getElem?_append_left hj_out, List.getElem?_append_left hj_gk,
              List.getElem?_append_right hi_out, hout]
            exact congrArg Truth.accept (Cell.sqlEq_comm _ _)
          · have hb2 : (decide (j < numKeys) && decide (wL ≤ i)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              exact not_and_or.mp h2
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hm
            cases hm
      | _ => cases hm
    | _ => cases hm
  | _ => cases hm

private theorem semiPred_test {wA k c : Nat} (hk : k < wA) {r b : Row} (hr : r.length = wA) :
    test (.eq (.col k) (.col (wA + c))) (r ++ b) =
      ((Row.atCol r k).sqlEq (Row.atCol b c)).accept := by
  have hkr : k < r.length := by omega
  have hle : r.length ≤ wA + c := by omega
  simp only [test, Pred.eval, Expr.eval, Row.atCol,
    List.getElem?_append_left hkr, List.getElem?_append_right hle, hr, Nat.add_sub_cancel_left]

/-- Pushing a grouping-key equality semi-join below a non-global aggregate preserves
    the exact output table (including row order and `NULL` rejection semantics). -/
theorem grouping_semi_push (grp : Grouping) (p : Pred) (A R : Table)
    (wA idx k c : Nat)
    (hsets : grp.sets = none)
    (hwA : ∀ r ∈ A, r.length = wA)
    (hm : matchKeyEqRight grp.keys.length (grp.keys.length + grp.calls.length) p = some (idx, c))
    (hkey : grp.keys[idx]? = some (.col k))
    (hk : k < wA) :
    grp.run (joinRows .semi (.eq (.col k) (.col (wA + c))) A R) =
      joinRows .semi p (grp.run A) R := by
  have hidx : idx < grp.keys.length := (List.getElem?_eq_some_iff.mp hkey).1
  have hne : grp.keys ≠ [] := by
    intro h
    rw [h] at hidx
    exact Nat.not_lt_zero idx hidx
  let key : Row → Row := project grp.keys
  let semiPred : Pred := .eq (.col k) (.col (wA + c))
  let keepCell : Cell → Bool :=
    fun v => !(R.filter fun b => (v.sqlEq (Row.atCol b c)).accept).isEmpty
  let keepKey : Row → Bool := fun gk => keepCell (Row.atCol gk idx)
  have hkey_at : ∀ r : Row, Row.atCol (key r) idx = Row.atCol r k := fun r => by
    simp [key, Row.atCol, project, List.getElem?_map, hkey, Expr.eval]
  have hA' : joinRows .semi semiPred A R = A.filter (fun r => keepKey (key r)) := by
    simp only [joinRows, limitRows]
    apply List.filter_congr
    intro r hr
    have hfilt :
        (R.filter fun b => test semiPred (r ++ b)) =
        (R.filter fun b => ((Row.atCol r k).sqlEq (Row.atCol b c)).accept) :=
      List.filter_congr (fun b _ => semiPred_test hk (hwA r hr))
    simp [keepKey, keepCell, hkey_at, hfilt]
  rw [hA', semiGrouping_run_none_nonempty grp hsets hne (A.filter fun r => keepKey (key r)),
      semiGrouping_run_none_nonempty grp hsets hne A]
  simp only [joinRows, limitRows, List.filter_map, Function.comp_def]
  have hkeys_eq :
      ((A.filter fun r => keepKey (key r)).map key).eraseDups =
      (A.map key).eraseDups.filter (fun gk =>
        !(R.filter fun b =>
          test p ((gk ++ grp.calls.map fun call => call.run (A.filter fun r => key r == gk)) ++ b)).isEmpty) := by
    have hfilt_eq :
        (A.map key).eraseDups.filter (fun gk =>
          !(R.filter fun b =>
            test p ((gk ++ grp.calls.map fun call => call.run (A.filter fun r => key r == gk)) ++ b)).isEmpty) =
        (A.map key).eraseDups.filter keepKey := by
      apply List.filter_congr
      intro gk hgk
      rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hgk) with ⟨r0, _, rfl⟩
      have hgk_len : (key r0).length = grp.keys.length := by simp [key, project]
      have hout_len :
          (key r0 ++ grp.calls.map fun call => call.run (A.filter fun r => key r == key r0)).length =
          grp.keys.length + grp.calls.length := by
        simp [hgk_len]
      have hrf :
          (R.filter fun b =>
            test p ((key r0 ++ grp.calls.map fun call => call.run (A.filter fun r => key r == key r0)) ++ b)) =
          (R.filter fun b => ((Row.atCol (key r0) idx).sqlEq (Row.atCol b c)).accept) :=
        List.filter_congr (fun b _ => (matchKeyEqRight_test hm hgk_len hout_len).2)
      simp only [keepKey, keepCell, hrf]
    rw [hfilt_eq, FilterLaws.filter_eraseDups, List.filter_map]
    rfl
  change
    ((A.filter fun r => keepKey (key r)).map key).eraseDups.map (fun gk =>
      gk ++ grp.calls.map fun call => call.run ((A.filter fun r => keepKey (key r)).filter fun r => key r == gk)) =
    ((A.map key).eraseDups.filter (fun gk =>
      !(R.filter fun b =>
        test p ((gk ++ grp.calls.map fun call => call.run (A.filter fun r => key r == gk)) ++ b)).isEmpty)).map
      (fun gk => gk ++ grp.calls.map fun call => call.run (A.filter fun r => key r == gk))
  rw [← hkeys_eq]
  apply List.map_congr_left
  intro gk hgk
  have hkeep_gk : keepKey gk = true := by
    rcases List.mem_map.mp (SetEq.mem_eraseDups.mp hgk) with ⟨r0, hr0, rfl⟩
    exact (List.mem_filter.mp hr0).2
  have hgroup_eq :
      (A.filter fun r => keepKey (key r)).filter (fun r => key r == gk) =
      A.filter (fun r => key r == gk) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    cases heq : (key r == gk) with
    | false => simp
    | true =>
      have hreq : key r = gk := eq_of_beq heq
      simp [hreq, hkeep_gk]
  simp only [hgroup_eq]

/-- Certified `Expansion` pushing a key-equality semi-join below a non-global aggregate. -/
def aggSemiPush : Expansion where
  apply g n := match n with
    | .join .semi p l r =>
      match prior g l with
      | .aggregate grp a =>
        if grp.sets.isNone then
          let wL := grp.keys.length + grp.calls.length
          match matchKeyEqRight grp.keys.length wL p,
                read (tabulate rowWidthProperty.derive g) a with
          | some (idx, c), some wA =>
            match grp.keys[idx]? with
            | some (.col k) =>
              if k < wA then
                let semiPred := Pred.eq (.col k) (.col (wA + c))
                ⟨[.aggregate grp 0, .join .semi semiPred a r], 0⟩
              else .keep n
            | _ => .keep n
          | _, _ => .keep n
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | join kind p l r =>
      cases kind with
      | semi =>
        dsimp only
        split
        · next grp a hl =>
          split
          · next hsets =>
            have hsets' : grp.sets = none := Option.isNone_iff_eq_none.mp hsets
            split
            · next idx c wA hm hwA =>
              split
              · next k hkey =>
                split
                · next hk =>
                  have hwA' : ∀ row ∈ read (tables db g) a, row.length = wA :=
                    rowWidthProperty.correct db trivial g a wA hwA
                  change grp.run (joinRows .semi (.eq (.col k) (.col (wA + c)))
                    (read (tables db g) a) (read (tables db g) r)) =
                    joinRows .semi p (read (tables db g) l) (read (tables db g) r)
                  rw [← prior_exec db g l, hl]
                  exact grouping_semi_push grp p (read (tables db g) a) (read (tables db g) r)
                    wA idx k c hsets' hwA' hm hkey hk
                · rfl
              · rfl
            · rfl
          · rfl
        · rfl
      | _ => rfl
    | _ => rfl

/-- Registered exploration rule `agg.semi-push`. -/
def aggSemiPushRule : Rule :=
  .ofExpansion
    ⟨"agg.semi-push", "aggregate", [.explore], 32,
     fun | .join .semi .. => true | _ => false⟩
    aggSemiPush

end SummonDB.DAG
