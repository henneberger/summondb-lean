import SummonDB.Rules.Aggregate.Distinct
import SummonDB.Rules.Predicate.Remap

namespace SummonDB.DAG.Winners

/-- The join prefixes each source row with its winning group key and, for
    metric ordering, one ranking value. Shift the residual calls past them. -/
private def shiftFn (width : Nat) : Aggregate → Aggregate
  | .count => .count
  | .countExpr e => .countExpr (exprShiftCols width e)
  | .sum e => .sum (exprShiftCols width e)
  | .avg e => .avg (exprShiftCols width e)
  | .min e => .min (exprShiftCols width e)
  | .max e => .max (exprShiftCols width e)

private theorem shiftFn_eq (key : Row) (t : Table) (fn : Aggregate) :
    (shiftFn key.length fn).eval (t.map (key ++ ·)) = fn.eval t := by
  have hn (e : Expr) :
      numbers (exprShiftCols key.length e) (t.map (key ++ ·)) = numbers e t := by
    simp only [numbers,List.filterMap_map,Function.comp_def,expr_eval_shiftCols_append]
  cases fn <;> simp [shiftFn,Aggregate.eval,avg,hn,count,present,List.filter_map,
    Function.comp_def,expr_eval_shiftCols_append]

private def shiftCall (width : Nat) (c : AggCall) : AggCall :=
  {fn := shiftFn width c.fn, filter := predShiftCols width c.filter}

private theorem shiftCall_eq (key : Row) (t : Table) (c : AggCall)
    (h : c.distinct = false) :
    (shiftCall key.length c).run (t.map (key ++ ·)) = c.run t := by
  conv => rhs; rw [← AggCall.run_strip_order c t]
  simp only [shiftCall,AggCall.run,List.filter_map,Function.comp_def,pred_test_shiftCols_append,
    h,orderRows,List.isEmpty_nil,↓reduceIte,Bool.false_eq_true,shiftFn_eq]

/-- Extract keys after expanding nonempty groups in the chosen order. -/
private theorem keysOfBlocks (key : Row → Row) (block : Row → Table) (ws : Table)
    (hn : ws.Nodup) (hne : ∀ w ∈ ws, block w ≠ [])
    (hk : ∀ w ∈ ws, ∀ r ∈ block w, key r = w) :
    ((ws.flatMap block).map key).eraseDups = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have h1 : ((block w).map key).eraseDups = [w] := by
      have he := hk w List.mem_cons_self
      cases hb : block w with
      | nil => exact (hne w List.mem_cons_self hb).elim
      | cons a rest =>
        rw [hb] at he
        have hf : (rest.map key).filter (fun y => ![w].elem y) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
          simp [he r (List.mem_cons_of_mem _ hr)]
        rw [List.map_cons,he a List.mem_cons_self]
        have hs := SummonDB.eraseDups_append [w] (rest.map key)
        rw [List.singleton_append,hf] at hs
        exact hs
    have h2 := ih (List.nodup_cons.mp hn).2 (fun k h => hne k (List.mem_cons_of_mem _ h))
      (fun k h => hk k (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons,List.map_append,← eraseDups_append_eraseDups,h1,h2,
      List.singleton_append,eraseDups_of_nodup hn]

private theorem readBlock (key : Row → Row) (block : Row → Table) (ws : Table)
    (hn : ws.Nodup) (hk : ∀ w ∈ ws, ∀ r ∈ block w, key r = w) (w : Row) :
    (ws.flatMap block).filter (fun r => key r == w) =
      if w ∈ ws then block w else [] := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hn
    have he := hk a List.mem_cons_self
    rw [List.flatMap_cons,List.filter_append,ih hs (fun k h => hk k (List.mem_cons_of_mem _ h))]
    by_cases haw : a = w
    · subst a
      have hf : (block w).filter (fun r => key r == w) = block w :=
        List.filter_eq_self.mpr fun r hr => by simp [he r hr]
      simp [hf,ha]
    · have hf : (block a).filter (fun r => key r == w) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        simp [he r hr,haw]
      simp [hf, Ne.symm haw]

def group (j : Nat) (t : Table) (w : Row) :=
  t.filter fun r => project [.col j] r == [Row.atCol w 0]

def attachPayload (j : Nat) (cs : List AggCall) (t : Table) (w : Row) : Row :=
  w ++ cs.map fun c => c.run (group j t w)

def lookupPred (j width : Nat) : Pred :=
  .notDistinct (.col (width+j)) (.col 0)

def residual (ks : List Expr) (cs : List AggCall) : Grouping :=
  {keys := ks,calls := cs.map (shiftCall ks.length)}

theorem gather (ks : List Expr) (cs : List AggCall) (j : Nat) (t ws : Table)
    (hks : ks ≠ []) (hn : ws.Nodup) (hc : ∀ c ∈ cs, c.distinct = false)
    (hw : ∀ w ∈ ws, w.length = ks.length)
    (hp : ∀ w ∈ ws, ∀ r : Row, project ks (w ++ r) = w)
    (hne : ∀ w ∈ ws, group j t w ≠ []) :
    (residual ks cs).run (joinRows .inner (lookupPred j ks.length) ws t) =
      ws.map (attachPayload j cs t) := by
  let block := fun w => (group j t w).map (w ++ ·)
  have hb : ∀ w ∈ ws, block w ≠ [] := by
    intro w h
    simpa [block] using hne w h
  have hk : ∀ w ∈ ws, ∀ r ∈ block w, project ks r = w := by
    intro w h r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact hp w h x
  have hj : joinRows .inner (lookupPred j ks.length) ws t = ws.flatMap block := by
    simp only [joinRows,List.filter_flatMap]
    apply List.flatMap_congr
    intro w h
    rw [List.filter_map]
    unfold block group
    apply congrArg (List.map (w ++ ·))
    apply List.filter_congr
    intro r _
    have hcol : Row.atCol (w ++ r) (ks.length + j) = Row.atCol r j := by
      rw [← hw w h]
      exact expr_eval_shiftCols_append w r (.col j)
    have hz : Row.atCol (w ++ r) 0 = Row.atCol w 0 := by
      have hl : 0 < w.length := by rw [hw w h]; exact List.length_pos_of_ne_nil hks
      simp [Row.atCol,List.getElem?_append_left hl]
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def,lookupPred,test,Truth.accept,Pred.eval,Expr.eval,project,hcol,hz]
  have hempty : (List.range ks.length).isEmpty = false := by simp [hks]
  rw [hj]
  unfold residual Grouping.run
  simp only [Option.getD_none,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    hempty,Bool.false_eq_true,↓reduceIte,zipIdx_proj_range,keysOfBlocks _ _ _ hn hb hk]
  apply List.map_congr_left
  intro w h
  rw [readBlock _ _ _ hn hk w,if_pos h]
  unfold attachPayload
  rw [List.map_map]
  apply congrArg (w ++ ·)
  apply List.map_congr_left
  intro c hc'
  simp only [Function.comp_apply, ← hw w h]
  exact shiftCall_eq _ _ _ (hc c hc')

end SummonDB.DAG.Winners
