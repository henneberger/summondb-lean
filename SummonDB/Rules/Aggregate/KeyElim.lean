import SummonDB.Metadata.Properties.Keys
import SummonDB.Rules.Aggregate.UnionPushdown
import SummonDB.Rules.Expression.Builtin
import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

/-!
# Redundant Aggregation Elimination (`agg.unique-key-elim`)

When grouping over a non-empty key list `grp.keys` (with `grp.sets = none`) that contains a
certified unconditional strict key of the input relation (e.g., from an inner `.aggregate`,
distinct set operation, `.values`, or key-preserving join), every input row forms its own
singleton group. The `.aggregate` node is therefore replaced by a plain `.project`.
-/

/-- Unconditional coupled `(rowWidth, KeySet)` property derived in a single bottom-up pass. -/
private def widthKeysProperty : Property (Option Nat × KeySet) where
  derive get n :=
    (rowWidthProperty.derive (fun i => (get i).1) n,
     keysStep TableConstraints.none (fun i => (get i).1) (fun _ => []) (fun i => (get i).2) n)
  requires := fun _ => True
  holds entry t :=
    rowWidthProperty.holds entry.1 t ∧ entry.2.holds t
  empty := ⟨rowWidthProperty.empty, fun _ hc => by cases hc⟩
  sound db _ a b hab n :=
    ⟨rowWidthProperty.sound db trivial _ b (fun i => (hab i).1) n,
     keysStep_sound TableConstraints.none db (TableConstraints.holds_none db)
       (fun i => (a i).1) (fun _ => []) (fun i => (a i).2) b
       (fun i => (hab i).1) (fun _ _ hc => nomatch hc) (fun i => (hab i).2) n⟩

/-- Syntactic check that `e` always evaluates to a number or `NULL`. -/
private def isNumberOrNullExpr : Expr → Bool
  | .lit (.scalar (.num _)) | .lit (.scalar .null) => true
  | .abs _ | .add _ _ | .mul _ _ => true
  | .call op _ _ => op.result == .number
  | _ => false

/-- Rewrite an `AggCall` evaluated on a 1-row group into an equivalent row expression. -/
def singletonCallExpr (c : AggCall) : Option Expr :=
  if c.filter == .const true then
    match c.fn with
    | .count => some (.lit (Cell.num 1))
    | .countExpr (.lit v) => some (.lit (Cell.num (if v == .null then 0 else 1)))
    | .sum e | .avg e | .min e | .max e =>
      some (if isNumberOrNullExpr e then e else Expr.castTo .number e)
    | .countExpr _ => none
  else none

private theorem numberChecked_eq_numberMap (x : Cell) :
    DataType.number.checked x = (x.number?.map Cell.num).getD .null := by
  cases x with
  | scalar a =>
    cases a <;>
      rfl
  | array _ | record _ | map _ => rfl

private theorem isNumberOrNullExpr_checked (e : Expr) (r : Row)
    (h : isNumberOrNullExpr e = true) :
    DataType.number.checked (e.eval r) = e.eval r := by
  cases e with
  | lit v =>
    cases v with
    | scalar a =>
      cases a <;> simp [isNumberOrNullExpr] at h ⊢
      · rfl
      · rfl
    | array _ | record _ | map _ => simp [isNumberOrNullExpr] at h
  | abs a =>
    simp only [Expr.eval, Cell.absolute]
    cases (a.eval r).number? <;> rfl
  | add a b =>
    simp only [Expr.eval, Cell.arith]
    cases (a.eval r).number? <;> cases (b.eval r).number? <;> rfl
  | mul a b =>
    simp only [Expr.eval, Cell.arith]
    cases (a.eval r).number? <;> cases (b.eval r).number? <;> rfl
  | call op a b =>
    have hop : op.result = .number := eq_of_beq h
    have hacc := Builtin.accepts_eval op (a.eval r) (b.eval r)
    rw [hop] at hacc
    simp [Expr.eval, DataType.checked, hacc]
  | col _ => simp [isNumberOrNullExpr] at h

private theorem orderRows_singleton_eq (ks : List SortKey) (r : Row) :
    orderRows ks [r] = [r] := by
  unfold orderRows
  split
  · rfl
  · simp [List.mergeSort.eq_2]

private theorem singletonCallExpr_sound {c : AggCall} {e : Expr}
    (h : singletonCallExpr c = some e) (r : Row) :
    c.run [r] = e.eval r := by
  unfold singletonCallExpr at h
  split at h
  · rename_i hfilt
    have hfilt' : c.filter = .const true := eq_of_beq hfilt
    have hrun : c.run [r] = ((c.fn.eval [r]).map Cell.num).getD .null := by
      dsimp only [AggCall.run]
      have hf : [r].filter (test c.filter) = [r] := by
        simp [hfilt', test, Pred.eval, Truth.accept]
      rw [hf, orderRows_singleton_eq]
      cases c.distinct <;> rfl
    rw [hrun]
    have hnum_eval : ∀ (arg : Expr),
        ((arg.eval r).number?.map Cell.num).getD .null =
          (if isNumberOrNullExpr arg then arg else Expr.castTo .number arg).eval r := by
      intro arg
      rw [← numberChecked_eq_numberMap]
      split
      · rename_i hnum
        exact isNumberOrNullExpr_checked arg r hnum
      · rfl
    cases hfn : c.fn with
    | count =>
      simp only [hfn, Option.some.injEq] at h
      subst h
      rfl
    | countExpr arg =>
      cases arg with
      | lit v =>
        simp only [hfn, Option.some.injEq] at h
        subst h
        simp only [Aggregate.eval, present, List.filter_cons, List.filter_nil, Expr.eval,
          SummonDB.count]
        cases hv : (v == .null) <;> simp [bne, hv]
      | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ =>
        simp [hfn] at h
    | sum arg =>
      simp only [hfn, Option.some.injEq] at h
      subst h
      rw [← hnum_eval arg]
      simp only [Aggregate.eval, numbers, List.filterMap_cons, List.filterMap_nil]
      cases (arg.eval r).number? with
      | none => rfl
      | some q => simp [finishSum]
    | avg arg =>
      simp only [hfn, Option.some.injEq] at h
      subst h
      rw [← hnum_eval arg]
      simp only [Aggregate.eval, SummonDB.avg, numbers, List.filterMap_cons, List.filterMap_nil]
      cases (arg.eval r).number? with
      | none => rfl
      | some q => simp [finishAvg]
    | min arg =>
      simp only [hfn, Option.some.injEq] at h
      subst h
      rw [← hnum_eval arg]
      simp only [Aggregate.eval, numbers, List.filterMap_cons, List.filterMap_nil]
      cases (arg.eval r).number? with
      | none => rfl
      | some q => simp
    | max arg =>
      simp only [hfn, Option.some.injEq] at h
      subst h
      rw [← hnum_eval arg]
      simp only [Aggregate.eval, numbers, List.filterMap_cons, List.filterMap_nil]
      cases (arg.eval r).number? with
      | none => rfl
      | some q => simp
  · cases h

private theorem nodup_map_of_nodup_map {α β γ : Type} {f : α → β} {g : α → γ}
    {xs : List α} (hg : (xs.map g).Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → g a = g b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hg ⊢
    refine ⟨?_, ih hg.2 (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hgy := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
    exact hg.1 (List.mem_map.mpr ⟨y, hy, hgy⟩)

private theorem filter_eq_singleton_of_nodup_map {α β : Type} [BEq β] [LawfulBEq β]
    {f : α → β} {xs : List α} (hnd : (xs.map f).Nodup) {x₀ : α} (hx₀ : x₀ ∈ xs) :
    xs.filter (fun x => f x == f x₀) = [x₀] := by
  induction xs with
  | nil => nomatch hx₀
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro y hy heq
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, eq_of_beq heq⟩)
    · have hne : (f x == f x₀) = false := by
        cases hb : (f x == f x₀) with
        | false => rfl
        | true =>
          exfalso
          exact hnd.1 (List.mem_map.mpr ⟨x₀, hmem, (eq_of_beq hb).symm⟩)
      simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hmem

private theorem map_singletonCallExpr_eval {calls : List AggCall} {exprs : List Expr}
    (h : calls.mapM singletonCallExpr = some exprs) (r : Row) :
    calls.map (fun a => a.run [r]) = exprs.map (Expr.eval r) := by
  induction calls generalizing exprs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hc : singletonCallExpr c with
    | none => simp [hc] at h
    | some e =>
      cases hcs : cs.mapM singletonCallExpr with
      | none => simp [hc, hcs] at h
      | some es =>
        rw [hc, hcs] at h
        cases h
        rw [List.map_cons, List.map_cons, singletonCallExpr_sound hc r, ih hcs]

private theorem strictKey_implies_project_nodup {t : Table} {ck : List Nat} {keys : List Expr}
    (hck : StrictKey t ck)
    (hsub : ck.all (fun c => keys.contains (.col c)) = true) :
    (t.map (SummonDB.project keys)).Nodup := by
  refine nodup_map_of_nodup_map hck ?_
  intro r₁ _ r₂ _ hproj
  apply List.map_congr_left
  intro c hc
  have hmem : Expr.col c ∈ keys :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hsub c hc)
  have hidx : keys.idxOf (.col c) < keys.length := List.idxOf_lt_length_iff.mpr hmem
  have hget := congrArg (fun row => row[keys.idxOf (.col c)]?) hproj
  simp only [SummonDB.project, List.getElem?_map, List.getElem?_eq_getElem hidx,
    List.getElem_idxOf, Option.map, Option.some.injEq, Expr.eval] at hget
  exact hget

private theorem grouping_run_eq_project_of_unique_key {grp : Grouping} {t : Table}
    {ck : List Nat} {callExprs : List Expr}
    (hsets : grp.sets = none)
    (hne : grp.keys ≠ [])
    (hck : StrictKey t ck)
    (hsub : ck.all (fun c => grp.keys.contains (.col c)) = true)
    (hcalls : grp.calls.mapM singletonCallExpr = some callExprs) :
    t.map (SummonDB.project (grp.keys ++ callExprs)) = grp.run t := by
  have hrange_ne : (List.range grp.keys.length).isEmpty = false := by
    simp [List.isEmpty_iff, hne]
  have hnd : (t.map (SummonDB.project grp.keys)).Nodup :=
    strictKey_implies_project_nodup hck hsub
  unfold Grouping.run
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    zipIdx_proj_range, hrange_ne, Bool.false_eq_true, ↓reduceIte,
    eraseDups_eq_self_of_nodup hnd, List.map_map]
  apply List.map_congr_left
  intro r hr
  dsimp only [Function.comp_def]
  rw [filter_eq_singleton_of_nodup_map hnd hr, map_singletonCallExpr_eval hcalls r]
  simp [SummonDB.project]

/-- Certified expansion eliminating a redundant `.aggregate` whose grouping keys cover a
strict candidate key of its input relation, replacing it with a plain `.project`. -/
def aggUniqueKeyElim : Expansion where
  apply g n := match n with
    | .aggregate grp i =>
      if grp.sets.isNone && !grp.keys.isEmpty then
        let keys := (read (tabulate widthKeysProperty.derive g) i).2
        if keys.any (fun ck => ck.all (fun c => grp.keys.contains (.col c))) then
          match grp.calls.mapM singletonCallExpr with
          | some callExprs => .keep (.project (grp.keys ++ callExprs) i)
          | none => .keep n
        else .keep n
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate grp i =>
      dsimp only
      split
      · rename_i hguard
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hguard
        rcases hguard with ⟨hsets, hne⟩
        split
        · rename_i hkey
          rcases List.any_eq_true.mp hkey with ⟨ck, hck_mem, hsub⟩
          have hstrict : StrictKey (read (tables db g) i) ck :=
            (widthKeysProperty.correct db (by trivial) g i).2 ck hck_mem
          cases hcalls : grp.calls.mapM singletonCallExpr with
          | none => rfl
          | some callExprs =>
            exact grouping_run_eq_project_of_unique_key hsets hne hstrict hsub hcalls
        · rfl
      · rfl
    | _ => rfl

/-- Registered cleanup rule `agg.unique-key-elim`. -/
def aggUniqueKeyElimRule : Rule :=
  .ofExpansion
    ⟨"agg.unique-key-elim", "aggregate", cleanupPhases, 25,
     fun | .aggregate spec _ => spec.sets.isNone && !spec.keys.isEmpty | _ => false⟩
    aggUniqueKeyElim

end SummonDB.DAG
