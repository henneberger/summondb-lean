import SummonDB.Rules.Graph.Reachability.Width
import SummonDB.Rules.Graph.Reachability.Remap

namespace SummonDB.Rules.Graph.Reachability
open SummonDB.DAG

private def andOpt : Option Pred → Pred → Option Pred
  | none, p => some p
  | some q, p => some (.and q p)

private def constColPred (col : Nat) (v : Cell) : Pred :=
  if v == .null then .isNull (.col col) else .eq (.col col) (.lit v)

private def valuesPred : Table → Option Pred
  | [] => some (.const false)
  | r :: rs =>
    let preds := (List.range r.length).filterMap fun c =>
      let v := Row.atCol r c
      if rs.all (fun row => Row.atCol row c == v) then some (constColPred c v) else none
    preds.foldl (fun acc p => andOpt acc p) none

private def projectLitPred (es : List Expr) : Option Pred :=
  let preds := es.zipIdx.filterMap fun (e, c) =>
    match e with
    | .lit v => some (constColPred c v)
    | _ => none
  preds.foldl (fun acc p => andOpt acc p) none

private theorem test_constColPred {r : Row} {c : Nat} {v : Cell}
    (h : Row.atCol r c = v) : test (constColPred c v) r = true := by
  unfold constColPred
  split
  · next hnull =>
    have hv : v = .null := eq_of_beq hnull
    simp [test, Pred.eval, Expr.eval, h, hv, Truth.accept]
  · next hnn =>
    have hv : v ≠ .null := fun he => hnn (beq_iff_eq.mpr he)
    simp [test, Pred.eval, Expr.eval, Cell.sqlEq, h, hv, Truth.accept]

private theorem foldl_andOpt_sound (ps : List Pred) (r : Row)
    (hps : ∀ p ∈ ps, test p r = true) :
    ∀ (acc : Option Pred) (p : Pred),
      (∀ q, acc = some q → test q r = true) →
      ps.foldl andOpt acc = some p → test p r = true := by
  induction ps with
  | nil =>
    intro acc p hacc hfold
    exact hacc p hfold
  | cons hd tl ih =>
    intro acc p hacc hfold
    apply ih (fun q hq => hps q (List.mem_cons_of_mem hd hq)) (andOpt acc hd) p ?_ hfold
    intro q hq
    cases acc with
    | none =>
      simp only [andOpt, Option.some.injEq] at hq
      subst hq
      exact hps hd (List.mem_cons_self ..)
    | some a =>
      simp only [andOpt, Option.some.injEq] at hq
      subst hq
      simp [test_and, hacc a rfl, hps hd (List.mem_cons_self ..)]

/-- Certified guaranteed row-predicate property over relational DAG nodes. -/
def rowPredProperty : Property (Option Pred) where
  derive get
    | .values _ rows => valuesPred rows
    | .filter p i => andOpt (get i) p
    | .project es _ => projectLitPred es
    | .calc _ es _ => projectLitPred es
    | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
    | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => get i
    | .join .semi _ i _ | .join .anti _ i _
    | .correlate .semi _ _ i _ | .correlate .anti _ _ i _ => get i
    | .union _ i j => match get i, get j with
      | some p, some q => some (if p == q then p else .or p q)
      | _, _ => none
    | _ => none
  holds p? t := ∀ p, p? = some p → ∀ r ∈ t, test p r = true
  empty := by intro p hp; cases hp
  sound := by
    intro db _ a b hab n p hp r hr
    cases n with
    | scan _ | tableFunctionScan _ | aggregate _ _ | window _ _
    | uncollect _ _ _ | repeatUnion _ _ _ | matchRows _ _ | asofJoin _ _ _
    | tableModify _ _ _ => cases hp
    | values _ rows =>
      cases rows with
      | nil => nomatch hr
      | cons hd tl =>
        apply foldl_andOpt_sound _ r ?_ none p (fun _ h => by cases h) hp
        intro q hq
        simp only [List.mem_filterMap] at hq
        rcases hq with ⟨c, _, hsome⟩
        split at hsome
        · next hall =>
          simp only [Option.some.injEq] at hsome
          subst hsome
          apply test_constColPred
          rcases List.mem_cons.mp hr with rfl | htl
          · rfl
          · exact eq_of_beq (List.all_eq_true.mp hall r htl)
        · cases hsome
    | filter q i =>
      rcases List.mem_filter.mp hr with ⟨hmem, hq⟩
      cases hai : a i with
      | none =>
        simp only [hai, andOpt, Option.some.injEq] at hp
        subst hp; exact hq
      | some p0 =>
        simp only [hai, andOpt, Option.some.injEq] at hp
        subst hp
        simp [test_and, hab i p0 hai r hmem, hq]
    | project es i =>
      simp only [Node.exec, List.mem_map] at hr
      rcases hr with ⟨x, _, rfl⟩
      apply foldl_andOpt_sound _ _ ?_ none p (fun _ h => by cases h) hp
      intro q hq
      simp only [List.mem_filterMap] at hq
      rcases hq with ⟨⟨e, c⟩, hmem, hsome⟩
      cases e with
      | lit v =>
        simp only [Option.some.injEq] at hsome; subst hsome
        have hget : es[c]? = some (.lit v) := by
          simpa using (mem_zipIdx_getElem es 0 hmem).2
        apply test_constColPred
        simp [Row.atCol, SummonDB.project, List.getElem?_map, hget, Expr.eval]
      | _ => cases hsome
    | «calc» _ es i =>
      simp only [Node.exec, List.mem_map] at hr
      rcases hr with ⟨x, _, rfl⟩
      apply foldl_andOpt_sound _ _ ?_ none p (fun _ h => by cases h) hp
      intro q hq
      simp only [List.mem_filterMap] at hq
      rcases hq with ⟨⟨e, c⟩, hmem, hsome⟩
      cases e with
      | lit v =>
        simp only [Option.some.injEq] at hsome; subst hsome
        have hget : es[c]? = some (.lit v) := by
          simpa using (mem_zipIdx_getElem es 0 hmem).2
        apply test_constColPred
        simp [Row.atCol, SummonDB.project, List.getElem?_map, hget, Expr.eval]
      | _ => cases hsome
    | sort keys offset fetch i =>
      have h1 : r ∈ (orderRows keys (b i)).drop offset := by
        cases fetch with
        | none => exact hr
        | some _ => exact List.mem_of_mem_take hr
      exact hab i p hp r ((orderRows_perm keys (b i)).subset (List.mem_of_mem_drop h1))
    | exchange _ i => exact hab i p hp r hr
    | tableSpool i => exact hab i p hp r hr
    | sortExchange _ keys i => exact hab i p hp r ((orderRows_perm keys (b i)).subset hr)
    | snapshot _ _ _ i => exact hab i p hp r (List.mem_filter.mp hr).1
    | intersect all i j =>
      have hm := matchBag_mem_left true _ _ hr
      have hm' : r ∈ b i := by cases all; exact mem_of_mem_eraseDups hm; exact hm
      exact hab i p hp r hm'
    | minus all i j =>
      have hm := matchBag_mem_left false _ _ hr
      have hm' : r ∈ b i := by cases all; exact mem_of_mem_eraseDups hm; exact hm
      exact hab i p hp r hm'
    | join k _ i _ =>
      cases k with
      | semi => exact hab i p hp r (List.mem_filter.mp hr).1
      | anti => exact hab i p hp r (List.mem_filter.mp hr).1
      | inner | left _ | right _ | full _ _ => cases hp
    | correlate k _ _ i _ =>
      cases k with
      | semi => exact hab i p hp r (List.mem_filter.mp hr).1
      | anti => exact hab i p hp r (List.mem_filter.mp hr).1
      | inner | left _ | right _ | full _ _ => cases hp
    | union all i j =>
      dsimp only at hp
      cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hp
      · cases hp
      · cases hp
      · cases hp
      · rename_i p1 p2
        simp only [Option.some.injEq] at hp
        have hm : r ∈ b i ++ b j := by
          cases all
          · exact mem_of_mem_eraseDups hr
          · exact hr
        split at hp
        · next heq =>
          have he : p1 = p2 := eq_of_beq heq
          subst he; subst hp
          rcases List.mem_append.mp hm with h1 | h2
          · exact hab i p1 hai r h1
          · exact hab j p1 haj r h2
        · subst hp
          have hdisj : p1.eval r = some true ∨ p2.eval r = some true := by
            rcases List.mem_append.mp hm with h1 | h2
            · left
              have ht := hab i p1 hai r h1
              cases hv : p1.eval r with
              | none => simp [test, Truth.accept, hv] at ht
              | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl
            · right
              have ht := hab j p2 haj r h2
              cases hv : p2.eval r with
              | none => simp [test, Truth.accept, hv] at ht
              | some bv => cases bv <;> simp [test, Truth.accept, hv] at ht; rfl
          have hor := (Pred.or_spec r p1 p2).mpr hdisj
          simp [test, hor, Truth.accept]

/-- Certified duplicate-free (`List.Nodup`) property over relational DAG nodes. -/
def nodupTableProperty : Property Bool where
  derive get
    | .values _ rows => rows.eraseDups == rows
    | .union false _ _ => true
    | .intersect false _ _ => true
    | .minus false _ _ => true
    | .repeatUnion spec _ _ => !spec.all
    | .filter _ i | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
    | .tableSpool i | .snapshot _ _ _ i => get i
    | .join .semi _ i _ | .join .anti _ i _
    | .correlate .semi _ _ i _ | .correlate .anti _ _ i _ => get i
    | .intersect true i _ | .minus true i _ => get i
    | _ => false
  holds flag t := flag = true → t.Nodup
  empty := by intro h; cases h
  sound := by
    intro db _ a b hab n h
    cases n with
    | scan _ | tableFunctionScan _ | project _ _ | «calc» _ _ _
    | aggregate _ _ | window _ _ | uncollect _ _ _ | matchRows _ _
    | asofJoin _ _ _ | tableModify _ _ _ => cases h
    | values _ rows =>
      exact nodup_of_eraseDups_eq_self (eq_of_beq h)
    | union all i j =>
      cases all with
      | true => cases h
      | false => exact nodup_eraseDups _
    | intersect all i j =>
      cases all with
      | false => exact matchBag_nodup_of_nodup true _ _ (nodup_eraseDups _)
      | true => exact matchBag_nodup_of_nodup true _ _ (hab i h)
    | minus all i j =>
      cases all with
      | false => exact matchBag_nodup_of_nodup false _ _ (nodup_eraseDups _)
      | true => exact matchBag_nodup_of_nodup false _ _ (hab i h)
    | repeatUnion spec i j =>
      cases hall : spec.all with
      | true => simp [hall] at h
      | false =>
        simp only [Node.exec, Iteration.run, hall]
        exact iterateRows_false_nodup spec.limit (b i) _
    | filter p i => exact (hab i h).filter _
    | sort keys offset fetch i =>
      have h1 : (orderRows keys (b i)).Nodup := (orderRows_perm keys (b i)).nodup_iff.mpr (hab i h)
      have h2 : ((orderRows keys (b i)).drop offset).Nodup := h1.drop
      cases fetch with
      | none => exact h2
      | some m => exact h2.take
    | exchange _ i => exact hab i h
    | tableSpool i => exact hab i h
    | sortExchange _ keys i => exact (orderRows_perm keys (b i)).nodup_iff.mpr (hab i h)
    | snapshot _ _ _ i => exact (hab i h).filter _
    | join k _ i _ =>
      cases k with
      | semi | anti => exact (hab i h).filter _
      | inner | left _ | right _ | full _ _ => cases h
    | correlate k _ _ i _ =>
      cases k with
      | semi | anti => exact (hab i h).filter _
      | inner | left _ | right _ | full _ _ => cases h

end SummonDB.Rules.Graph.Reachability
