import SummonDB.Rules.Graph.Reachability.Empty

namespace SummonDB.Rules.Graph.Reachability
open SummonDB.DAG

private theorem iterateRows_go_width (all : Bool) (w : Nat) (advance : Table → Table)
    (hadv : ∀ d, ∀ r ∈ advance d, r.length = w) :
    ∀ (n : Nat) (acc delta : Table),
      (∀ r ∈ acc, r.length = w) →
      ∀ r ∈ iterateRows.go all advance acc delta n, r.length = w
  | 0, _, _, hacc, r, hr => hacc r hr
  | n + 1, acc, delta, hacc, r, hr => by
    unfold iterateRows.go at hr
    dsimp only at hr
    split at hr
    · exact hacc r hr
    · apply iterateRows_go_width all w advance hadv n _ _ ?_ r hr
      intro x hx
      rcases List.mem_append.mp hx with ha | hf
      · exact hacc x ha
      · cases all
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hf
          exact hadv delta x (mem_of_mem_eraseDups hf.1)
        · simp only [↓reduceIte] at hf
          exact hadv delta x hf

theorem mem_zipIdx_getElem {α : Type} :
    ∀ (xs : List α) (k : Nat) {x : α} {i : Nat}, (x, i) ∈ xs.zipIdx k →
      k ≤ i ∧ xs[i - k]? = some x
  | [], _, _, _, h => by cases h
  | a :: xs, k, x, i, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with ⟨rfl, rfl⟩ | htl
    · exact ⟨Nat.le_refl _, by simp⟩
    · obtain ⟨hle, hget⟩ := mem_zipIdx_getElem xs (k + 1) htl
      refine ⟨Nat.le_of_succ_le hle, ?_⟩
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      rw [hsub]
      exact hget

/-- Certified row-width property over relational DAG nodes. -/
def rowWidthProperty : Property (Option Nat) where
  derive get
    | .values s rows => match rows with
      | [] => some s.length
      | r :: rs => if rs.all (·.length == r.length) then some r.length else none
    | .tableFunctionScan _ => some 1
    | .project es _ => some es.length
    | .calc _ es _ => some es.length
    | .filter _ i | .sort _ _ _ i | .exchange _ i | .sortExchange _ _ i
    | .tableSpool i | .snapshot _ _ _ i | .intersect _ i _ | .minus _ i _ => get i
    | .join k _ i j | .correlate k _ _ i j => match k with
      | .semi | .anti => get i
      | .inner => match get i, get j with
        | some u, some v => some (u + v)
        | _, _ => none
      | .left w => match get i, get j with
        | some u, some v => if v == w then some (u + w) else none
        | _, _ => none
      | .right w => match get i, get j with
        | some u, some v => if u == w then some (w + v) else none
        | _, _ => none
      | .full u v => match get i, get j with
        | some l, some r => if l == u && r == v then some (u + v) else none
        | _, _ => none
    | .union _ i j => match get i, get j with
      | some u, some v => if u == v then some u else none
      | _, _ => none
    | .aggregate spec _ => some (spec.keys.length + spec.calls.length)
    | .window spec i => (get i).map (· + spec.functions.length)
    | .repeatUnion spec i _ => match get i with
      | some w => if spec.project.length == w then some w else none
      | none => none
    | .scan _ | .uncollect _ _ _ | .matchRows _ _ | .asofJoin _ _ _ | .tableModify _ _ _ => none
  holds w? t := ∀ w, w? = some w → ∀ r ∈ t, r.length = w
  empty := by intro w hw; cases hw
  sound := by
    intro db _ a b hab n w hw r hr
    cases n with
    | scan _ | uncollect _ _ _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ => cases hw
    | values s rows =>
      cases rows with
      | nil => nomatch hr
      | cons hd tl =>
        simp only [Node.exec] at hr
        dsimp only at hw
        split at hw
        · next hall =>
          simp only [Option.some.injEq] at hw
          subst hw
          rcases List.mem_cons.mp hr with rfl | htl
          · rfl
          · exact eq_of_beq (List.all_eq_true.mp hall r htl)
        · cases hw
    | tableFunctionScan fn =>
      cases fn with
      | series start stop step =>
        simp only [Option.some.injEq] at hw; subst hw
        simp only [Node.exec, TableFunction.run, List.mem_map] at hr
        rcases hr with ⟨_, _, rfl⟩
        rfl
    | project es i =>
      simp only [Option.some.injEq] at hw; subst hw
      simp only [Node.exec, List.mem_map] at hr
      rcases hr with ⟨x, _, rfl⟩
      simp [SummonDB.project]
    | «calc» p es i =>
      simp only [Option.some.injEq] at hw; subst hw
      simp only [Node.exec, List.mem_map] at hr
      rcases hr with ⟨x, _, rfl⟩
      simp [SummonDB.project]
    | filter p i =>
      exact hab i w hw r (List.mem_filter.mp hr).1
    | sort keys offset fetch i =>
      have h1 : r ∈ (orderRows keys (b i)).drop offset := by
        cases fetch with
        | none => exact hr
        | some m => exact List.mem_of_mem_take hr
      have h2 : r ∈ orderRows keys (b i) := List.mem_of_mem_drop h1
      exact hab i w hw r ((orderRows_perm keys (b i)).subset h2)
    | exchange _ i => exact hab i w hw r hr
    | tableSpool i => exact hab i w hw r hr
    | sortExchange _ keys i =>
      exact hab i w hw r ((orderRows_perm keys (b i)).subset hr)
    | snapshot _ _ _ i =>
      exact hab i w hw r (List.mem_filter.mp hr).1
    | intersect all i j =>
      have hm := matchBag_mem_left true _ _ hr
      have hm' : r ∈ b i := by
        cases all
        · exact mem_of_mem_eraseDups hm
        · exact hm
      exact hab i w hw r hm'
    | minus all i j =>
      have hm := matchBag_mem_left false _ _ hr
      have hm' : r ∈ b i := by
        cases all
        · exact mem_of_mem_eraseDups hm
        · exact hm
      exact hab i w hw r hm'
    | union all i j =>
      dsimp only at hw
      cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
      · cases hw
      · cases hw
      · cases hw
      · rename_i u v
        split at hw
        · next huv =>
          have heq : u = v := eq_of_beq huv
          subst heq
          simp only [Option.some.injEq] at hw
          subst hw
          have hm : r ∈ b i ++ b j := by
            cases all
            · exact mem_of_mem_eraseDups hr
            · exact hr
          rcases List.mem_append.mp hm with h1 | h2
          · exact hab i u hai r h1
          · exact hab j u haj r h2
        · cases hw
    | join k p i j =>
      dsimp only at hw
      cases k with
      | semi => exact hab i w hw r (List.mem_filter.mp hr).1
      | anti => exact hab i w hw r (List.mem_filter.mp hr).1
      | inner =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          simp only [Option.some.injEq] at hw; subst hw
          simp only [Node.exec, joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
          rcases hr.1 with ⟨x, hx, y, hy, rfl⟩
          simp [hab i u hai x hx, hab j v haj y hy]
      | left rw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next hvw =>
            have heq : v = rw := eq_of_beq hvw; subst heq
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_flatMap] at hr
            rcases hr with ⟨x, hx, hxt⟩
            unfold extend at hxt
            split at hxt
            · next _ _ _ hopt _ =>
              simp only [Option.some.injEq] at hopt; subst hopt
              simp only [List.mem_singleton] at hxt; subst hxt
              simp [hab i u hai x hx]
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ b j := by simp only [limitRows, List.mem_filter] at hy; exact hy.1
              simp [hab i u hai x hx, hab j v haj y hy']
          · cases hw
      | right lw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next huw =>
            have heq : u = lw := eq_of_beq huw; subst heq
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hr
            rcases hr with ⟨x, hx, hxt⟩ | ⟨y, hy, rfl⟩
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ b j := by simp only [limitRows, List.mem_filter] at hy; exact hy.1
              simp [hab i u hai x hx, hab j v haj y hy']
            · simp [hab j v haj y (List.mem_filter.mp hy).1]
          · cases hw
      | full lw rw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next huv =>
            simp only [Bool.and_eq_true, beq_iff_eq] at huv
            rcases huv with ⟨rfl, rfl⟩
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hr
            rcases hr with ⟨x, hx, hxt⟩ | ⟨y, hy, rfl⟩
            · unfold extend at hxt
              split at hxt
              · next _ _ _ hopt _ =>
                simp only [Option.some.injEq] at hopt; subst hopt
                simp only [List.mem_singleton] at hxt; subst hxt
                simp [hab i u hai x hx]
              · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
                have hy' : y ∈ b j := by simp only [limitRows, List.mem_filter] at hy; exact hy.1
                simp [hab i u hai x hx, hab j v haj y hy']
            · simp [hab j v haj y (List.mem_filter.mp hy).1]
          · cases hw
    | correlate k p fetch i j =>
      have hlimit_sub : ∀ (xs : Table) (y : Row), y ∈ limitRows fetch xs → y ∈ xs := by
        intro xs y hy
        cases fetch with
        | none => exact hy
        | some m => exact List.mem_of_mem_take hy
      dsimp only at hw
      cases k with
      | semi => exact hab i w hw r (List.mem_filter.mp hr).1
      | anti => exact hab i w hw r (List.mem_filter.mp hr).1
      | inner =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          simp only [Option.some.injEq] at hw; subst hw
          cases fetch with
          | none =>
            simp only [Node.exec, joinRows, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
            rcases hr.1 with ⟨x, hx, y, hy, rfl⟩
            simp [hab i u hai x hx, hab j v haj y hy]
          | some m =>
            simp only [Node.exec, joinRows, List.mem_flatMap] at hr
            rcases hr with ⟨x, hx, hxt⟩
            rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
            have hy' : y ∈ b j := (List.mem_filter.mp (List.mem_of_mem_take hy)).1
            simp [hab i u hai x hx, hab j v haj y hy']
      | left rw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next hvw =>
            have heq : v = rw := eq_of_beq hvw; subst heq
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_flatMap] at hr
            rcases hr with ⟨x, hx, hxt⟩
            unfold extend at hxt
            split at hxt
            · next _ _ _ hopt _ =>
              simp only [Option.some.injEq] at hopt; subst hopt
              simp only [List.mem_singleton] at hxt; subst hxt
              simp [hab i u hai x hx]
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ b j := (List.mem_filter.mp (hlimit_sub _ _ hy)).1
              simp [hab i u hai x hx, hab j v haj y hy']
          · cases hw
      | right lw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next huw =>
            have heq : u = lw := eq_of_beq huw; subst heq
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hr
            rcases hr with ⟨x, hx, hxt⟩ | ⟨y, hy, rfl⟩
            · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
              have hy' : y ∈ b j := (List.mem_filter.mp (hlimit_sub _ _ hy)).1
              simp [hab i u hai x hx, hab j v haj y hy']
            · simp [hab j v haj y (List.mem_filter.mp hy).1]
          · cases hw
      | full lw rw =>
        cases hai : a i <;> cases haj : a j <;> simp only [hai, haj] at hw
        · cases hw
        · cases hw
        · cases hw
        · rename_i u v
          split at hw
          · next huv =>
            simp only [Bool.and_eq_true, beq_iff_eq] at huv
            rcases huv with ⟨rfl, rfl⟩
            simp only [Option.some.injEq] at hw; subst hw
            simp only [Node.exec, joinRows, List.mem_append, List.mem_flatMap, List.mem_map] at hr
            rcases hr with ⟨x, hx, hxt⟩ | ⟨y, hy, rfl⟩
            · unfold extend at hxt
              split at hxt
              · next _ _ _ hopt _ =>
                simp only [Option.some.injEq] at hopt; subst hopt
                simp only [List.mem_singleton] at hxt; subst hxt
                simp [hab i u hai x hx]
              · rcases List.mem_map.mp hxt with ⟨y, hy, rfl⟩
                have hy' : y ∈ b j := (List.mem_filter.mp (hlimit_sub _ _ hy)).1
                simp [hab i u hai x hx, hab j v haj y hy']
            · simp [hab j v haj y (List.mem_filter.mp hy).1]
          · cases hw
    | aggregate spec i =>
      simp only [Option.some.injEq] at hw; subst hw
      simp only [Node.exec, Grouping.run, List.mem_flatMap, List.mem_map] at hr
      rcases hr with ⟨indices, _, k, hk, rfl⟩
      have hklen : k.length = spec.keys.length := by
        split at hk
        · simp only [List.mem_singleton] at hk; subst hk; simp
        · have hmem := mem_of_mem_eraseDups hk
          rcases List.mem_map.mp hmem with ⟨row, _, rfl⟩
          simp [SummonDB.project]
      simp [hklen]
    | window spec i =>
      dsimp only at hw
      cases hai : a i with
      | none => simp [hai] at hw
      | some u =>
        simp only [hai, Option.map, Option.some.injEq] at hw
        subst hw
        simp only [Node.exec, Window.run, List.mem_flatMap, List.mem_map] at hr
        rcases hr with ⟨k, _, ⟨row, idx⟩, hpair, rfl⟩
        have hrow_ord : row ∈ orderRows spec.order ((b i).filter fun r =>
            (spec.partitionBy.map (Row.atCol r)) == k) :=
          List.mem_of_getElem? (mem_zipIdx_getElem _ 0 hpair).2
        have hrow : row ∈ b i :=
          (List.mem_filter.mp ((orderRows_perm _ _).subset hrow_ord)).1
        simp [hab i u hai row hrow]
    | repeatUnion spec i j =>
      dsimp only at hw
      cases hai : a i with
      | none => simp [hai] at hw
      | some u =>
        simp only [hai] at hw
        split at hw
        · next hlen =>
          have hproj : spec.project.length = u := eq_of_beq hlen
          simp only [Option.some.injEq] at hw; subst hw
          apply iterateRows_go_width spec.all u _ (fun d x hx => by
            rcases List.mem_map.mp hx with ⟨row, _, rfl⟩
            simp [SummonDB.project, hproj]) spec.limit _ _ ?_ r hr
          intro x hx
          have hx' : x ∈ b i := by
            cases hall : spec.all <;> simp only [hall, ↓reduceIte, Bool.false_eq_true] at hx
            · exact mem_of_mem_eraseDups hx
            · exact hx
          exact hab i u hai x hx'
        · cases hw

end SummonDB.Rules.Graph.Reachability
