/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Delta.lean. -/
import SummonDB.Portfolio.Algebra.ZSet

namespace SummonDB.Portfolio.Algebra.Materialize.Refresh

def replaceGroups {α : Type} (changed : α → Bool) (old fresh : List α) :=
  old.filter (fun x => !changed x) ++ fresh.filter changed

theorem replaceGroups_sound {α : Type} (changed : α → Bool) (old fresh : List α)
    (unchanged : (old.filter fun x => !changed x).Perm (fresh.filter fun x => !changed x)) :
    (replaceGroups changed old fresh).Perm fresh := by
  unfold replaceGroups
  exact (unchanged.append (List.Perm.refl _)).trans
    (List.perm_append_comm.trans (List.filter_append_perm changed fresh))

/-- A true coordinate means the delta of that input. -/
def joinTerms : List (Bool × Bool) := [(false,true),(true,false),(true,true)]

theorem joinTerms_sound {α β : Type} (l dl : ZSet α) (r dr : ZSet β) :
    zAdd (zJoin l r) (joinTerms.foldr (fun (a,b) acc =>
      zAdd (zJoin (if a then dl else l) (if b then dr else r)) acc) zZero) =
      zJoin (zAdd l dl) (zAdd r dr) := by
  simp [joinTerms,zAdd_zZero,zJoin_delta]

/-- A unary plan has one delta input. Its semantics can be lifted to a
join with a fixed singleton. Binary inputs advance at the same epoch. -/
def schedule (binary : Bool) : List (Bool × Bool) :=
  if binary then joinTerms else [(true,false)]

theorem schedule_sound {α β γ : Type} (binary : Bool) (l dl : ZSet α) (r dr : ZSet β)
    (fixed : binary = false → dr = zZero)
    (post : ZSet (α × β) → ZSet γ)
    (linear : ∀ x y, post (zAdd x y) = zAdd (post x) (post y)) :
    zAdd (post (zJoin l r))
      (post ((schedule binary).foldr (fun (a,b) acc =>
        zAdd (zJoin (if a then dl else l) (if b then dr else r)) acc) zZero)) =
      post (zJoin (zAdd l dl) (zAdd r dr)) := by
  rw [← linear]
  apply congrArg post
  cases binary with
  | true => exact joinTerms_sound l dl r dr
  | false =>
    rw [fixed rfl,zJoin_delta]
    simp [schedule,zAdd_zZero,zJoin_zZero_right,zZero_zAdd]

/-- The post-join pipeline can group a filtered stream by any key.
Use the constant one for COUNT and the exact integer payload for SUM. -/
theorem filteredSum_linear {α κ : Type} [DecidableEq κ]
    (dom : List α) (keep : α → Bool) (key : α → κ) (value : α → Int)
    (x y : ZSet α) :
    zGroupSum dom key value (zFilter keep (zAdd x y)) =
      zAdd (zGroupSum dom key value (zFilter keep x)) (zGroupSum dom key value (zFilter keep y)) := by
  rw [zFilter_delta,zGroupSum_delta]

end SummonDB.Portfolio.Algebra.Materialize.Refresh

namespace SummonDB.Portfolio.Algebra.Materialize.ArrangementPlan

def product : List Int → Int
  | [] => 1
  | a :: t => a * product t

/-- Summing paths with one changed input each. -/
def paths : List (Int × Int) → Int
  | [] => 0
  | (old, change) :: rest =>
    change * product (rest.map Prod.fst) + (old + change) * paths rest

theorem paths_exact (xs : List (Int × Int)) :
    paths xs = product (xs.map fun p => p.1 + p.2) - product (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [paths]
  | cons h t ih =>
    obtain ⟨a,b⟩ := h
    simp only [paths, List.map_cons, product, ih, Int.mul_sub, Int.add_mul]
    omega

end SummonDB.Portfolio.Algebra.Materialize.ArrangementPlan

namespace SummonDB.Portfolio.Algebra

/-- A compact delta term reads earlier inputs post-update, one delta,
and later inputs pre-update. Shape and rendering belong to the caller. -/
def deltaRows {A B : Type} (old change fresh : A → B) : List A → List (List B)
  | [] => []
  | x :: rest => (change x :: rest.map old) ::
      (deltaRows old change fresh rest).map (fresh x :: ·)

def deltaTerms {A B : Type} (inputs : List A) (old change fresh : A → Option B) :
    Option (List (List B)) :=
  (deltaRows old change fresh inputs).mapM (List.mapM id)

export Materialize (ZSet zOfList zZero zAdd zNeg zSub zScale zFilter zProject zJoin
  zEquiJoin zGroupCount zGroupSum zJoin_delta zEquiJoin_delta zGroupCount_delta zGroupSum_delta)
export Materialize.ArrangementPlan (paths product paths_exact)

private theorem prepend_sum (a : Int) (rows : List (List Int)) :
    ((rows.map (a :: ·)).map product).sum = a * (rows.map product).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,
      List.sum_cons,product,ih,Int.mul_add]

/-- The term order used in compact SQL also works for signed changes. -/
theorem deltaRows_exact (xs : List (Int × Int)) :
    ((deltaRows Prod.fst Prod.snd (fun p => p.1 + p.2) xs).map product).sum =
      product (xs.map fun p => p.1 + p.2) - product (xs.map Prod.fst) := by
  rw [← paths_exact]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [deltaRows,List.map_cons,List.sum_cons,product,prepend_sum,ih,paths]

export Materialize.Refresh (schedule schedule_sound joinTerms joinTerms_sound
  filteredSum_linear replaceGroups replaceGroups_sound)
end SummonDB.Portfolio.Algebra
